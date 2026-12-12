import BinomialPowerSums.SeedCartier
import BinomialPowerSums.SeedDescent
import BinomialPowerSums.SeedMinimalRelation

/-! # Integral power series with Lucas congruences

Extracting one residue class from a relation among powers of a
Lucas series gives a degree bound independent of the prime. All
integral relations of minimal width are proportional. Linear transfer
therefore forces proportionality of the constant columns after
extraction. For a fixed residue b and all sufficiently large primes
the constant column consists of the coefficients at degree b.
-/

namespace BinomialPowerSums.LucasRelations
open Filter Finset
open scoped PowerSeries
noncomputable section

def BoundedDigits (f : ℤ⟦X⟧) (m : ℕ) : Prop :=
  ∀ᶠ p : ℕ in atTop, ∀ hp : p.Prime, ∃ A : Polynomial (ZMod p), A.natDegree ≤ p*m ∧
    PowerSeries.map (Int.castRingHom (ZMod p)) f =
      (A : PowerSeries (ZMod p)) * PowerSeries.expand p hp.ne_zero
        (PowerSeries.map (Int.castRingHom (ZMod p)) f)

def Digits (f : ℤ⟦X⟧) : Prop :=
  ∀ᶠ p : ℕ in atTop, ∀ hp : p.Prime, ∃ A : Polynomial (ZMod p), A.natDegree ≤ p ∧
    PowerSeries.map (Int.castRingHom (ZMod p)) f =
      (A : PowerSeries (ZMod p)) * PowerSeries.expand p hp.ne_zero
        (PowerSeries.map (Int.castRingHom (ZMod p)) f)

private theorem lift_zero (z : ℤ)
    (h : ∀ᶠ p : ℕ in atTop, p.Prime → (z : ZMod p) = 0) : z = 0 := by
  by_contra hz
  obtain ⟨N,hN⟩ := eventually_atTop.mp (h.and (eventually_gt_atTop z.natAbs))
  obtain ⟨p,hp,pp⟩ := Nat.exists_infinite_primes N
  obtain ⟨he,hl⟩ := hN p hp
  have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd z p).mp (he pp)
  have hm : p ∣ z.natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr hd
  exact hl.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr hz) hm)

variable {d D : ℕ} {f : ℤ⟦X⟧} {F : ℕ → ℤ⟦X⟧} {P : Fin (d+1) → Polynomial ℤ}

private theorem transfer_columns (hD : 0 < D)
    (hu : ∀ Q : Fin (d+1) → Polynomial ℤ, (∑ i, (Q i : ℤ⟦X⟧) * F i.val = 0) →
      ∀ i j, P i * Q j = P j * Q i) (i j : Fin (d+1)) :
    ∀ᶠ p : ℕ in atTop, p.Prime → ∀ v : Fin (d+1) × Fin D → ZMod p,
      (∀ n, ∑ t : Fin (d+1) × Fin D,
        (↑(PowerSeries.coeff n ((PowerSeries.X : ℤ⟦X⟧) ^ t.2.val * F t.1.val)) : ZMod p) * v t = 0) →
      ((P i).coeff 0 : ZMod p) * v (j, ⟨0,hD⟩) =
      ((P j).coeff 0 : ZMod p) * v (i, ⟨0,hD⟩) := by
  let A (n : ℕ) (t : Fin (d+1) × Fin D) :=
    PowerSeries.coeff n ((PowerSeries.X : ℤ⟦X⟧) ^ t.2.val * F t.1.val)
  let k : Fin D := ⟨0,hD⟩
  let w (t : Fin (d+1) × Fin D) :=
    (if t = (j,k) then (P i).coeff 0 else 0) - (if t = (i,k) then (P j).coeff 0 else 0)
  have hw (v : Fin (d+1) × Fin D → ℤ) (hv : ∀ n, ∑ t, A n t * v t = 0) :
      ∑ t, w t * v t = 0 := by
    have he := hu (columns v) (by ext n; rw [columns_series, map_zero]; exact hv n) i j
    have h := congrArg Polynomial.constantCoeff he
    rw [map_mul, map_mul] at h
    change (P i).coeff 0 * (columns v j).coeff k.val =
      (P j).coeff 0 * (columns v i).coeff k.val at h
    rw [columns_coeff, columns_coeff] at h
    simpa [w, sub_mul, sum_sub_distrib, ite_mul] using sub_eq_zero.mpr h
  filter_upwards [linear_transfer_int A w hw] with p hp pp v hv
  simpa [w, sub_mul, sum_sub_distrib, ite_mul, sub_eq_zero, k] using hp pp v hv

/-- Proportionality of the summands as integral power series. -/
private theorem proportional (h0 : ∀ i, PowerSeries.constantCoeff (F i) = 1)
    (hd : ∀ i, ∃ m, BoundedDigits (F i) m)
    (he : ∑ i, (P i : ℤ⟦X⟧) * F i.val = 0)
    (hu : ∀ Q : Fin (d+1) → Polynomial ℤ, (∑ i, (Q i : ℤ⟦X⟧) * F i.val = 0) →
      ∀ i j, P i * Q j = P j * Q i) (i j : Fin (d+1)) (b : ℕ) :
    (P i).coeff 0 * PowerSeries.coeff b ((P j : ℤ⟦X⟧) * F j.val) =
    (P j).coeff 0 * PowerSeries.coeff b ((P i : ℤ⟦X⟧) * F i.val) := by
  choose w hw using hd
  let L := univ.sup fun i : Fin (d+1) ↦ w i.val
  let D := L + 1
  have hm := (Filter.eventually_all (ι := Fin (d+1))).mpr (fun i ↦ hw i.val)
  let B := univ.sup fun i ↦ (P i).natDegree
  have hD : 0 < D := Nat.succ_pos _
  apply sub_eq_zero.mp
  apply lift_zero
  filter_upwards [hm,transfer_columns hD hu i j, eventually_gt_atTop B,
    eventually_gt_atTop b] with p hd ht hp hb pp
  let : Fact p.Prime := ⟨pp⟩
  let ρ := Int.castRingHom (ZMod p)
  let M := PowerSeries.map ρ
  let G (a : Fin (d+1)) := M (F a.val)
  choose A hA ha using fun a ↦ hd a pp
  let Q (a : Fin (d+1)) := (P a).map ρ * A a
  have hQ (a) : (Q a).natDegree < p*D := by
    have h₁ : (P a).natDegree ≤ B := le_sup (f:=fun i ↦ (P i).natDegree) (mem_univ a)
    have h₂ : (A a).natDegree ≤ p*L :=
      (hA a).trans (Nat.mul_le_mul_left _ (le_sup (f:=fun i : Fin (d+1) ↦ w i.val) (mem_univ a)))
    dsimp [D,Q]
    apply lt_of_le_of_lt (Polynomial.natDegree_mul_le)
    rw [Nat.mul_succ]
    exact add_lt_add_of_lt_of_le (Polynomial.natDegree_map_le.trans_lt (h₁.trans_lt hp))
      h₂ |>.trans_eq (Nat.add_comm ..)

  have heq (a) : (Q a : PowerSeries (ZMod p)) * PowerSeries.expand p pp.ne_zero (G a) =
      M ((P a : ℤ⟦X⟧) * F a.val) := by
    have ha' : M (F a.val) = (A a : PowerSeries (ZMod p)) *
        PowerSeries.expand p pp.ne_zero (G a) := ha a
    rw [map_mul M, ha', ← mul_assoc]
    simp only [Q, Polynomial.coe_mul, Polynomial.polynomial_map_coe, M]
  have hz : ∑ a, (Q a : PowerSeries (ZMod p)) * PowerSeries.expand p pp.ne_zero (G a) = 0 := by
    simp_rw [heq, ← map_sum, he, map_zero]
  have hG (a) : PowerSeries.constantCoeff (G a) = 1 := by
    have h := PowerSeries.coeff_map ρ 0 (F a.val)
    rw [PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_zero_eq_constantCoeff, h0, map_one] at h
    exact h
  obtain ⟨v,hv,hv0⟩ := seed_cartier pp.pos hb G Q hG hQ hz
  have h := ht pp v (by
    intro n
    refine Eq.trans ?_ (hv n)
    apply sum_congr rfl
    intro t _
    have h := PowerSeries.coeff_map ρ n ((PowerSeries.X : ℤ⟦X⟧) ^ t.2.val * F t.1.val)
    rw [map_mul, map_pow, PowerSeries.map_X] at h
    exact congrArg (· * v t) h.symm)
  rw [hv0 j hD, hv0 i hD, heq, heq] at h
  simp only [M, PowerSeries.coeff_map, ρ, Int.coe_castRingHom] at h
  rw [Int.cast_sub, Int.cast_mul, Int.cast_mul, sub_eq_zero]
  exact h


/-- Dependence of normalized Lucas series implies a rational quotient
of two of the series occurring in the finite list. -/
theorem rational_quotient (h0 : ∀ i, PowerSeries.constantCoeff (F i) = 1)
    (hd : ∀ i, ∃ m, BoundedDigits (F i) m)
    (ha : ∃ d ≤ D, ∃ P : Fin (d+1) → Polynomial ℤ, (∃ i, P i ≠ 0) ∧
      ∑ i, (P i : ℤ⟦X⟧) * F i.val = 0) :
    ∃ i j : ℕ, i ≤ D ∧ j ≤ D ∧ i ≠ j ∧ ∃ P Q : Polynomial ℤ, P ≠ 0 ∧ Q ≠ 0 ∧
      (P : ℤ⟦X⟧) * F i = (Q : ℤ⟦X⟧) * F j := by
  have hf (i) : F i ≠ 0 := by intro h; have := h0 i; simp [h] at this
  obtain ⟨d,hd',P,he,⟨k,hk⟩,⟨i,j,hij,hi,hj⟩,hu⟩ := minimal_relation F hf ha
  obtain ⟨a,hak,ha⟩ : ∃ a, a ≠ k ∧ P a ≠ 0 := by
    by_cases h : i = k
    · exact ⟨j,h ▸ hij.symm,hj⟩
    · exact ⟨i,h,hi⟩
  let U := Polynomial.C ((P k).coeff 0) * P a
  let V := Polynomial.C ((P a).coeff 0) * P k
  have hU : U ≠ 0 := mul_ne_zero (Polynomial.C_ne_zero.mpr hk) ha
  have huv : (U : ℤ⟦X⟧) * F a.val = (V : ℤ⟦X⟧) * F k.val := by
    ext b
    simp only [U, V, Polynomial.coe_mul, Polynomial.coe_C, mul_assoc, PowerSeries.coeff_C_mul]
    exact proportional h0 hd he hu k a b
  refine ⟨a.val,k.val,by omega,by omega,fun h ↦ hak (Fin.ext h),U,V,hU,?_,huv⟩
  intro hv
  rw [hv, Polynomial.coe_zero, zero_mul] at huv
  exact mul_ne_zero (Polynomial.coe_eq_zero_iff.not.mpr hU) (hf _) huv

theorem Digits.powers (hd : Digits f) (n : ℕ) : BoundedDigits (f ^ n) n := by
  filter_upwards [hd] with p hp pp
  let : Fact p.Prime := ⟨pp⟩
  obtain ⟨A,ha,he⟩ := hp pp
  refine ⟨A^n,by rw [Polynomial.natDegree_pow, Nat.mul_comm p]; exact Nat.mul_le_mul_left _ ha,?_⟩
  rw [map_pow, Polynomial.coe_pow, map_pow]
  exact (congrArg (· ^ n) he).trans (mul_pow ..)

/-- A nontrivial algebraic relation forces two distinct powers to
have a quotient in the rational function field. -/
theorem Digits.power_relation (hd : Digits f) (h0 : PowerSeries.constantCoeff f = 1)
    (ha : ∃ d : ℕ, ∃ P : Fin (d+1) → Polynomial ℤ, (∃ i, P i ≠ 0) ∧
      ∑ i, (P i : ℤ⟦X⟧) * f ^ i.val = 0) :
    ∃ i j : ℕ, i ≠ j ∧ ∃ P Q : Polynomial ℤ, P ≠ 0 ∧ Q ≠ 0 ∧
      (P : ℤ⟦X⟧) * f ^ i = (Q : ℤ⟦X⟧) * f ^ j := by
  obtain ⟨d,h⟩ := ha
  obtain ⟨i,j,_,_,hij,hp⟩ := rational_quotient (F:=fun n ↦ f^n)
    (fun i ↦ by rw [map_pow,h0,one_pow]) (fun n ↦ ⟨n,hd.powers n⟩) ⟨d,le_rfl,h⟩
  exact ⟨i,j,hij,hp⟩

end
end BinomialPowerSums.LucasRelations
