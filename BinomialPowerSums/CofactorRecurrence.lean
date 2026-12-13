import BinomialPowerSums.CofactorRowSum
import BinomialPowerSums.CofactorKernel
import BinomialPowerSums.CofactorEndpoints
import BinomialPowerSums.CofactorLocalBound
import BinomialPowerSums.CofactorScaling

/-! # Least-width recurrences with the prescribed negative-row orders

The nonvanishing argument uses minimality of the known recurrence width.
A vanishing endpoint minor would give a shorter relation, and a relation
supported exclusively on the difference columns is impossible. This
avoids computing the leading determinant. For the existence statement,
a common monomial can raise the degree to the prescribed upper bound
without changing any multiplicity at a strictly negative row.
-/
namespace BinomialPowerSums.Cofactor

open Polynomial Finset Filter RationalCertificate
noncomputable section

/-- In the alternating case the polynomials are given in the binomial
row variable, so they are sampled at twice the sequence index. -/
def Holds {m : ℕ} (r q : ℕ) (p : Fin (m+1) → ℚ[X]) : Prop :=
  ∀ᶠ v : ℕ in atTop, ∑ i, (p i).eval ((q:ℚ)*v) *
    (if q = 1 then (ordinary r (v+i.val):ℚ)
     else (-1:ℚ)^i.val * (alternating r (v+i.val):ℚ)) = 0

theorem holds_ordinary {r m : ℕ} (p : Fin (m+1) → ℚ[X]) :
    Holds r 1 p ↔ ∀ᶠ v : ℕ in atTop,
      ∑ i, (p i).eval (v:ℚ) * (ordinary r (v+i.val):ℚ) = 0 := by
  simp [Holds]

theorem holds_alternating {r m : ℕ} (p : Fin (m+1) → ℚ[X]) :
    Holds r 2 p ↔ ∀ᶠ v : ℕ in atTop,
      ∑ i, (-1:ℚ)^i.val * (p i).eval (2*(v:ℚ)) * (alternating r (v+i.val):ℚ) = 0 := by
  simp only [Holds, Nat.cast_ofNat, show (2:ℕ) ≠ 1 by decide, if_false]
  simp only [mul_comm, mul_assoc]

theorem holds_factor {r q m : ℕ} (p : Fin (m+1) → ℚ[X]) (a : ℚ[X]) (ha : a ≠ 0)
    (hq : 0 < q) :
    Holds r q (fun i ↦ a * p i) ↔ Holds r q p := by
  have hfreq : ∀ᶠ v : ℕ in atTop, a.eval ((q:ℚ)*v) ≠ 0 := by
    have inj : Function.Injective (fun v : ℕ ↦ (q:ℚ)*v) := by
      intro u v h
      exact Nat.cast_injective (mul_left_cancel₀ (by positivity : (q:ℚ) ≠ 0) h)
    exact atTop_le_cofinite ((finite_setOfPred_isRoot ha).preimage inj.injOn).compl_mem_cofinite
  unfold Holds
  constructor
  · intro h
    filter_upwards [h, hfreq] with v hv hn
    simp only [eval_mul, mul_assoc, ← Finset.mul_sum] at hv
    exact (mul_eq_zero.mp hv).resolve_left hn
  · intro h
    filter_upwards [h] with v hv
    simp only [eval_mul, mul_assoc, ← Finset.mul_sum, hv, mul_zero]

variable {r q m n : ℕ}

theorem Holds.endpoints {p : Fin (m+1) → ℚ[X]} (h : Holds r q p)
    (hr : 0 < r) (hq : q = 1 ∨ q = 2) (h2 : q = 2 → 2 ≤ r)
    (hm : m = if q = 1 then (r+1)/2 else r/2)
    (hp : ∃ i, p i ≠ 0) :
    p 0 ≠ 0 ∧ p (Fin.last m) ≠ 0 := by
  rcases hq with rfl|rfl
  · exact ordinary_endpoints hr (by simpa using hm) p hp ((holds_ordinary p).mp h)
  · exact alternating_endpoints (h2 rfl) (by simpa using hm) p hp ((holds_alternating p).mp h)

theorem holds_of_columns (hr : 0 < r) (hn : m ≤ n) (hq : q = 1 ∨ q = 2)
    (c d ε : ℚ[X]) (hc : 2*c = X + ((q*m:ℕ):ℚ[X])) (hd : 2*d = 1)
    (hε : ε = if q = 1 then 1 else -1) (p : Fin (n+1) → ℚ[X])
    (hp : (∑ b, p b • cofactorColumn X (2*c) ε d r q m 0 (powers c d r q) b) = 0) :
    Holds r q (fun i ↦ p (front hn i)) := by
  rcases hq with rfl|rfl
  · simp only [if_true] at hε
    subst ε
    exact (holds_ordinary _).mpr (Eventually.of_forall (ordinary_relation hr hn c d hc hd p hp))
  · norm_num at hε
    subst ε
    exact (holds_alternating _).mpr (Eventually.of_forall (alternating_relation hr hn c d hc hd p hp))


/-- The exponent in (A.3) before taking its positive or negative part. -/
def signedOrder (r q m j : ℕ) : ℤ :=
  (r:ℤ) - 1 - (4/q:ℕ) * ((q*m-j:ℕ):ℤ)

/-- The coefficient degree is prescribed for a possibly nonprimitive
recurrence. Every row factor is recorded in the binomial variable. -/
structure DegreeWitness (r q m : ℕ) (p : Fin (m+1) → ℚ[X]) : Prop where
  first : p 0 ≠ 0
  last : p (Fin.last m) ≠ 0
  recurrence : Holds r q p
  degree : (rowDegree p : ℤ) = degreeAfterCancellation r q m
  factors : ∀ j, 0 < j → j ≤ q*m → ∀ i : Fin (m+1),
    (X + (j:ℚ[X])) ^ (if q*i.val < j then (-(signedOrder r q m j)).toNat
      else (signedOrder r q m j).toNat) ∣ p i

private theorem of_minors (hr : 0 < r) (hn : m ≤ n) (hq : q = 1 ∨ q = 2)
    (h2 : q = 2 → 2 ≤ r) (hm : m = if q = 1 then (r+1)/2 else r/2)
    (hN : n = r*(q*m)/2 + 1) (c d ε : ℚ[X])
    (hc : 2*c = X + ((q*m:ℕ):ℚ[X])) (hd : 2*d = 1)
    (hε : ε = if q = 1 then 1 else -1) :
    ∃ p : Fin (m+1) → ℚ[X], DegreeWitness r q m p := by
  let A := centeredMatrix r q m n c d ε
  let B := factorProduct (q*m) (commonOrder r q)
  have hb : B ≠ 0 := (factorProduct_monic _ _).ne_zero
  let P := fun i : Fin (m+1) ↦ signedMinor A (front hn i)
  have hP : Holds r q P :=
    holds_of_columns hr hn hq c d ε hc hd hε _ (centered_kernel c d ε hq hm hN hd hε)
  have h0 : P 0 ≠ 0 := by
    refine centered_minor_ne_zero c d ε (front hn 0) hr hn (Nat.zero_le m) hq hm hN hc hd hε ?_
    intro u hu hu0 b hb'
    by_contra hne
    have hv := holds_of_columns hr hn hq c d ε hc hd hε u hu
    have hi : ∃ i : Fin (m+1), u (front hn i) ≠ 0 :=
      ⟨⟨b.val,by omega⟩,hne⟩
    exact (hv.endpoints hr hq h2 hm hi).1 hu0

  choose Q he hf hg using fun i : Fin (m+1) ↦
    signed_minor_bound c d ε (front hn i) hr hn (Nat.le_of_lt_succ i.isLt) hq hm hN hc hd hε
  have heq : P = fun i ↦ B * Q i := funext he
  rw [heq] at hP h0
  have hqpos : 0 < q := by omega
  have recQ := (holds_factor Q B hb hqpos).mp hP
  obtain ⟨hQ0,hQl⟩ := recQ.endpoints hr hq h2 hm ⟨0,right_ne_zero_of_mul h0⟩
  obtain ⟨a,ha,hl,hdeg⟩ := scale_degree Q hQ0 hQl hg
  refine ⟨fun i ↦ a * Q i, ha, hl,
    (holds_factor Q a (left_ne_zero_of_mul ha) hqpos).mpr recQ, hdeg, ?_⟩
  intro j hj hl' i
  have hdiv := residual_at_row (i:=i.val) (q:=q) (m:=m) (r:=r) hj hl' (hf i)
  rw [exponent_formula hq hm hj hl'] at hdiv
  exact dvd_mul_of_dvd_right hdiv a

/-- Theorem A.3 for either family. The signed minors give the
recurrence and the common product is removed before scaling. -/
theorem degree_witness (hr : 0 < r) (hq : q = 1 ∨ q = 2)
    (h2 : q = 2 → 2 ≤ r) (hm : m = if q = 1 then (r+1)/2 else r/2) :
    ∃ p : Fin (m+1) → ℚ[X], DegreeWitness r q m p := by
  let d := C (1/2:ℚ)
  have hd : 2 * d = 1 := by rw [← map_ofNat C 2, ← map_mul]; norm_num
  have hn : m ≤ r * (q*m) / 2 + 1 := by
    by_cases h : r = 1
    · have hq' : q = 1 := by omega
      rw [if_pos hq'] at hm
      omega
    have hmq : m ≤ q*m := Nat.le_mul_of_pos_left m (by omega)
    have hmr := Nat.mul_le_mul (show 2 ≤ r by omega) hmq
    omega
  refine of_minors hr hn hq h2 hm rfl (d * (X + ((q*m:ℕ):ℚ[X]))) d _ ?_ hd rfl
  rw [← mul_assoc, hd, one_mul]

theorem ordinary_degree_witness (r : ℕ) (hr : 0 < r) :
    ∃ p : Fin ((r+1)/2+1) → ℚ[X], DegreeWitness r 1 ((r+1)/2) p :=
  degree_witness hr (Or.inl rfl) (by omega) rfl

theorem alternating_degree_witness (r : ℕ) (hr : 2 ≤ r) :
    ∃ p : Fin (r/2+1) → ℚ[X], DegreeWitness r 2 (r/2) p :=
  degree_witness (by omega) (Or.inr rfl) (fun _ ↦ hr) rfl

end
end BinomialPowerSums.Cofactor
