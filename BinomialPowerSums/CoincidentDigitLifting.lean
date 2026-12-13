import BinomialPowerSums.CoincidentDigitContraction

/-!
# Rational residues at arbitrary high digit

Sparse contraction lifts in every deformation degree. In particular,
`p^(2*j) U(p*a+b)` reduces to `U(a) F(b)` for any positive high digit `a`,
once the prime is sufficiently large. The analogous signed-row statement
also holds in every degree, extending the earlier linear coefficient formula.
-/

namespace BinomialPowerSums.Coincident
open Finset Filter PowerSeries Companions LucasRelations ArithmeticTransfer
open scoped PowerSeries
noncomputable section

/-- Lifting an entire sparse-row contraction coefficient by coefficient. -/
theorem residue_of_sparse_contraction (e : ℤ) (p a b s d : ℕ)
    (hp : p.Prime) (hl : p ≤ p*a+b) (hu : p*a+b < p^2) (A : ℤ)
    (hrow : ∀ v : ℕ → ZMod p, (∀ i < p*a+b, ¬p ∣ i+1 → v i = 0) →
      row e (s+1) (p*a+b) v = C (A : ZMod p) *
        row e (s+1) a (fun i => v (p*(i+1)-1))) :
    padicNorm p ((p:ℚ)^d * coeff d (row e (s+1) (p*a+b) reciprocalWeight) -
      (A:ℚ) * coeff d (row e (s+1) a reciprocalWeight)) < 1 := by
  let : Fact p.Prime := ⟨hp⟩
  let N := p*a+b
  let M := Nat.lcmUpto N
  let D := M/p
  have hM : p*D = M := Nat.mul_div_cancel' (Finset.dvd_lcm (f := id)
    (mem_Icc.mpr ⟨hp.pos,hl⟩ : p ∈ Icc 1 N))
  have hunit : ¬p ∣ D := by
    simpa only [pow_one] using primePower_lcm_unit (a := 1) hp
      (by simpa only [pow_one] using hl) hu
  let w (i : ℕ) : ℤ := (M/(i+1) : ℕ)
  let v (i : ℕ) : ZMod p := (M/(i+1) : ℕ)
  let u (i : ℕ) : ℤ := (D/(i+1) : ℕ)
  have hd (i : ℕ) (hi : i < a) : i+1 ∣ D := by
    apply Nat.dvd_of_mul_dvd_mul_left hp.pos
    rw [hM]
    exact Finset.dvd_lcm (f := id) (mem_Icc.mpr ⟨Nat.mul_pos hp.pos (Nat.succ_pos i),
      (Nat.mul_le_mul_left p hi).trans (Nat.le_add_right _ _)⟩ : p*(i+1) ∈ Icc 1 N)
  have hv : ∀ i < N, ¬p ∣ i+1 → v i = 0 := by
    intro i hi hn
    apply (ZMod.natCast_eq_zero_iff _ _).mpr
    exact primePower_lcm_weight_vanishes (a := 1) hp
      (by simpa only [pow_one] using hl) hi (by simpa only [pow_one] using hn)
  let z := coeff d (row e (s+1) N w)
  let y := coeff d (row e (s+1) a u)
  have hZ : (M:ℚ)^d * coeff d (row e (s+1) N reciprocalWeight) = z := by
    simpa only [coeff_rescale,coeff_map,Int.coe_castRingHom] using congrArg (coeff d)
      (rescale_row_eq_integer e (s+1) N M (fun _ hi => succ_dvd_rowLCM hi))
  have hY : (D:ℚ)^d * coeff d (row e (s+1) a reciprocalWeight) = y := by
    simpa only [coeff_rescale,coeff_map,Int.coe_castRingHom] using congrArg (coeff d)
      (rescale_row_eq_integer e (s+1) a D hd)
  let φ := Int.castRingHom (ZMod p)
  have hred : PowerSeries.map φ (row e (s+1) N w) =
      C (A : ZMod p) * PowerSeries.map φ (row e (s+1) a u) := by
    have hm : PowerSeries.map φ (row e (s+1) N w) = row e (s+1) N v := by
      simp only [φ,map_row,w,v,Int.coe_castRingHom,Int.cast_natCast]
    rw [hm,hrow v hv,map_row]
    congr 1
    apply row_congr_weights
    intro i _
    simp only [v,u,φ,Int.coe_castRingHom,Int.cast_natCast,Nat.sub_add_cancel
      (Nat.mul_pos hp.pos (Nat.succ_pos i)),← hM,Nat.mul_div_mul_left _ _ hp.pos]
  have hres : (z : ZMod p) = (A : ZMod p)*(y:ZMod p) := by
    simpa only [φ,coeff_map,Int.coe_castRingHom,coeff_C_mul] using congrArg (coeff d) hred
  have hdiv : (p:ℤ) ∣ z-A*y := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,Int.cast_mul,sub_eq_zero]
    exact hres
  have h := (padicNorm.int_lt_one_iff _).mpr hdiv
  have he : ((z-A*y : ℤ) : ℚ) = (D:ℚ)^d *
      ((p:ℚ)^d * coeff d (row e (s+1) N reciprocalWeight) -
        (A:ℚ) * coeff d (row e (s+1) a reciprocalWeight)) := by
    rw [Int.cast_sub,Int.cast_mul,← hZ,← hY,← hM,Nat.cast_mul,mul_pow]
    ring
  have hD : padicNorm p ((D:ℚ)^d) = 1 := by
    simpa only [Nat.cast_pow] using (padicNorm.nat_eq_one_iff (D^d)).mpr
      (fun hh => hunit (hp.dvd_of_dvd_pow hh))
  rw [he,padicNorm.mul,hD,one_mul] at h
  exact h

/-- Every ordinary deformation coefficient in the two-digit region. -/
theorem ordinary_digit (p a b s d : ℕ) (hp : p.Prime) (hb : b < p)
    (hl : p ≤ p*a+b) (hu : p*a+b < p^2) :
    padicNorm p ((p:ℚ)^d * coeff d (ordinarySeries (s+1) (p*a+b)) -
      (ordinary (s+1) b : ℚ) * coeff d (ordinarySeries (s+1) a)) < 1 := by
  apply residue_of_sparse_contraction 1 p a b s d hp hl hu (ordinary (s+1) b)
  intro v hv
  simpa only [Int.cast_natCast,map_natCast] using
    ordinary_contraction p a b s hp hb v hv

/-- Every signed deformation coefficient in the two-digit region. -/
theorem signed_digit (p a b s d : ℕ) (hp : p.Prime) (ho : Odd p) (hb : b < p)
    (hl : p ≤ p*a+b) (hu : p*a+b < p^2) :
    padicNorm p ((p:ℚ)^d * coeff d (row (-1) (s+1) (p*a+b) reciprocalWeight) -
      (signedRow (s+1) b : ℚ) * coeff d (row (-1) (s+1) a reciprocalWeight)) < 1 := by
  apply residue_of_sparse_contraction (-1) p a b s d hp hl hu (signedRow (s+1) b)
  intro v hv
  simpa only [map_intCast] using
    HalfBlocks.signed_contraction p a b s hp ho hb v hv

/-- At every fixed positive high digit, ordinary companions satisfy a
Lucas-type scaled residue, with no bound on the companion index. -/
theorem ordinary_high_digit_tracks (a b s j : ℕ) (ha : 0 < a) :
    Tracks (fun p => (p:ℚ)^(2*j) * ordinaryCompanion (s+1) j (p*a+b))
      (ordinaryCompanion (s+1) j a * (ordinary (s+1) b : ℚ)) := by
  filter_upwards [eventually_gt_atTop (a+b+2)] with p hlarge hp
  have hb : b < p := by omega
  have hl : p ≤ p*a+b := by
    calc p = p*1 := by omega
         _ ≤ p*a := Nat.mul_le_mul_left p ha
         _ ≤ p*a+b := Nat.le_add_right _ _
  have hu : p*a+b < p^2 := by
    calc p*a+b < p*a+p := Nat.add_lt_add_left hb _
         _ = p*(a+1) := by ring
         _ ≤ p*p := Nat.mul_le_mul_left p (by omega)
         _ = p^2 := by ring
  simpa only [ordinaryCompanion,mul_comm] using ordinary_digit p a b s (2*j) hp hb hl hu

/-- The normalized alternating deformation, including both outer signs. -/
theorem alternating_digit (p a b s d : ℕ) (hp : p.Prime) (ho : Odd p) (hb : 2*b < p)
    (hl : p ≤ 2*(p*a+b)) (hu : 2*(p*a+b) < p^2) :
    padicNorm p ((p:ℚ)^d * coeff d (alternatingSeries (s+1) (p*a+b)) -
      (alternating (s+1) b : ℚ) * coeff d (alternatingSeries (s+1) a)) < 1 := by
  let : Fact p.Prime := ⟨hp⟩
  have h2 : p*(2*a)+2*b = 2*(p*a+b) := by ring
  have h := signed_digit p (2*a) (2*b) s d hp ho hb (by omega) (by omega)
  rw [h2] at h
  have hscale (n : ℕ) : coeff d (alternatingSeries (s+1) n) =
      (-1:ℚ)^n * coeff d (row (-1) (s+1) (2*n) reciprocalWeight) := by
    unfold alternatingSeries
    rw [show (-1:ℚ⟦X⟧)^n = C ((-1:ℚ)^n) by simp,coeff_C_mul]
  have hs : (-1:ℚ)^(p*a+b) = (-1:ℚ)^(a+b) := by
    rw [pow_add,pow_mul,ho.neg_one_pow,pow_add]
  have hab : (alternating (s+1) b : ℚ) = (-1:ℚ)^b * (signedRow (s+1) (2*b) : ℚ) := by
    change (((-1:ℤ)^b * signedRow (s+1) (2*b) : ℤ) : ℚ) = _
    push_cast
    rfl
  have he : (p:ℚ)^d * coeff d (alternatingSeries (s+1) (p*a+b)) -
      (alternating (s+1) b : ℚ) * coeff d (alternatingSeries (s+1) a) =
      (-1:ℚ)^(a+b) * ((p:ℚ)^d * coeff d (row (-1) (s+1) (2*(p*a+b)) reciprocalWeight) -
        (signedRow (s+1) (2*b) : ℚ) * coeff d (row (-1) (s+1) (2*a) reciprocalWeight)) := by
    rw [hscale,hscale,hs,hab,pow_add]
    ring
  have hunit : padicNorm p ((-1:ℚ)^(a+b)) = 1 := by
    rcases neg_one_pow_eq_or ℚ (a+b) with hh|hh <;> rw [hh] <;> simp
  rwa [he,padicNorm.mul,hunit,one_mul]

/-- Arbitrary positive high digits for the alternating companions, with no
bound on the companion index. The low digit is fixed as the prime grows. -/
theorem alternating_high_digit_tracks (a b s j : ℕ) (ha : 0 < a) :
    Tracks (fun p => (p:ℚ)^(2*j) * alternatingCompanion (s+1) j (p*a+b))
      (alternatingCompanion (s+1) j a * (alternating (s+1) b : ℚ)) := by
  filter_upwards [eventually_gt_atTop (2*(a+b+2))] with p hlarge hp
  have ho : Odd p := hp.odd_of_ne_two (by omega)
  have hb : 2*b < p := by omega
  have hl : p ≤ 2*(p*a+b) := by
    have hpa := Nat.mul_le_mul_left p ha
    omega
  have hu : 2*(p*a+b) < p^2 := by
    calc 2*(p*a+b) = p*(2*a)+2*b := by ring
         _ < p*(2*a)+p := Nat.add_lt_add_left hb _
         _ = p*(2*a+1) := by ring
         _ ≤ p*p := Nat.mul_le_mul_left p (by omega)
         _ = p^2 := by ring
  simpa only [alternatingCompanion,mul_comm] using alternating_digit p a b s (2*j) hp ho hb hl hu

end
end BinomialPowerSums.Coincident
