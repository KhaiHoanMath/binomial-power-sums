import BinomialPowerSums.SharedPrimeSquare

/-!
# A denominator jump at one of two adjacent coefficients

The common clearing of rows `p,p+1` detects the first power of `p` in
the numerator of a linear combination. In the power series `W` this
combination occurs, up to integral terms, as the coefficient at `p+1`
minus four times the coefficient at `p`. Thus a jump of height
`2*j-1` must occur at one of these indices.
-/

namespace BinomialPowerSums.PrimeJet.SharedPrime

open Finset PowerSeries Companions Filter
open scoped PowerSeries

noncomputable section

def difference (s t j p : ℕ) : ℚ :=
  (first s j : ℚ) * (ordinaryCompanion (t+1) j (p+1) - 2 * ordinaryCompanion (t+1) j p) -
  (first t j : ℚ) * (ordinaryCompanion (s+1) j (p+1) - 2 * ordinaryCompanion (s+1) j p)

variable {p s t j : ℕ}

/-- The difference loses exactly one power of `p`, uniformly in the index. -/
theorem difference_den (hs : 1 ≤ s) (hst : s < t) (hj : 0 < j) :
    ∀ᶠ p : ℕ in atTop, p.Prime → denExponent p (difference s t j p) = 2*j-1 := by
  let B := first s j * (2 * (t+2*j).choose t) * (t-s)
  have hB : 0 < B := by
    have hc : 0 < (t+2*j).choose t := Nat.choose_pos (by omega)
    exact Nat.mul_pos (Nat.mul_pos (first_pos _ _) (by positivity)) (by omega)
  filter_upwards [eventually_gt_atTop 2, eventually_gt_atTop B] with p hp2 hb hp
  let : Fact p.Prime := ⟨hp⟩
  let M := Nat.lcmUpto (p+1)
  let D := M / p
  have hlog : p.log (p+1) = 1 := Nat.log_eq_one_iff'.2 ⟨by omega, by nlinarith [hp.two_le]⟩
  have hMp : M.factorization p = 1 := by simp [M, Nat.factorization_lcmUpto _ hp, hlog]
  have hD : (D : ZMod p) ≠ 0 := by
    apply mt (ZMod.natCast_eq_zero_iff _ _).mp
    have h := primePower_lcm_unit (a := 1) (N := p+1) hp (by simp) (by rw [show 1+1=2 by rfl]; nlinarith [hp.two_le])
    rwa [pow_one] at h
  obtain ⟨a,b,ha,hb',hab,hA⟩ := cleared_pair p s j hp hp2.ne' hs
  obtain ⟨c,d,hc,hd,hcd,hC⟩ := cleared_pair p t j hp hp2.ne' (by omega)
  let z := (first s j : ℤ) * (d - 2*c) - (first t j : ℤ) * (b - 2*a)
  have hz : (M:ℚ)^(2*j) * difference s t j p = z := by
    unfold difference z
    push_cast
    rw [← ha, ← hb', ← hc, ← hd]
    unfold M
    ring
  let u : ZMod (p^2) :=
    (first s j : ZMod (p^2)) * ((t+1:ℕ) : ZMod (p^2)) * c -
      (first t j : ZMod (p^2)) * ((s+1:ℕ) : ZMod (p^2)) * a
  have hzu : (z : ZMod (p^2)) = p * u := by
    unfold z u
    simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat, hab, hcd]
    ring
  let φ := ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p)
  have hu : φ u = (B : ZMod p) * (D : ZMod p)^(2*j) := by
    unfold u
    simp only [map_sub, map_mul, map_natCast, map_intCast, hA, hC]
    unfold D M B first
    simp only [Nat.cast_mul, Nat.cast_sub hst.le]
    push_cast
    ring
  have hB' : (B : ZMod p) ≠ 0 := fun h ↦ hb.not_ge (Nat.le_of_dvd hB
    ((ZMod.natCast_eq_zero_iff _ _).mp h))
  obtain ⟨h1,h2⟩ := dvd_once_of_residue_square hp hzu
    (show φ u ≠ 0 by rw [hu]; exact mul_ne_zero hB' (pow_ne_zero _ hD))
  exact den_factorization_of_scaled_once hp (Nat.lcmUpto_pos _) hMp (by omega) hz h1 h2

private theorem subs {x y : ℚ} (hx : denExponent p x = 0) (hy : denExponent p y = 0) :
    denExponent p (x-y) = 0 := by
  rw [sub_eq_add_neg]
  apply Nat.eq_zero_of_le_zero
  apply (den_add _ _ _).trans
  simpa [hx, show denExponent p (-y) = denExponent p y by simp [denExponent]] using hy.le

private theorem scale_nat (n : ℕ) (x : ℚ) :
    denExponent p ((n:ℚ) * x) ≤ denExponent p x := by
  apply (den_mul p _ _).trans
  simp [denExponent]

private theorem convolution (s t j : ℕ) (hp : p.Prime) :
    denExponent p (coeff (p+1) (F s * U t j) - 4 * coeff p (F s * U t j) -
      (ordinaryCompanion (t+1) j (p+1) - 2 * ordinaryCompanion (t+1) j p)) = 0 := by
  let g (n k : ℕ) := coeff k (U t j) * coeff (n-k) (F s)
  have h (n : ℕ) : denExponent p (∑ k ∈ range p, g n k) = 0 := by
    apply Nat.eq_zero_of_le_zero
    apply den_sum
    intro k hk
    apply (den_mul _ _ _).trans
    rw [before t j hp (mem_range.mp hk)]
    simp [F, denExponent]
  have he (n : ℕ) : coeff n (F s * U t j) = ∑ k ∈ range (n+1), g n k := by
    rw [mul_comm, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have ha : g p p = ordinaryCompanion (t+1) j p := by simp [g, U, F]
  have hb : g (p+1) (p+1) = ordinaryCompanion (t+1) j (p+1) := by simp [g, U, F]
  have hc : g (p+1) p = ordinaryCompanion (t+1) j p * 2 := by simp [g, U, F]
  rw [he, he, sum_range_succ, sum_range_succ, sum_range_succ, ha, hb, hc]
  have hd := subs (h (p+1))
    (Nat.eq_zero_of_le_zero ((scale_nat (p := p) 4 _).trans_eq (h p)))
  norm_num at hd
  convert hd using 2
  ring

/-- The linear combination of adjacent coefficients has exact exponent
`2*j-1` in the reduced denominator. -/
theorem W_adjacent (hs : 1 ≤ s) (hst : s < t) (hj : 0 < j) :
    ∀ᶠ p : ℕ in atTop, p.Prime →
      denExponent p (coeff (p+1) (W s t j) - 4 * coeff p (W s t j)) = 2*j-1 := by
  filter_upwards [difference_den hs hst hj] with p h hp
  have h₁ := Nat.eq_zero_of_le_zero ((scale_nat (p := p) (first s j) _).trans_eq
    (convolution s t j hp))
  have h₂ := Nat.eq_zero_of_le_zero ((scale_nat (p := p) (first t j) _).trans_eq
    (convolution t s j hp))
  have h₀ : denExponent p
      (coeff (p+1) (W s t j) - 4 * coeff p (W s t j) - difference s t j p) = 0 := by
    simp only [W, map_sub, coeff_C_mul, difference]
    convert subs h₁ h₂ using 2
    ring
  have he := denExponent_add_eq p (lt_of_eq_of_lt h₀ (show 0 < denExponent p
    (difference s t j p) by rw [h hp]; omega))
  rwa [sub_add_cancel, h hp] at he

/-- The first of the two adjacent indices to exceed the earlier weight. -/
def pivot (s t j p : ℕ) :=
  if 2*(j-1) < denExponent p (coeff p (W s t j)) then p else p+1

theorem pivot_bounds (s t j p : ℕ) : p ≤ pivot s t j p ∧ pivot s t j p ≤ p+1 := by
  unfold pivot
  split <;> omega

theorem tendsto_pivot (s t j : ℕ) : Tendsto (pivot s t j) atTop atTop :=
  tendsto_atTop_mono (fun p ↦ (pivot_bounds s t j p).1) tendsto_id

/-- The first-order cancellation places the jump strictly between
the weight `2*j` and the lower weight `2*(j-1)`. -/
theorem W_weak (hs : 1 ≤ s) (hst : s < t) (hj : 0 < j) :
    WeakJump (pivot s t j) (2*(j-1)) (W s t j) := by
  filter_upwards [W_adjacent hs hst hj, eventually_gt_atTop 2] with p h hp2 hp
  unfold pivot
  split
  · rename_i hhit
    exact ⟨fun i hi ↦ (W_before s t j hp hi).trans_le (Nat.zero_le _), hhit⟩
  rename_i hmiss
  constructor
  · intro i hi
    rcases (Nat.le_of_lt_succ hi).eq_or_lt with rfl | hlt
    · rw [allowance, if_neg (by omega)]
      exact le_of_not_gt hmiss
    · exact (W_before s t j hp hlt).trans_le (Nat.zero_le _)
  · have h₄ : denExponent p (-(4 * coeff p (W s t j))) ≤ denExponent p (coeff p (W s t j)) := by
      simpa [denExponent] using scale_nat (p := p) 4 (coeff p (W s t j))
    have hh := den_add p (coeff (p+1) (W s t j)) (-(4 * coeff p (W s t j)))
    rw [← sub_eq_add_neg, h hp] at hh
    omega

end

end BinomialPowerSums.PrimeJet.SharedPrime
