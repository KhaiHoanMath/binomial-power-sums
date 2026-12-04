import BinomialPowerSums.Pascal

/-! # Concentration of the ordinary deformation weights

Summation by parts gives a variance bound uniform in the exponent. It
controls the contribution of columns away from the center of a binomial row.
-/

namespace BinomialPowerSums

open Finset
noncomputable section

/-- The sign used in summation by parts for centered binomial moments. -/
theorem weighted_column_sign (n k s : ℕ) (hk : k ≤ n) :
    (2*(k:ℝ)+1-n)*(((k:ℝ)+1)*(n.choose (k+1):ℝ)^(s+1) -
      ((n:ℝ)-k)*(n.choose k:ℝ)^(s+1)) ≤ 0 := by
  let a : ℝ := n.choose k
  let b : ℝ := n.choose (k+1)
  have ha : 0 ≤ a := Nat.cast_nonneg _
  have hb : 0 ≤ b := Nat.cast_nonneg _
  have hnk : (k:ℝ) ≤ n := by exact_mod_cast hk
  have h : b*((k:ℝ)+1)=a*((n:ℝ)-k) := by
    dsimp [a,b]
    exact_mod_cast choose_shift_column n k hk
  change (2*(k:ℝ)+1-n)*(((k:ℝ)+1)*b^(s+1)-((n:ℝ)-k)*a^(s+1)) ≤ 0
  have hd : ((k:ℝ)+1)*b^(s+1)-((n:ℝ)-k)*a^(s+1) =
      (a*((n:ℝ)-k))*(b^s-a^s) := by
    simp only [pow_succ]
    linear_combination b^s*h
  rw [hd]
  have hw := mul_nonneg ha (sub_nonneg.mpr hnk)
  by_cases he : 2*(k:ℝ)+1 ≤ n
  · have hab : a ≤ b := by
      have := mul_nonneg ha (show 0 ≤ (n:ℝ)-(2*k+1) by linarith)
      nlinarith [Nat.cast_nonneg (α:=ℝ) k]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (mul_nonneg hw (sub_nonneg.mpr
      (pow_le_pow_left₀ ha hab s)))
  · have hba : b ≤ a := by
      have := mul_nonneg ha (show 0 ≤ (2*(k:ℝ)+1)-(n:ℝ) by linarith)
      nlinarith [Nat.cast_nonneg (α:=ℝ) k]
    exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (mul_nonpos_of_nonneg_of_nonpos hw
      (sub_nonpos.mpr (pow_le_pow_left₀ hb hba s)))

/-- Four times the unnormalized variance of the binomial-power weights
is at most the row number times their total mass. -/
theorem ordinary_variance_bound (s n : ℕ) :
    ∑ k ∈ range (n+1), (2*(k:ℝ)-n)^2 * (n.choose k:ℝ)^(s+1) ≤
      (n:ℝ) * ordinary (s+1) n := by
  let w (k : ℕ) := (n.choose k:ℝ)^(s+1)
  let A (k : ℕ) := (2*(k:ℝ)-1-n)*k*w k
  let B (k : ℕ) := (2*(k:ℝ)+1-n)*((n:ℝ)-k)*w k
  have hsum : (∑ k ∈ range (n+1), (A k - B k)) = ∑ k ∈ range n, (A (k+1)-B k) := by
    simp only [sum_sub_distrib]
    rw [sum_range_succ' A,sum_range_succ B]
    simp [A,B]
  have hle : ∑ k ∈ range (n+1), (A k-B k) ≤ 0 := by
    rw [hsum]
    apply sum_nonpos
    intro k hk
    calc
      A (k+1)-B k = _ := ?_
      _ ≤ 0 := weighted_column_sign n k s (le_of_lt (mem_range.mp hk))
    dsimp [A,B,w]
    push_cast
    ring
  have he : ∑ k ∈ range (n+1), ((2*(k:ℝ)-n)^2*w k-(n:ℝ)*w k) =
      ∑ k ∈ range (n+1), (A k-B k) := by
    apply sum_congr rfl
    intro k _
    dsimp [A,B]
    ring
  rw [← he,sum_sub_distrib,← mul_sum] at hle
  simpa [w,ordinary] using (sub_nonpos.mp hle)

/-- For any positive real window width t, the weight at distance at least
t from the center in the doubled column coordinate is at most n F / t². -/
theorem ordinary_tail_mass (s n : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    t^2 * ∑ k ∈ (range (n+1)).filter (fun k : ℕ ↦ t ≤ |2*(k:ℝ)-n|), (n.choose k:ℝ)^(s+1) ≤
      (n:ℝ)*ordinary (s+1) n := by
  rw [mul_sum]
  apply le_trans _ (ordinary_variance_bound s n)
  apply le_trans (Finset.sum_le_sum (g := fun k : ℕ ↦ (2*(k:ℝ)-n)^2*(n.choose k:ℝ)^(s+1)) ?_)
  · apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    intro i _ _
    positivity
  · intro k hk
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    simpa using (pow_le_pow_left₀ ht (mem_filter.mp hk).2 2)

end
end BinomialPowerSums
