import BinomialPowerSums.CoincidentHarmonicAsymptotics
import BinomialPowerSums.HalfOdd

/-! # The dominant coefficient in the odd signed harmonic row -/
namespace BinomialPowerSums.Coincident.OddHarmonicRank
open Finset Filter PowerSeries Companions HarmonicRank
open scoped Topology PowerSeries
noncomputable section

def harmonicSum (n : ℕ) : ℚ := ∑ i ∈ range n, reciprocalWeight i

def weight (n k : ℕ) : ℚ :=
  (-1:ℚ)^(n+k) * (harmonicSum k - harmonicSum (2*n+1-k))

theorem choose_step {n k : ℕ} (hk : k < n) :
    (2*n+1).choose k < (2*n+1).choose (k+1) := by
  have hp := Nat.choose_pos (by omega : k ≤ 2*n+1)
  have h := Nat.mul_lt_mul_of_pos_left (show k+1 < 2*n+1-k by omega) hp
  rw [← Nat.choose_succ_right_eq] at h
  exact Nat.lt_of_mul_lt_mul_right h

theorem choose_left_strict {n k : ℕ} (hk : k < n) :
    (2*n+1).choose k < (2*n+1).choose n := by
  have hdiv : (2*n+1)/2=n := by omega
  exact (choose_step hk).trans_le (by
    simpa only [peak,hdiv] using choose_le_peak (2*n+1) (k+1))

theorem odd_peak (n : ℕ) : peak (2*n+1) = (2*n+1).choose n := by
  unfold peak
  congr 1
  omega

theorem choose_eq_odd_peak_iff {n k : ℕ} (hk : k ≤ 2*n+1) :
    (2*n+1).choose k = peak (2*n+1) ↔ k=n ∨ k=n+1 := by
  rw [odd_peak]
  constructor
  · intro he
    by_cases hl : k < n
    · exact False.elim ((choose_left_strict hl).ne he)
    by_cases hr : n+1 < k
    · have hc := choose_left_strict (show 2*n+1-k < n by omega)
      rw [Nat.choose_symm hk] at hc
      exact False.elim (hc.ne he)
    · omega
  · rintro (rfl|rfl)
    · rfl
    · rw [← Nat.choose_symm (show n+1 ≤ 2*n+1 by omega)]
      congr 1
      omega

theorem weight_middle (n : ℕ) : weight n n = -reciprocalWeight n := by
  unfold weight harmonicSum
  rw [show 2*n+1-n=n+1 by omega,sum_range_succ]
  have h : (-1:ℚ)^(n+n)=1 := Even.neg_one_pow ⟨n,rfl⟩
  rw [h,one_mul]
  ring

theorem weight_next (n : ℕ) : weight n (n+1) = -reciprocalWeight n := by
  unfold weight harmonicSum
  rw [show 2*n+1-(n+1)=n by omega,sum_range_succ]
  have h : (-1:ℚ)^(n+(n+1)) = -1 := Odd.neg_one_pow ⟨n,by omega⟩
  rw [h]
  ring

def leading (n : ℕ) : ℝ :=
  ∑ k ∈ range (2*n+1+1), if (2*n+1).choose k = peak (2*n+1) then (weight n k:ℝ) else 0

theorem leading_neg (n : ℕ) : leading n < 0 := by
  apply Finset.sum_neg'
  · intro k hk
    split_ifs with he
    · rcases (choose_eq_odd_peak_iff (mem_range_succ_iff.mp hk)).mp he with hk₀|hk₁
      · rw [hk₀,weight_middle,Rat.cast_neg]
        have h : (0:ℚ) < reciprocalWeight n := by unfold reciprocalWeight; positivity
        exact le_of_lt (neg_neg_of_pos (by exact_mod_cast h))
      · rw [hk₁,weight_next,Rat.cast_neg]
        have h : (0:ℚ) < reciprocalWeight n := by unfold reciprocalWeight; positivity
        exact le_of_lt (neg_neg_of_pos (by exact_mod_cast h))
    · exact le_rfl
  · refine ⟨n,mem_range.mpr (by omega),?_⟩
    rw [if_pos (odd_peak n).symm,weight_middle,Rat.cast_neg]
    have h : (0:ℚ) < reciprocalWeight n := by unfold reciprocalWeight; positivity
    exact neg_neg_of_pos (by exact_mod_cast h)

/-- A finite binomial sum retains precisely the maximal central terms
when the exponent tends to infinity. The weights can have either sign. -/
theorem weighted_limit (N : ℕ) (w : ℕ → ℝ) :
    Tendsto (fun r : ℕ => (∑ k ∈ range (N+1), (N.choose k:ℝ)^r*w k) / (peak N:ℝ)^r)
      atTop (𝓝 (∑ k ∈ range (N+1), if N.choose k = peak N then w k else 0)) := by
  have hp : (0:ℝ) < peak N := by exact_mod_cast peak_pos N
  have h (k : ℕ) (_hk : k ∈ range (N+1)) :
      Tendsto (fun r : ℕ => ((N.choose k:ℝ)/(peak N:ℝ))^r*w k) atTop
        (𝓝 (if N.choose k=peak N then w k else 0)) := by
    by_cases he : N.choose k=peak N
    · simp only [he,div_self (ne_of_gt hp),one_pow,one_mul]
      exact tendsto_const_nhds
    · have hlt : N.choose k < peak N := lt_of_le_of_ne (choose_le_peak N k) he
      have ht := tendsto_pow_atTop_nhds_zero_of_lt_one
        (show (0:ℝ) ≤ (N.choose k:ℝ)/(peak N:ℝ) by positivity)
        ((div_lt_one hp).mpr (by exact_mod_cast hlt))
      simpa only [if_neg he,zero_mul] using ht.mul_const (w k)
  convert tendsto_finsetSum (range (N+1)) h using 1
  ext r
  simp only [sum_div,div_pow]
  apply sum_congr rfl
  intro k _
  ring

end
end BinomialPowerSums.Coincident.OddHarmonicRank
