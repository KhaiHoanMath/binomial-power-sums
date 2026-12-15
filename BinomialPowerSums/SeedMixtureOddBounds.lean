import BinomialPowerSums.CoincidentBoundaryBounds
import BinomialPowerSums.PrimeJetFranelBoundary
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.Mul

/-!
# The logarithmically divergent Euler derivative of each odd ordinary seed

For r = 2m+3, normalize by 2^(rn) and apply (1+θ)^m. The resulting
coefficients lie between positive multiples of 1/(n+1). For the lower
bound Jensen's inequality compares the binomial moment to the cubic
one. The upper bound uses the central entry of Pascal's triangle.
-/

namespace BinomialPowerSums.SeedMixture.OddSeeds

open Coincident.HarmonicRank PrimeJet Finset
noncomputable section
set_option maxHeartbeats 450000

def mass (r n : ℕ) : ℝ := (ordinary r n : ℝ) / ((2:ℝ)^r)^n

def weighted (r m n : ℕ) : ℝ := ((n:ℝ)+1)^m * mass r n

private def prob (n k : ℕ) : ℝ := (n.choose k : ℝ) / (2:ℝ)^n

private theorem sum_prob (n : ℕ) : ∑ k ∈ range (n+1), prob n k = 1 := by
  unfold prob
  rw [← sum_div,← Nat.cast_sum,Nat.sum_range_choose]
  push_cast
  exact div_self (by positivity)

private theorem moment (n m : ℕ) : mass (2*m+3) n =
    ∑ k ∈ range (n+1), prob n k * ((prob n k)^2)^(m+1) := by
  have he (x : ℝ) : x * (x^2)^(m+1) = x^(2*m+3) := by
    rw [← pow_mul,show 2*m+3=2*(m+1)+1 by omega,pow_succ,mul_comm]
  simp_rw [he]
  have hp : ((2:ℝ)^(2*m+3))^n = ((2:ℝ)^n)^(2*m+3) := by
    rw [← pow_mul,← pow_mul,Nat.mul_comm]
  simp only [mass,hp,ordinary,Nat.cast_sum,Nat.cast_pow,sum_div,prob,div_pow]

private theorem prob_sq (n k : ℕ) : (prob n k)^2 ≤ 2/((n:ℝ)+1) := by
  have hp : prob n k ≤ (peak n:ℝ)/(2:ℝ)^n :=
    div_le_div_of_nonneg_right (by exact_mod_cast choose_le_peak n k) (by positivity)
  refine (pow_le_pow_left₀ (by unfold prob; positivity) hp 2).trans ?_
  rw [div_pow,div_le_div_iff₀ (by positivity) (by positivity),← pow_mul,Nat.mul_comm n 2,
    pow_mul]
  norm_num
  exact peak_square_bound n

theorem weighted_bounds (m n : ℕ) :
    (1/4:ℝ)^(m+1) / ((n:ℝ)+1) ≤ weighted (2*m+3) m n ∧
    weighted (2*m+3) m n ≤ 2^(m+1) / ((n:ℝ)+1) := by
  have hs := sum_prob n
  have hn (k : ℕ) : 0 ≤ prob n k := by unfold prob; positivity
  have hl : (1/4:ℝ)/((n:ℝ)+1) ≤ ∑ k ∈ range (n+1), prob n k * (prob n k)^2 := by
    have hc := moment n 0
    simp only [Nat.mul_zero,Nat.zero_add,pow_one] at hc
    rw [← hc]
    have he : mass 3 n = normalized n := by norm_num [mass,normalized]
    rw [he]
    refine le_trans ?_ (franel_bounds n).1
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have hj := (convexOn_pow (𝕜 := ℝ) (m+1)).map_sum_le
    (fun k _ => hn k) hs (p := fun k => (prob n k)^2) (fun k _ => Set.mem_Ici.mpr (sq_nonneg (prob n k)))
  simp only [smul_eq_mul] at hj
  have ha (c : ℝ) : ((n:ℝ)+1)^m * (c/((n:ℝ)+1))^(m+1) =
      c^(m+1)/((n:ℝ)+1) := by
    rw [div_pow,pow_succ ((n:ℝ)+1)]
    field_simp
  rw [weighted,moment,← ha (1/4),← ha 2]
  constructor
  · exact mul_le_mul_of_nonneg_left
      ((pow_le_pow_left₀ (by positivity) hl (m+1)).trans hj) (by positivity)
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    calc
      _ ≤ ∑ k ∈ range (n+1), prob n k * (2/((n:ℝ)+1))^(m+1) :=
        sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (sq_nonneg _) (prob_sq n k) _) (hn k)
      _ = _ := by rw [← sum_mul,hs,one_mul]

end
end BinomialPowerSums.SeedMixture.OddSeeds
