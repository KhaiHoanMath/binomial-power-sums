import BinomialPowerSums.WeightedHarmonicGap
import BinomialPowerSums.WeightedHarmonicSquare

/-! # The first nonconstant ordinary Apéry limit -/

namespace BinomialPowerSums.Companions

open Filter Topology Finset

/-- For every positive exponent, the quotient of the first nonconstant
ordinary deformation coefficient by the seed tends to r π²/6. -/
theorem ordinary_first_apery_limit (s : ℕ) :
    Tendsto (fun n : ℕ ↦ (ordinaryCompanion (s+1) 1 n : ℝ)/(ordinary (s+1) n : ℝ))
      atTop (𝓝 (((s+1 : ℕ):ℝ)*Real.pi^2/6)) := by
  let r : ℝ := (s+1 : ℕ)
  let w (n k : ℕ) := (n.choose k : ℝ)^(s+1)
  let H (n k : ℕ) := (harmonicSquare k : ℝ)+(harmonicSquare (n-k) : ℝ)
  let T (n k : ℕ) := ((harmonic k:ℝ)-harmonic (n-k))^2
  have hp (n : ℕ) : 2*(ordinaryCompanion (s+1) 1 n : ℝ) =
      r * (∑ k ∈ range (n+1), w n k*H n k) + r^2 * (∑ k ∈ range (n+1), w n k*T n k) := by
    have h := congrArg (fun x : ℚ ↦ (x:ℝ)) (ordinaryCompanion_one_harmonic (s+1) n)
    push_cast at h
    rw [mul_sum,mul_sum,← sum_add_distrib]
    rw [h]
    apply sum_congr rfl
    intro k _
    dsimp [r,w,H,T]
    push_cast
    ring
  have h := (((ordinary_weighted_harmonicSquare_tendsto s).const_mul (r/2)).add
    ((ordinary_weighted_harmonicGap_tendsto s).const_mul (r^2/2)))
  convert h using 1
  · funext n
    change (ordinaryCompanion (s+1) 1 n : ℝ)/_ = r/2 *
      ((∑ k ∈ range (n+1),w n k*H n k)/_) + r^2/2*((∑ k ∈ range (n+1),w n k*T n k)/_)
    linear_combination (1/2/(ordinary (s+1) n:ℝ)) * hp n
  · congr 1
    ring

end BinomialPowerSums.Companions
