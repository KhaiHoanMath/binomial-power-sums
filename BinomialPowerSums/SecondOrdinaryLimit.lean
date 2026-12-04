import BinomialPowerSums.HigherHarmonicGap
import BinomialPowerSums.FourthHarmonicLimits

/-! # The ordinary quartic Apéry limit

The fourth Taylor coefficient has five logarithmic-moment terms. The
three terms containing an odd harmonic gap have vanishing weighted mean.
The inverse-square and inverse-fourth-power sums give its two Basel terms.
-/

namespace BinomialPowerSums.Companions

open Finset Filter Topology

/-- The second positive even companion has limit `r*(5r+2)π⁴/360`
relative to its ordinary row, at every positive exponent. -/
theorem ordinaryCompanion_two_ratio_tendsto (s : ℕ) :
    Tendsto (fun n => (ordinaryCompanion (s+1) 2 n : ℝ)/(ordinary (s+1) n : ℝ)) atTop
      (𝓝 (((s : ℝ)+1)*(5*((s : ℝ)+1)+2)*Real.pi^4/360)) := by
  let r : ℝ := (s : ℝ)+1
  let A (n k : ℕ) := (harmonic k : ℝ)-harmonic (n-k)
  let B (n k : ℕ) := (harmonicSquare k : ℝ)+harmonicSquare (n-k)
  let C (n k : ℕ) := (harmonicPower 3 k : ℝ)-harmonicPower 3 (n-k)
  let D (n k : ℕ) := (harmonicPower 4 k : ℝ)+harmonicPower 4 (n-k)
  have h0 : Tendsto (fun n => ordinaryMean s n (fun k => (A n k)^4)) atTop (𝓝 0) := by
    simpa [A,show ∀ x : ℝ, |x|^4 = x^4 by intro x; exact (by decide : Even 4).pow_abs x] using
      ordinary_weighted_harmonicGap_pow_tendsto s 2
  have h1 : Tendsto (fun n => ordinaryMean s n (fun k => (A n k)^2* B n k)) atTop (𝓝 0) :=
    ordinary_weighted_harmonicGap_square_mixed_tendsto s
  have h2 : Tendsto (fun n => ordinaryMean s n (fun k => (B n k)^2)) atTop (𝓝 (Real.pi^4/9)) :=
    ordinary_weighted_harmonicSquare_sq_tendsto s
  have h3 : Tendsto (fun n => ordinaryMean s n (fun k => A n k * C n k)) atTop (𝓝 0) :=
    ordinary_weighted_harmonicGap_cube_tendsto s
  have h4 : Tendsto (fun n => ordinaryMean s n (D n)) atTop (𝓝 (Real.pi^4/45)) :=
    ordinary_weighted_harmonicFourth_tendsto s
  have H := (((((h0.const_mul (r^4)).add (h1.const_mul (6*r^3))).add (h2.const_mul (3*r^2))).add
    (h3.const_mul (8*r^2))).add (h4.const_mul (6*r))).const_mul (1/24)
  convert H using 1
  · funext n
    simp only [← ordinaryMean_mul,← ordinaryMean_add]
    dsimp only [ordinaryMean]
    have he := congrArg (fun q : ℚ => (q : ℝ)) (ordinaryCompanion_two_harmonic (s+1) n)
    push_cast at he
    have hm (k : ℕ) : (fourthHarmonicMoment (s+1) k (n-k) : ℝ) =
        r^4*(A n k)^4 + (6*r^3)*((A n k)^2*B n k) + (3*r^2)*(B n k)^2 +
        (8*r^2)*(A n k*C n k)+(6*r)*D n k := by
      simp [fourthHarmonicMoment,r,A,B,C,D]
      ring
    simp_rw [hm] at he
    simp_rw [mul_left_comm _ (1/24 : ℝ)]
    rw [← mul_sum,← he]
    ring
  · dsimp [r]
    congr 1
    ring

end BinomialPowerSums.Companions
