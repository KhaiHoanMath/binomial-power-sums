import BinomialPowerSums.Companions
import Mathlib.NumberTheory.Harmonic.Defs

/-! # The second Taylor coefficient as a harmonic moment

For geometric factors the first logarithmic coefficient is the weight
and the second logarithmic derivative is the square of the weight.
These two quantities add under multiplication, including multiplicities.
-/

namespace BinomialPowerSums.Companions

open Finset PowerSeries

noncomputable section

/-- The sum of the inverse squares of the integers from one through `n`. -/
def harmonicSquare (n : ℕ) : ℚ := ∑ i ∈ range n, (reciprocalWeight i)^2

private def logCoefficients (f : PowerSeries ℚ) (a b : ℚ) : Prop :=
  constantCoeff f = 1 ∧ coeff 1 f = a ∧ 2*coeff 2 f = b+a^2

private theorem coeff_two_mul' (f g : PowerSeries ℚ) :
    coeff 2 (f*g) = constantCoeff f * coeff 2 g + coeff 1 f * coeff 1 g +
      coeff 2 f * constantCoeff g := by
  rw [coeff_mul, show antidiagonal 2 = {(0,2),(1,1),(2,0)} by decide]
  simp [coeff_zero_eq_constantCoeff]
  ring

private theorem logCoefficients_mul {f g : PowerSeries ℚ} {a b c d : ℚ}
    (hf : logCoefficients f a b) (hg : logCoefficients g c d) :
    logCoefficients (f*g) (a+c) (b+d) := by
  obtain ⟨hf0,hf1,hf2⟩ := hf
  obtain ⟨hg0,hg1,hg2⟩ := hg
  refine ⟨by simp [hf0,hg0],by simp [coeff_one_mul,hf0,hg0,hf1,hg1],?_⟩
  rw [coeff_two_mul',hf0,hg0,hf1,hg1]
  linear_combination hf2+hg2

private theorem logCoefficients_pow {f : PowerSeries ℚ} {a b : ℚ}
    (hf : logCoefficients f a b) (r : ℕ) : logCoefficients (f^r) (r*a) (r*b) := by
  induction r with
  | zero => simp [logCoefficients,PowerSeries.coeff_one]
  | succ r ih =>
    simpa only [pow_succ,Nat.cast_succ,add_mul,one_mul] using logCoefficients_mul ih hf

private theorem logCoefficients_side (w : ℕ → ℚ) (k : ℕ) :
    logCoefficients (side w k) (∑ i ∈ range k, w i) (∑ i ∈ range k, (w i)^2) := by
  induction k with
  | zero => simp [logCoefficients,side,PowerSeries.coeff_one]
  | succ k ih =>
    have hg : logCoefficients (geometric (w k)) (w k) ((w k)^2) := by
      simp [logCoefficients]; ring
    simpa only [side,prod_range_succ,sum_range_succ] using logCoefficients_mul ih hg

/-- Degree two of the deformed pair of binomial side factors. -/
theorem coeff_two_deformed_factors (r k l : ℕ) :
    2*coeff 2 ((side reciprocalWeight k * side (fun i => -reciprocalWeight i) l)^r) =
      (r : ℚ)*(harmonicSquare k+harmonicSquare l) + (r : ℚ)^2*(harmonic k-harmonic l)^2 := by
  have h := (logCoefficients_pow (logCoefficients_mul
    (logCoefficients_side reciprocalWeight k)
    (logCoefficients_side (fun i => -reciprocalWeight i) l)) r).2.2
  simpa [harmonicSquare,harmonic,reciprocalWeight,sub_eq_add_neg,mul_pow] using h

/-- The first positive even companion as a binomially weighted harmonic moment. -/
theorem ordinaryCompanion_one_harmonic (r n : ℕ) :
    2*ordinaryCompanion r 1 n = ∑ k ∈ range (n+1), (n.choose k : ℚ)^r *
      ((r : ℚ)*(harmonicSquare k + harmonicSquare (n-k)) +
        (r : ℚ)^2*(harmonic k - harmonic (n-k))^2) := by
  simp only [ordinaryCompanion,ordinarySeries,row,Nat.mul_one,one_pow,one_mul,map_sum,mul_sum]
  apply sum_congr rfl
  intro k _
  have he : ((((n.choose k : ℤ)^r : ℤ) : PowerSeries ℚ)) = PowerSeries.C ((n.choose k : ℚ)^r) := by simp
  rw [he,coeff_C_mul]
  linear_combination (n.choose k : ℚ)^r * coeff_two_deformed_factors r k (n-k)

end

end BinomialPowerSums.Companions
