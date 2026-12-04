import BinomialPowerSums.FourthCoefficient
import BinomialPowerSums.PrimePowers
import Mathlib.RingTheory.PowerSeries.Derivative

/-! # Logarithmic derivative of the finite deformation

For any finite pair of deformed side factors, the logarithmic derivative
has coefficients given by signed harmonic power sums. Its Cauchy product
with the original series yields a recursion in the Taylor degree.
-/

namespace BinomialPowerSums.Companions

open Finset PowerSeries

noncomputable section

private def logSide (w : ℕ → ℚ) (k : ℕ) : PowerSeries ℚ :=
  ∑ i ∈ range k, C (w i)*geometric (w i)

private theorem derivative_geometric (a : ℚ) :
    derivative ℚ (geometric a) = C a*(geometric a)^2 := by
  ext d
  rw [coeff_derivative,coeff_C_mul,show 2=1+1 by decide,coeff_geometric_pow]
  simp [Nat.choose_one_right,pow_succ]
  ring

private theorem derivative_side (w : ℕ → ℚ) (k : ℕ) :
    derivative ℚ (side w k) = side w k * logSide w k := by
  induction k with
  | zero => simp [side,logSide]
  | succ k ih =>
    rw [show side w (k+1) = side w k * geometric (w k) by simp [side,prod_range_succ],
      show logSide w (k+1)=logSide w k + C (w k)*geometric (w k) by simp [logSide,sum_range_succ]]
    rw [Derivation.leibniz,ih,derivative_geometric]
    simp only [smul_eq_mul]
    ring

private theorem coeff_logSide (w : ℕ → ℚ) (k i : ℕ) :
    coeff i (logSide w k) = ∑ h ∈ range k, (w h)^(i+1) := by
  simp [logSide,pow_succ',mul_comm]

/-- Coefficient at degree `d` of the normalized pair of side factors. -/
def deformationCoeff (r k l d : ℕ) : ℚ :=
  coeff d ((side reciprocalWeight k * side (fun h => -reciprocalWeight h) l)^r)

@[simp] theorem deformationCoeff_zero (r k l : ℕ) : deformationCoeff r k l 0 = 1 := by
  simp [deformationCoeff,coeff_zero_eq_constantCoeff,side]

/-- The logarithmic-derivative recursion for every coefficient of the two-sided deformation. -/
theorem deformationCoeff_succ (r k l d : ℕ) :
    (d+1 : ℚ)*deformationCoeff r k l (d+1) =
    (r : ℚ)*∑ i ∈ range (d+1), deformationCoeff r k l (d-i)*
      (harmonicPower (i+1) k+(-1 : ℚ)^(i+1)*harmonicPower (i+1) l) := by
  let w := reciprocalWeight
  let v := fun i => -reciprocalWeight i
  let f := side w k * side v l
  let g := logSide w k + logSide v l
  have hf : derivative ℚ f = f*g := by
    dsimp [f,g]
    rw [Derivation.leibniz,derivative_side,derivative_side]
    simp only [smul_eq_mul]
    ring
  have hpow : derivative ℚ (f^r) = C (r : ℚ) * (g*f^r) := by
    cases r with
    | zero => simp
    | succ r =>
      rw [derivative_pow,hf,Nat.succ_sub_one,pow_succ]
      push_cast
      simp only [map_add,map_natCast,map_one]
      ring
  have hg (i : ℕ) : coeff i g = harmonicPower (i+1) k + (-1 : ℚ)^(i+1)*harmonicPower (i+1) l := by
    simp only [g,map_add,coeff_logSide,w,v,harmonicPower,mul_sum]
    apply congrArg (_ + ·)
    apply sum_congr rfl
    intro h _
    rw [← mul_pow]
    simp
  have h := congrArg (coeff d) hpow
  rw [coeff_derivative,coeff_C_mul,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  simp only [hg] at h
  simpa [deformationCoeff,f,w,v,mul_comm] using h

/-- Summing normalized Taylor coefficients against binomial weights gives each ordinary companion. -/
theorem ordinaryCompanion_eq_sum_deformationCoeff (r j n : ℕ) :
    ordinaryCompanion r j n = ∑ k ∈ range (n+1), (n.choose k : ℚ)^r * deformationCoeff r k (n-k) (2*j) := by
  simp only [ordinaryCompanion,ordinarySeries,row,one_pow,one_mul,map_sum]
  apply sum_congr rfl
  intro k _
  have he : ((((n.choose k : ℤ)^r : ℤ) : PowerSeries ℚ)) = PowerSeries.C ((n.choose k : ℚ)^r) := by simp
  rw [he,coeff_C_mul]
  rfl

end

end BinomialPowerSums.Companions
