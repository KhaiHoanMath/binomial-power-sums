import BinomialPowerSums.PositiveConstants
import BinomialPowerSums.DeformationCoefficients
import BinomialPowerSums.BulkLimit

/-!
# The ordinary Apéry convolution in all degrees

Every coefficient of the two-sided binomial deformation obeys the Newton
recursion supplied by its logarithmic derivative. Uniform limits on the
central window respect this finite recursion, in every Taylor degree.
-/

namespace BinomialPowerSums.AperyConstants

open Filter Finset Companions PowerSeries
open scoped Topology

private noncomputable abbrev rationalCoeff (d : ℕ) (f : PowerSeries ℚ) : ℚ := coeff d f

/-- The real coefficient of `(πt/sin(πt))^r` obtained by rescaling the
literal rational inverse-sinc Taylor series. -/
noncomputable def targetCoeff (r d : ℕ) : ℝ :=
  Real.pi^d * (rationalCoeff d (sinc⁻¹^r) : ℝ)

@[simp] theorem targetCoeff_zero (r : ℕ) : targetCoeff r 0 = 1 := by
  simp [targetCoeff,rationalCoeff, coeff_zero_eq_constantCoeff_apply]

/-- The coefficient recursion of the proposed limit series. The logarithmic
coefficients are those of `1-x cot(x)`, rescaled by powers of π. -/
theorem targetCoeff_log_recurrence (r d : ℕ) :
    (d+1:ℝ)*targetCoeff r (d+1) = (r:ℝ)*∑ i ∈ range (d+1),
      targetCoeff r (d-i) * (Real.pi^(i+1) * (rationalCoeff (i+1) (1-cosine*sinc⁻¹) : ℝ)) := by
  let f := sinc⁻¹^r
  let g := 1-cosine*sinc⁻¹
  have h : (d+1:ℝ)*(rationalCoeff (d+1) f:ℝ) =
      (r:ℝ)*∑ i ∈ range (d+1), (rationalCoeff (d-i) f:ℝ)*(rationalCoeff (i+1) g:ℝ) := by
    exact_mod_cast sinc_inv_pow_recurrence r d
  change (d+1:ℝ) * (Real.pi^(d+1) * (rationalCoeff (d+1) f:ℝ)) = _
  rw [mul_left_comm, h,mul_left_comm (Real.pi^(d+1)),mul_sum]
  congr 1
  apply sum_congr rfl
  intro i hi
  have hpi : Real.pi^(d+1) = Real.pi^(d-i)*Real.pi^(i+1) := by
    rw [←pow_add,show d-i+(i+1)=d+1 by have := mem_range.mp hi; omega]
  rw [hpi]
  dsimp [targetCoeff,f,g]
  ring

/-- Normalized deformation coefficients converge in the central window to
the coefficients of the inverse-sinc target whenever their logarithmic
harmonic moments have the corresponding central limits. -/
theorem deformationCoeff_bulk_of_logarithm (z : ℕ → ℝ)
    (hz : ∀ i, Real.pi^(i+1)*(rationalCoeff (i+1) (1-cosine*sinc⁻¹) : ℝ) = z i)
    (hbulk : ∀ i, BulkLimit (fun n k =>
      (harmonicPower (i+1) k:ℝ) + (-1:ℝ)^(i+1)*(harmonicPower (i+1) (n-k):ℝ)) (z i))
    (r d : ℕ) : BulkLimit (fun n k => (deformationCoeff r k (n-k) d:ℝ)) (targetCoeff r d) := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    cases d with
    | zero => simpa only [deformationCoeff_zero, Rat.cast_one,targetCoeff_zero] using BulkLimit.const 1
    | succ d =>
      let t (i : ℕ) := targetCoeff r (d-i) * z i
      let b (i n k : ℕ) := (deformationCoeff r k (n-k) (d-i):ℝ) *
        ((harmonicPower (i+1) k:ℝ) + (-1:ℝ)^(i+1)*(harmonicPower (i+1) (n-k):ℝ))
      have hb (i) (_ : i ∈ range (d+1)) : BulkLimit (b i) (t i) :=
        (ih (d-i) (by omega)).mul (hbulk i)
      have hsum := (BulkLimit.sum (range (d+1)) b t hb).smul ((r:ℝ)/(d+1))
      have hD : (d:ℝ)+1 ≠ 0 := by positivity
      have target : ((r:ℝ)/(d+1)) * ∑ i ∈ range (d+1), t i = targetCoeff r (d+1) := by
        have hh := targetCoeff_log_recurrence r d
        simp_rw [hz] at hh
        dsimp [t]
        field_simp
        linarith
      rw [target] at hsum
      apply hsum.congr
      intro n k _
      have hh : (d+1:ℝ)*(deformationCoeff r k (n-k) (d+1):ℝ) =
          (r:ℝ)*∑ i ∈ range (d+1), b i n k := by
        dsimp [b]
        exact_mod_cast deformationCoeff_succ r k (n-k) d
      field_simp
      linarith

/-- Averaging the bulk limit gives the ordinary companion ratio in every
degree. -/
theorem ordinary_apery_of_logarithm (z : ℕ → ℝ)
    (hz : ∀ i, Real.pi^(i+1)*(rationalCoeff (i+1) (1-cosine*sinc⁻¹) : ℝ) = z i)
    (hbulk : ∀ i, BulkLimit (fun n k =>
      (harmonicPower (i+1) k:ℝ) + (-1:ℝ)^(i+1)*(harmonicPower (i+1) (n-k):ℝ)) (z i))
    (s j : ℕ) :
    Tendsto (fun n : ℕ => (ordinaryCompanion (s+1) j n:ℝ) / (ordinary (s+1) n:ℝ))
      atTop (𝓝 ((phi (s+1) j:ℝ)*Real.pi^(2*j))) := by
  have h := (deformationCoeff_bulk_of_logarithm z hz hbulk (s+1) (2*j)).weighted s
  convert h using 1
  · funext n
    rw [ordinaryCompanion_eq_sum_deformationCoeff]
    push_cast
    rfl
  · congr 1
    exact mul_comm _ _

end BinomialPowerSums.AperyConstants
