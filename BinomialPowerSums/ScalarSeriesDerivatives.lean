import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecificLimits.Normed

/-! # Derivatives of a scalar power series on its entire convergence ball -/

namespace BinomialPowerSums.ScalarSeriesDerivatives
open Filter Topology FormalMultilinearSeries
open scoped ENNReal NNReal
noncomputable section

def coefficients (a : ℕ → ℝ) (k n : ℕ) : ℝ :=
  ((n+k).descFactorial k:ℝ)*a (n+k)

@[simp] theorem coefficients_zero (a : ℕ → ℝ) : coefficients a 0 = a := by
  funext n
  simp [coefficients]

theorem coefficients_succ (a : ℕ → ℝ) (k n : ℕ) :
    coefficients a (k+1) n = (n+1)*coefficients a k (n+1) := by
  simp only [coefficients,Nat.descFactorial_succ]
  rw [show n+(k+1)-k=n+1 by omega]
  push_cast
  rw [show n+(k+1)=n+1+k by omega]
  ring

private theorem derivSeries_eq (a : ℕ → ℝ) :
    (ContinuousLinearMap.apply ℝ ℝ (1:ℝ)).compFormalMultilinearSeries
      (ofScalars ℝ a).derivSeries = ofScalars ℝ (fun n ↦ (n+1)*a (n+1)) := by
  funext n
  apply ContinuousMultilinearMap.ext
  intro v
  change ((ofScalars ℝ a).derivSeries n v) 1 =
    (ofScalars ℝ (fun n ↦ (n+1)*a (n+1)) n) v
  simp only [FormalMultilinearSeries.apply_eq_prod_smul_coeff,
    _root_.smul_apply,smul_eq_mul,derivSeries_coeff_one,
    coeff_ofScalars,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]

theorem hasFPowerSeriesOnBall_deriv {f : ℝ → ℝ} {a : ℕ → ℝ} {r : ℝ≥0∞}
    (h : HasFPowerSeriesOnBall f (ofScalars ℝ a) 0 r) :
    HasFPowerSeriesOnBall (deriv f) (ofScalars ℝ (fun n ↦ (n+1)*a (n+1))) 0 r := by
  have hd := (ContinuousLinearMap.apply ℝ ℝ (1:ℝ)).comp_hasFPowerSeriesOnBall h.fderiv
  rw [derivSeries_eq] at hd
  exact hd

theorem hasFPowerSeriesOnBall_iteratedDeriv {f : ℝ → ℝ} {a : ℕ → ℝ} {r : ℝ≥0∞}
    (h : HasFPowerSeriesOnBall f (ofScalars ℝ a) 0 r) (k : ℕ) :
    HasFPowerSeriesOnBall (iteratedDeriv k f) (ofScalars ℝ (coefficients a k)) 0 r := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [iteratedDeriv_succ]
    have hd := hasFPowerSeriesOnBall_deriv ih
    simpa only [← coefficients_succ] using hd

theorem hasSum_iteratedDeriv {f : ℝ → ℝ} {a : ℕ → ℝ} {r : ℝ≥0∞}
    (h : HasFPowerSeriesOnBall f (ofScalars ℝ a) 0 r) (k : ℕ)
    {x : ℝ} (hx : x ∈ Metric.eball (0:ℝ) r) :
    HasSum (fun n ↦ coefficients a k n*x^n) (iteratedDeriv k f x) := by
  simpa only [zero_add,ofScalars_apply_eq',smul_eq_mul] using
    (hasFPowerSeriesOnBall_iteratedDeriv h k).hasSum hx

theorem bounded_radius {a : ℕ → ℝ} {C : ℝ} (hC : ∀ n,|a n| ≤ C) :
    (1:ℝ≥0∞) ≤ (ofScalars ℝ a).radius := by
  apply le_radius_of_bound _ C (r := 1)
  intro n
  simpa only [ofScalars_norm,NNReal.coe_one,one_pow,mul_one,Real.norm_eq_abs] using hC n

theorem bounded_powerSeries {a : ℕ → ℝ} {C : ℝ} (hC : ∀ n,|a n| ≤ C) :
    HasFPowerSeriesOnBall (fun x : ℝ ↦ ∑' n,a n*x^n) (ofScalars ℝ a) 0 1 := by
  have hR := bounded_radius hC
  have h := ((ofScalars ℝ a).hasFPowerSeriesOnBall (lt_of_lt_of_le (by norm_num) hR)).mono
    (by norm_num : (0:ℝ≥0∞) < 1) hR
  change HasFPowerSeriesOnBall (ofScalarsSum a) _ _ _ at h
  simpa only [ofScalarsSum_eq_tsum,smul_eq_mul] using h

end
end BinomialPowerSums.ScalarSeriesDerivatives
