import BinomialPowerSums.TorusContours
import BinomialPowerSums.CompanionRationalPeriods

/-! # The companion periods with algebraic logarithmic differentials

On the unit circle the conjugate variable is its reciprocal. This turns
the torus factors in the regularized polynomial pair into Laurent rational
functions on the algebraic torus. The compact real cubes supply the
remaining differentials in the mixed period.
-/

namespace BinomialPowerSums.HarmonicPeriods

open TorusSymbol MeasureTheory Set Finset Complex Real MvPolynomial AddCircle
open scoped ComplexConjugate
noncomputable section

/-- Rational Laurent expression on the affine algebraic torus and cube variables. -/
def laurentBlock (s : ℕ) (e : (Bool×ℕ) →₀ ℕ) (x y : ℂ)
    (v : (i : Block e) → Fin (i.1.val.2+1) → ℝ) (u : Fin s → ℂ) : ℂ :=
  regularBlockKernel e (x*∏ i, (1+u i)) (y*∏ i, (1+(u i)⁻¹)) v

private theorem laurentBlock_on_torus (s : ℕ) (e : (Bool×ℕ) →₀ ℕ) (x y : ℂ)
    (v : (i : Block e) → Fin (i.1.val.2+1) → ℝ) (t : Fin s → UnitAddCircle) :
    laurentBlock s e x y v (fun i ↦ circleCoord (t i)) =
      regularBlockKernel e (x*torusProduct t) (y*conj (torusProduct t)) v := by
  have hv (i : Fin s) : (circleCoord (t i))⁻¹ = conj (circleCoord (t i)) :=
    Complex.inv_eq_conj (show ‖circleCoord (t i)‖=1 from Circle.norm_coe _)
  simp [laurentBlock,torusProduct,hv]

private theorem continuous_parameter_eval {κ X : Type*} [TopologicalSpace X] (v : κ → ℝ)
    (p : PeriodPolynomial κ) {A B : X → ℂ} (hA : Continuous A) (hB : Continuous B) :
    Continuous (fun t ↦ evaluate v (A t) (B t) p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa only [evaluate,eval₂Hom_C] using
      (continuous_const : Continuous (fun _ : X ↦ eval₂Hom (Rat.castHom ℂ) (fun i ↦ (v i:ℂ)) a))
  | add p q hp hq => simpa only [map_add,Pi.add_def] using hp.add hq
  | mul_X p j hp =>
    simp only [map_mul]
    apply hp.mul
    cases j <;> simpa [evaluate] using (by first | exact hA | exact hB)

private theorem continuous_laurent_torus (s : ℕ) (e : (Bool×ℕ) →₀ ℕ) (x y : ℂ)
    (h : (2:ℝ)^s*(‖x‖+‖y‖)<1) (v : (i : Block e) → Fin (i.1.val.2+1) → ℝ)
    (hv : ∀ i k, v i k ∈ Set.Icc 0 1) :
    Continuous (fun t : Fin s → UnitAddCircle ↦ laurentBlock s e x y v (fun i ↦ circleCoord (t i))) := by
  simp only [laurentBlock_on_torus]
  unfold regularBlockKernel
  apply Continuous.div
  · apply continuous_parameter_eval <;> fun_prop
  · apply continuous_parameter_eval <;> fun_prop
  · intro t
    exact regularBlockKernel_den_ne_zero e _ _ _ ((norm_torus_arguments_le _ _ _ t).trans_lt h) hv

/-- Each bivariate period, with its original normalization and its actual
rational Laurent integrand, is an integral of logarithmic contour periods over
the independent unit cubes. -/
theorem rationalBlockPeriod_eq_contour (s : ℕ) (e : (Bool×ℕ) →₀ ℕ) (x y : ℂ)
    (h : (2:ℝ)^s*(‖x‖+‖y‖)<1) :
    rationalBlockPeriod s e x y = (2*(π:ℂ)*I)⁻¹ ^ s *
      ∫ v, logarithmicContour s (laurentBlock s e x y v) ∂blockMeasure e := by
  rw [rationalBlockPeriod,integral_prod_symm _ (integrable_regularBlock s e x y h),
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_block_interior e] with v hv
  have hc := continuous_laurent_torus s e x y h v (fun i k ↦ Ioo_subset_Icc_self (hv i k))
  simpa only [laurentBlock_on_torus] using haar_eq_logarithmicContour s (laurentBlock s e x y v) hc

end
end BinomialPowerSums.HarmonicPeriods
