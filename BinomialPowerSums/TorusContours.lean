import BinomialPowerSums.TorusMoments
import Mathlib.MeasureTheory.Integral.CircleAverage

/-! # Conversion of normalized torus averages to logarithmic contour integrals -/

namespace BinomialPowerSums.TorusSymbol

open MeasureTheory Complex Real AddCircle
noncomputable section

/-- Normalized Haar measure on the angular circle corresponds to
`(2πi)⁻¹ du/u` on the positively oriented complex unit circle. -/
theorem one_circle_contour (f : ℂ → ℂ) :
    (∫ t : UnitAddCircle, f (circleCoord t) ∂haarAddCircle) =
      (2*(π:ℂ)*I)⁻¹ * circleIntegral (fun z ↦ z⁻¹ * f z) 0 1 := by
  have ht (x : ℝ) : circleCoord (x : UnitAddCircle) = circleMap 0 1 (2*π*x) := by
    rw [circleCoord, fourier_coe_apply]
    simp only [Int.cast_one, mul_one, Complex.ofReal_one, div_one, circleMap,
      ofReal_mul,ofReal_ofNat,zero_add,one_mul]
    congr 1
    ring
  have h := intervalIntegral.integral_comp_mul_left (a := (0:ℝ)) (b := 1)
    (fun θ ↦ f (circleMap 0 1 θ)) (show 2*π ≠ 0 by positivity)
  rw [integral_haarAddCircle,inv_one, one_smul,
    ← UnitAddCircle.intervalIntegral_preimage 0 (fun t ↦ f (circleCoord t))]
  simp only [zero_add,ht]
  change (∫ x in (0:ℝ)..1, (fun θ ↦ f (circleMap 0 1 θ)) (2*π*x)) = _
  rw [h,mul_zero,mul_one,← circleAverage_def, circleAverage_eq_circleIntegral (by norm_num : (1:ℝ)≠0)]
  simp only [sub_zero, smul_eq_mul]

/-- Integration of `f(u)∏duᵢ/uᵢ` along the product of oriented unit circles. -/
def logarithmicContour : (d : ℕ) → ((Fin d → ℂ) → ℂ) → ℂ
  | 0, f => f Fin.elim0
  | d+1, f => circleIntegral (fun z ↦ z⁻¹ * logarithmicContour d (fun v ↦ f (Fin.cons z v))) 0 1

private theorem coord_cons {d : ℕ} (z : UnitAddCircle) (v : Fin d → UnitAddCircle) :
    (fun i ↦ circleCoord (Fin.cons (α := fun _ : Fin (d+1) ↦ UnitAddCircle) z v i)) = Fin.cons (circleCoord z) (fun j ↦ circleCoord (v j)) := by
  funext i; refine Fin.cases ?_ (fun j ↦ ?_) i <;> rfl

/-- In every dimension the product Haar normalization agrees with the
manuscript's `(2πi)⁻ᵈ` contour normalization. Continuity is required
only on the real integration torus. -/
theorem haar_eq_logarithmicContour (d : ℕ) (f : (Fin d → ℂ) → ℂ)
    (hc : Continuous (fun v : Fin d → UnitAddCircle ↦ f (fun i ↦ circleCoord (v i)))) :
    (∫ v : Fin d → UnitAddCircle, f (fun i ↦ circleCoord (v i)) ∂torusHaar (Fin d)) =
      (2*(π:ℂ)*I)⁻¹ ^ d * logarithmicContour d f := by
  induction d with
  | zero =>
    have he (v : Fin 0 → UnitAddCircle) :
        (fun i ↦ circleCoord (v i)) = Fin.elim0 := funext (fun i ↦ i.elim0)
    simp [he, logarithmicContour]
  | succ d ih =>
    let F (x : UnitAddCircle × (Fin d → UnitAddCircle)) :=
      f (Fin.cons (circleCoord x.1) (fun i ↦ circleCoord (x.2 i)))
    have hc' : Continuous F := by
      have hl : Continuous (fun x : UnitAddCircle × (Fin d→UnitAddCircle) ↦ Fin.cons (α := fun _ : Fin (d+1) ↦ UnitAddCircle) x.1 x.2) := by
        apply continuous_pi
        intro i
        exact Fin.cases continuous_fst (fun j ↦ (continuous_apply j).comp continuous_snd) i
      simpa only [F,Function.comp_def,coord_cons] using hc.comp hl
    have hf := hc'.integrable_of_hasCompactSupport (μ := haarAddCircle.prod (torusHaar (Fin d)))
      (HasCompactSupport.of_compactSpace _)
    have hp : (∫ v : Fin (d+1) → UnitAddCircle, f (fun i ↦ circleCoord (v i)) ∂torusHaar (Fin (d+1))) =
        ∫ x, F x ∂haarAddCircle.prod (torusHaar (Fin d)) := by
      rw [torusHaar, ← ((measurePreserving_piFinSuccAbove
        (fun _ : Fin (d+1) ↦ (haarAddCircle : Measure UnitAddCircle)) 0).symm).integral_comp']
      simp only [MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,Fin.insertNth_zero,
        Equiv.coe_fn_mk,cast_eq,coord_cons]
      rfl
    rw [hp,integral_prod F hf]
    have hi (x : UnitAddCircle) :
        (∫ y, F (x,y) ∂torusHaar (Fin d)) = (2*(π:ℂ)*I)⁻¹ ^ d *
          logarithmicContour d (fun v ↦ f (Fin.cons (circleCoord x) v)) :=
      ih (fun v : Fin d → ℂ ↦ f (Fin.cons (circleCoord x) v)) (hc'.comp (continuous_const.prodMk continuous_id))
    simp_rw [hi, integral_const_mul]
    rw [one_circle_contour (fun z ↦ logarithmicContour d (fun v ↦ f (Fin.cons z v))), pow_succ]
    exact (mul_assoc ..).symm

end
end BinomialPowerSums.TorusSymbol
