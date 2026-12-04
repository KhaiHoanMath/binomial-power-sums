import BinomialPowerSums.TorusMoments
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! # The maximum of the alternating torus symbol -/

namespace BinomialPowerSums.TorusSymbol

open Complex AddCircle Spectra Set Filter Topology

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
/-- Every tuple of unit complex numbers admits angular coordinates. -/
theorem circleCoord_tuple {z : ι → ℂ} (hz : ∀ i, ‖z i‖ = 1) :
    ∃ x : ι → UnitAddCircle, circleCoord ∘ x = z := by
  let w (i : ι) : Circle := ⟨z i, mem_sphere_zero_iff_norm.mpr (hz i)⟩
  let e := AddCircle.homeomorphCircle (show (1:ℝ) ≠ 0 by norm_num)
  refine ⟨fun i ↦ e.symm (w i), ?_⟩
  funext i
  change fourier 1 (e.symm (w i)) = z i
  rw [fourier_one, ← AddCircle.homeomorphCircle_apply (show (1:ℝ) ≠ 0 by norm_num)]
  exact congrArg (fun v : Circle ↦ (v:ℂ)) (e.apply_symm_apply (w i))

private theorem stationary_max (x : ι → UnitAddCircle)
    (hM : ∀ y : ι → UnitAddCircle, (2*(torusProduct y).im)^2 ≤ (2*(torusProduct x).im)^2) :
    ∀ i, alternatingGradient (circleCoord ∘ x) i = 0 := by
  intro i
  let z := circleCoord ∘ x
  let g := fun t : ℝ ↦ alternatingSymbol (rotate z i t)
  have hz (j : ι) : ‖z j‖ = 1 := Circle.norm_coe _
  have hrot (t : ℝ) (j : ι) : ‖rotate z i t j‖ = 1 := by
    by_cases he : j=i
    · subst j; simp [rotate, hz, norm_exp_ofReal_mul_I]
    · simp [rotate, Function.update_of_ne he, hz]
  have hval (t : ℝ) (y : ι → UnitAddCircle) (hy : circleCoord ∘ y = rotate z i t) :
      g t = ((2*(torusProduct y).im)^2 : ℝ) := by
    change alternatingSymbol (rotate z i t) = _
    rw [← hy, alternating_symbol_real]
  have hreal (t : ℝ) : ((g t).re : ℂ) = g t := by
    obtain ⟨y,hy⟩ := circleCoord_tuple (hrot t)
    rw [hval t y hy, Complex.ofReal_re]
  have hmax : IsLocalMax (fun t : ℝ ↦ (g t).re) 0 := by
    apply Filter.Eventually.of_forall
    intro t
    obtain ⟨y,hy⟩ := circleCoord_tuple (hrot t)
    have h0 : z = rotate z i 0 := by simp [rotate]
    change (g t).re ≤ (g 0).re
    rw [hval t y hy, hval 0 x h0]
    exact hM y
  change deriv g 0 = 0
  by_cases h : DifferentiableAt ℝ g 0
  · have hr := (Complex.reCLM.differentiableAt.comp 0 h).hasDerivAt
    change HasDerivAt (fun t ↦ (g t).re) (deriv (fun t ↦ (g t).re) 0) 0 at hr
    rw [hmax.deriv_eq_zero] at hr
    simpa only [hreal, Complex.ofReal_zero] using hr.ofReal_comp.deriv
  · exact deriv_zero_of_not_differentiableAt h

/-- The maximum of the nonnegative real torus symbol occurs at the first
listed nonzero critical value. -/
theorem alternating_symbol_maximum [Nonempty ι] :
    let ν := alternatingValue (Fintype.card ι+1) 0
    (∀ x : ι → UnitAddCircle, (2*(torusProduct x).im)^2 ≤ ν) ∧
      ∃ x : ι → UnitAddCircle, (2*(torusProduct x).im)^2 = ν := by
  let f := fun y : ι → UnitAddCircle ↦ (2*(torusProduct y).im)^2
  let ν := alternatingValue (Fintype.card ι+1) 0
  have hd := Fintype.card_pos (α := ι)
  let k₀ : Fin ((Fintype.card ι+1)/2) := ⟨0,by omega⟩
  have hp : 0 < ν := alternatingValue_pos _ k₀
  have hcrit := (alternating_critical_values ι (ν:ℂ)).mpr ⟨k₀,rfl⟩
  obtain ⟨_,w,hw,_,hv⟩ := hcrit
  obtain ⟨v, hvc⟩ := circleCoord_tuple hw
  have hv' : f v = ν := by
    apply Complex.ofReal_injective
    rw [← alternating_symbol_real, hvc, hv]
  have hcont : Continuous f := by dsimp [f]; fun_prop
  obtain ⟨x,_,hmax⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hcont.continuousOn
  have hg (y) : f y ≤ f x := hmax (mem_univ y)
  have hx : (f x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hp.trans_le (hv' ▸ hg v)).ne'
  have hc := (alternating_critical_values ι (f x : ℂ)).mp ⟨hx, circleCoord ∘ x, fun _ ↦ Circle.norm_coe _,
    stationary_max x hg, alternating_symbol_real x⟩
  obtain ⟨k,hk⟩ := hc
  have hk' := Complex.ofReal_injective hk
  have hle := (alternating_strictAnti (Fintype.card ι+1)).antitone (show k₀ ≤ k from Nat.zero_le _)
  exact ⟨fun y ↦ (hg y).trans (hk' ▸ hle), v,hv'⟩

end BinomialPowerSums.TorusSymbol
