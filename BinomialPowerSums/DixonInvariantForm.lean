import BinomialPowerSums.DixonAffineSmooth
import Mathlib.Tactic.Module
/-! # The invariant one-form on the entire affine Weierstrass curve

The partial derivatives generate the unit ideal. A Bézout identity therefore
glues dx/F_y and −dy/F_x to a single regular differential at every affine
point, including the ramification locus of projection to the x-line.
-/
namespace BinomialPowerSums.DixonElliptic.FullAffine
open scoped KaehlerDifferential
open KaehlerDifferential
noncomputable section
variable {k : Type} [Field k] (t : k)
variable (hΔ : t^3*(1-27*t)≠0)

def invariantForm : Ω[Ring t⁄k] :=
  let h := partials t hΔ
  h.choose_spec.choose • D k (Ring t) (x t) - h.choose • D k (Ring t) (y t)

private theorem relation {R : Type*} [CommRing R] [Algebra k R] (a b : R)
    (h : equation (algebraMap k R t) a b=0) :
    dx a b • D k R a + dy (algebraMap k R t) a b • D k R b=0 := by
  have hr := congrArg (D k R) h
  simp only [equation,map_sub,map_add,Derivation.leibniz,Derivation.leibniz_pow,
    Derivation.map_algebraMap,map_zero,add_zero] at hr
  dsimp [dx,dy]
  linear_combination (norm := module) hr

theorem invariantForm_coordinates :
    dy (algebraMap k (Ring t) t) (x t) (y t) • invariantForm t hΔ = D k _ (x t) ∧
    dx (x t) (y t) • invariantForm t hΔ = -(D k _ (y t)) := by
  let a := (partials t hΔ).choose
  let b := (partials t hΔ).choose_spec.choose
  let f := dx (x t) (y t)
  let g := dy (algebraMap k (Ring t) t) (x t) (y t)
  have hb : a*f+b*g=1 := (partials t hΔ).choose_spec.choose_spec
  have hr : f • D k _ (x t) + g • D k _ (y t)=0 := relation t _ _ (satisfies t)
  change g • (b • D k _ (x t) - a • D k _ (y t)) = _ ∧ f • (b • D k _ (x t)-a • D k _ (y t))=_
  constructor
  · have he : (a*f+b*g) • D k _ (x t)=D k _ (x t) := by rw [hb,one_smul]
    linear_combination (norm := module) he - a • hr
  · have he : (a*f+b*g) • D k _ (y t)=D k _ (y t) := by rw [hb,one_smul]
    linear_combination (norm := module) b • hr - he

/-- The two local expressions determine the global differential uniquely. -/
theorem invariantForm_unique (w : Ω[Ring t⁄k])
    (hx : dy (algebraMap k (Ring t) t) (x t) (y t) • w = D k _ (x t))
    (hy : dx (x t) (y t) • w = -(D k _ (y t))) : w = invariantForm t hΔ := by
  obtain ⟨u,v,h⟩ := partials t hΔ
  calc
    w = (u*dx (x t) (y t) + v*dy (algebraMap k (Ring t) t) (x t) (y t)) • w := by rw [h,one_smul]
    _ = u • (-(D k _ (y t))) + v • D k _ (x t) := by rw [add_smul,mul_smul,mul_smul,hx,hy]
    _ = _ := by
      rw [← (invariantForm_coordinates t hΔ).1, ← (invariantForm_coordinates t hΔ).2,
        ← mul_smul,← mul_smul,← add_smul,h,one_smul]

end
end BinomialPowerSums.DixonElliptic.FullAffine
