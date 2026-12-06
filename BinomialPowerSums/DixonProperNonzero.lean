import BinomialPowerSums.DixonChartDetection
import BinomialPowerSums.DixonProperOneForm
import BinomialPowerSums.CurveClassBoundaries

/-! # The projective Dixon differential gives a nonzero proper class

A putative primitive of the global form restricts on the principal étale
chart to an affine primitive of Dixon's invariant differential. The
residue calculation excludes this by its nonzero constant coefficient.
-/
namespace BinomialPowerSums.SchemeForms
open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace KaehlerDifferential
open scoped KaehlerDifferential
noncomputable section
universe u
variable {K A : Type u} [Field K] [CommRing A] [Algebra K A] [IsDomain A]

theorem chartClass_ne_zero {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of K))
    (e : Ω[A⁄K] ≃ₗ[A] A) (j : Spec (.of A) ⟶ X) [IsOpenImmersion j]
    (hj : j ≫ p = Spec.map (CommRingCat.ofHom (algebraMap K A)))
    (v : Ω[A⁄K]) (hv : (D K A).toLinearMap.range.mkQ v ≠ 0) :
    regularFormClass p (j ''ᵁ ⊤) (regularize p _ (pullOne (chartCoordinates p j hj) v)) ≠ 0 := by
  intro h
  obtain ⟨a,ha⟩ := (regularFormClass_eq_zero_iff p _ _).mp h
  let α := chartCoordinates p j hj
  have hs : Function.Surjective α :=
    ((Scheme.ΓSpecIso (CommRingCat.of A)).symm ≪≫ (j.appIso ⊤).symm).commRingCatIsoToRingEquiv.surjective
  obtain ⟨b,rfl⟩ := hs a
  have hD := pullOne_D α b
  rw [← hD] at ha
  have he := regularized_chart_injective p e j hj ha
  exact hv ((Submodule.Quotient.mk_eq_zero _).mpr ⟨b,he⟩)

end
end BinomialPowerSums.SchemeForms

namespace BinomialPowerSums.DixonElliptic.Affine
open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace KaehlerDifferential
open SchemeForms FullAffine ProjectiveModel OpenHypercohomology
open scoped KaehlerDifferential
noncomputable section
attribute [local instance] chart_open RelativePeriodAlgebra.rationalParameter
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The class of the actual global regular invariant one-form of the
smooth proper Dixon model is nonzero in its derived two-term de Rham group. -/
theorem properInvariantClass_ne_zero :
    properInvariantClass (RatFunc.X : K) RatFunc.X_ne_zero generic_discriminant ≠ 0 := by
  let T := (RatFunc.X : K)
  let f := chartMap T true RatFunc.X_ne_zero
  let d := chartInSmoothProper
  let p := toBase T
  let α := pointMap T Affine.x Affine.y coordinates_satisfy
  let a := Spec.map (CommRingCat.ofHom α.toRingHom)
  have hdf : a ≫ f = d := rfl
  have hdp : d ≫ p = Spec.map (CommRingCat.ofHom (algebraMap K A)) := by
    change (a ≫ f) ≫ p = _
    rw [Category.assoc,chart_over,← Spec.map_comp]
    congr 1
    exact CommRingCat.hom_ext (RingHom.ext α.commutes)
  let V := d ''ᵁ ⊤
  let U := chartOpen T RatFunc.X_ne_zero true
  have hVU : V ≤ U := by
    intro z hz
    obtain ⟨x,_,rfl⟩ := hz
    exact ⟨a x,trivial,rfl⟩
  let i : V ⟶ U := homOfLE hVU
  let φ := chartCoordinates p d hdp
  have hform : (omegaPresheaf p).map i.op (chartForm T RatFunc.X_ne_zero generic_discriminant true) =
      pullOne φ restrictedForm := by
    change pullOne _ (pullOne (chartCoordinateMap T RatFunc.X_ne_zero true) _) = _
    rw [← pullOne_comp,chartCoordinates_restrict p α f d _ hdp hdf i,pullOne_comp]
    rfl
  let g := chartForm T RatFunc.X_ne_zero generic_discriminant true
  have hres : (omegaSheaf p).obj.map i.op (regularize p U g) = regularize p V (pullOne φ restrictedForm) :=
    (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (regularize_restrict p i)) g).symm.trans
      (congrArg (fun w => regularize p V w) hform)
  have hne := chartClass_ne_zero p (EtaleCurveDeRham.formEquiv K A) d hdp restrictedForm restricted_class_ne_zero
  intro hz
  have hz' := properInvariantClass_restrict T RatFunc.X_ne_zero generic_discriminant true
  rw [hz,map_zero] at hz'
  have hV := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (regularFormClass_restrict p i)) (regularize p U g)
  apply hne
  rw [← hres]
  change _ = 0
  apply hV.symm.trans
  change restrict (boundedCurve p) i 1 (regularFormClass p U (regularize p U g)) = 0
  have h0 : regularFormClass p U (regularize p U g) = 0 := hz'.symm
  rw [h0,map_zero]

end
end BinomialPowerSums.DixonElliptic.Affine
