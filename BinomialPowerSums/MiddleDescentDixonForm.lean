import BinomialPowerSums.DixonUniversalProperClass
import BinomialPowerSums.MiddleDescentPeriod
import BinomialPowerSums.MiddleDescentAffineClass

/-! # The invariant differential and residue functional on Dixon's curve

The global invariant differential restricts to dx/(2y+x+z) on the
principal étale open. The residue period of a dx kills the kernel of
the map to degree-one hypercohomology on that open.
-/
namespace BinomialPowerSums.DixonElliptic.Affine
open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace KaehlerDifferential
open SchemeForms FullAffine ProjectiveModel UniversalExterior
open RelativePeriodAlgebra PeriodSubquotient DifferentialBound EtaleCurveDeRham
open scoped KaehlerDifferential
noncomputable section
attribute [local instance] chart_open rationalParameter HasDerivedCategory.standard
attribute [local instance 2500] CentralBinomialGeometry.algBaseExpansion
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000
set_option maxRecDepth 5000
local notation "T" => (RatFunc.X : K)
local notation "d" => chartInSmoothProper
local notation "p" => (toBase T)

theorem etaleChart_over : d ≫ p = Spec.map (CommRingCat.ofHom (algebraMap K A)) := by
  let f := chartMap T true RatFunc.X_ne_zero
  let α := pointMap T Affine.x Affine.y coordinates_satisfy
  let a := Spec.map (CommRingCat.ofHom α.toRingHom)
  change (a ≫ f) ≫ p = _
  rw [Category.assoc,chart_over,← Spec.map_comp]
  congr 1
  exact CommRingCat.hom_ext (RingHom.ext α.commutes)

/-- Agreement before passing to hypercohomology. -/
theorem properInvariantForm_etale :
    (omegaSheaf p).obj.map (homOfLE (show d ''ᵁ ⊤ ≤ ⊤ from le_top)).op
      (properInvariantForm T RatFunc.X_ne_zero generic_discriminant) =
      regularize p (d ''ᵁ ⊤) (pullOne (chartCoordinates p d etaleChart_over)
        (inverseY • D K A Affine.x)) := by
  let f := chartMap T true RatFunc.X_ne_zero
  let α := pointMap T Affine.x Affine.y coordinates_satisfy
  let a := Spec.map (CommRingCat.ofHom α.toRingHom)
  have hdf : a ≫ f = d := rfl
  let V := d ''ᵁ ⊤
  let U := chartOpen T RatFunc.X_ne_zero true
  have hVU : V ≤ U := by
    intro z hz
    obtain ⟨x,_,rfl⟩ := hz
    exact ⟨a x,trivial,rfl⟩
  let i : V ⟶ U := homOfLE hVU
  let φ := chartCoordinates p d etaleChart_over
  have hform : (omegaPresheaf p).map i.op (chartForm T RatFunc.X_ne_zero generic_discriminant true) =
      pullOne φ restrictedForm := by
    change pullOne _ (pullOne (chartCoordinateMap T RatFunc.X_ne_zero true) _) = _
    rw [← pullOne_comp,chartCoordinates_restrict p α f d _ etaleChart_over hdf i,pullOne_comp]
    rfl
  let g := chartForm T RatFunc.X_ne_zero generic_discriminant true
  have hres : (omegaSheaf p).obj.map i.op (regularize p U g) = regularize p V (pullOne φ restrictedForm) :=
    (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (regularize_restrict p i)) g).symm.trans
      (congrArg (fun w => regularize p V w) hform)
  rw [← restrictedForm_eq,← hres]
  have h := congrArg ((omegaSheaf p).obj.map i.op)
    (properInvariantForm_restrict T RatFunc.X_ne_zero generic_discriminant true)
  erw [← ModuleCat.comp_apply,← Functor.map_comp] at h
  exact h

/-- The residue period on coefficients of a dx. -/
def coefficientPeriod : A →ₗ[K] CentralBinomialGeometry.Expansion :=
  FormalResidue.pairing.comp ((D K A).toLinearMap.range.mkQ.comp
    ((formEquiv K A).symm.restrictScalars K).toLinearMap)

theorem coefficientPeriod_horizontal :
    (functionConnection K A).Horizontal CentralBinomialGeometry.expansionConnection coefficientPeriod := by
  intro a
  change FormalResidue.pairing (classOf K A (param K A a)) = _
  rw [← connection_classOf]
  exact FormalResidue.pairing_horizontal _

theorem coefficientPeriod_factors :
    LinearMap.ker (MiddleDescent.Etale.affineClass A) ≤ LinearMap.ker coefficientPeriod := by
  intro a h
  obtain ⟨b,rfl⟩ := MiddleDescent.Etale.exact_of_zero A a h
  change FormalResidue.pairing (classOf K A (fiber K A b)) = 0
  rw [classOf_fiber,map_zero]

theorem coefficientPeriod_inverseY :
    coefficientPeriod inverseY =
      HahnSeries.ofPowerSeries ℤ ℚ (PowerSeries.mk fun n => (alternating 3 n : ℚ)) :=
  FormalResidue.pairing_invariantClass

end
end BinomialPowerSums.DixonElliptic.Affine
