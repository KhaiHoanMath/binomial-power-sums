import BinomialPowerSums.UniversalCurveDeRham
import BinomialPowerSums.DixonProperNonzero

/-! # The nonzero Dixon class in full algebraic de Rham hypercohomology -/
namespace BinomialPowerSums.DixonElliptic.ProjectiveModel
open CategoryTheory Limits AlgebraicGeometry Opposite TopologicalSpace
open UniversalExterior SchemeForms OpenHypercohomology
noncomputable section
attribute [local instance] HasDerivedCategory.standard
variable {k : Type} [Field k] (t : k)
set_option backward.isDefEq.respectTransparency false

/-- The full relative de Rham sheaf complex of the proper elliptic model,
extended by zero in negative degrees. -/
abbrev boundedDeRham : CochainComplex.Plus (Sheaves k (TopCat.of (model t))) :=
  ⟨(sheafDeRhamComplex (toBase t)).extend ComplexShape.embeddingUpNat, ⟨0,inferInstance⟩⟩

/-- Normalizing degrees zero and one induces the comparison between derived
sections of the complete algebraic de Rham complex and of its two-term model. -/
def canonicalHyperIso (hΔ : t^3*(1-27*t)≠0) (U : Opens (model t)) (q : ℤ) :
    group (boundedDeRham t) U q ≅ group (boundedCurve (toBase t)) U q := by
  let e : boundedDeRham t ≅ boundedCurve (toBase t) := ObjectProperty.isoMk _
    ((ComplexShape.embeddingUpNat.extendFunctor _).mapIso (canonicalCurveComplexIso t hΔ))
  exact (HomotopyCategory.Plus.quotient _ ⋙ DerivedCategory.Plus.Qh ⋙
    (sections k U).rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.ι ⋙
    DerivedCategory.homologyFunctor (ModuleCat k) q).mapIso e

/-- The invariant regular one-form regarded in the first hypercohomology of
the full structure-morphism de Rham complex. -/
def canonicalInvariantClass (ht : t ≠ 0) (hΔ : t^3*(1-27*t)≠0) :
    group (boundedDeRham t) ⊤ 1 :=
  (canonicalHyperIso t hΔ ⊤ 1).inv (properInvariantClass t ht hΔ)

end
end BinomialPowerSums.DixonElliptic.ProjectiveModel

namespace BinomialPowerSums.DixonElliptic.Affine
open CategoryTheory ProjectiveModel
local notation "T" => (RatFunc.X : K)
noncomputable section

/-- The canonical algebraic de Rham class on the smooth proper generic
Dixon cubic is nonzero. -/
theorem canonicalInvariantClass_ne_zero :
    canonicalInvariantClass T RatFunc.X_ne_zero generic_discriminant ≠ 0 := by
  intro hz
  apply properInvariantClass_ne_zero
  have h := congrArg ((canonicalHyperIso T generic_discriminant ⊤ 1).hom) hz
  change (canonicalHyperIso T generic_discriminant ⊤ 1).hom
    ((canonicalHyperIso T generic_discriminant ⊤ 1).inv
      (properInvariantClass T RatFunc.X_ne_zero generic_discriminant)) = _ at h
  simpa only [← ModuleCat.comp_apply,CategoryTheory.Iso.inv_hom_id,ModuleCat.id_apply,map_zero] using h
end
end BinomialPowerSums.DixonElliptic.Affine
