import BinomialPowerSums.DivisorialStrataParameter

/-! # The parameter morphisms on the product of direct-image sheaves

The maps on closed strata assemble on every open, before choosing charts
or taking hypercohomology. -/

namespace BinomialPowerSums.DivisorialLog
noncomputable section
open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace UniversalExterior ClosedForms
open ParameterCotangent
local notation "K" => RatFunc ℚ
variable {X : Scheme.{0}} {ι : Type} (p : X ⟶ Spec (.of K)) (D : ι → X.IdealSheafData)
    (w q : ℕ)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 5000
set_option maxHeartbeats 500000

/-- The projection of absolute to relative forms on all strata of depth w. -/
def strataProjectHom :
    (strataComplex (absoluteStructure p ℚ) D w).X q ⟶
      (restrictVectorSheaves ℚ K (TopCat.of X)).obj ((strataComplex p D w).X q) where
  hom :=
    { app := fun V => strataProject p D w V.unop q
      naturality := by
        intro V W a
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        funext T
        let I := stratumIdeal D T.1
        exact ConcreteCategory.congr_hom ((modelProject (stratumBaseIso p I) q).hom.naturality
          ((Opens.map I.subschemeι.base).map a.unop).op) (x T) }

/-- The kernel inclusion on all strata of depth w. -/
def strataInsertHom :
    (restrictVectorSheaves ℚ K (TopCat.of X)).obj ((strataComplex p D w).X q) ⟶
      (strataComplex (absoluteStructure p ℚ) D w).X (q+1) where
  hom :=
    { app := fun V => strataInsert p D w V.unop q
      naturality := by
        intro V W a
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        funext T
        let I := stratumIdeal D T.1
        exact ConcreteCategory.congr_hom ((modelInsert (stratumBaseIso p I) q).hom.naturality
          ((Opens.map I.subschemeι.base).map a.unop).op) (x T) }

theorem strataProjectHom_app (V : X.Opens) :
    (strataProjectHom p D w q).hom.app (op V) = strataProject p D w V q := rfl

theorem strataInsertHom_app (V : X.Opens) :
    (strataInsertHom p D w q).hom.app (op V) = strataInsert p D w V q := rfl

end
end BinomialPowerSums.DivisorialLog
