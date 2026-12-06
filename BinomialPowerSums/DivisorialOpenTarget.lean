import BinomialPowerSums.DivisorialLogLocalTerms
import BinomialPowerSums.DeRhamOpenRestriction
import Mathlib.AlgebraicGeometry.Restrict

/-! # The target is the direct image of the open scheme's de Rham complex -/
namespace BinomialPowerSums.DivisorialLog
open CategoryTheory AlgebraicGeometry TopologicalSpace UniversalExterior
noncomputable section
universe u
variable {K : Type u} [Field K] {X : Scheme.{u}} (p : X ⟶ Spec (.of K)) (U : Opens X)
set_option backward.isDefEq.respectTransparency false

private abbrev image := TopCat.Sheaf.pushforward (ModuleCat.{u} K) U.inclusion'
private instance image_zero : (image (K := K) U).PreservesZeroMorphisms where map_zero _ _ := rfl
private abbrev res := U.isOpenEmbedding.sheafPullback (ModuleCat.{u} K)
private instance res_zero : (res (K := K) U).PreservesZeroMorphisms where map_zero _ _ := rfl

/-- Restricting the ambient forms to the puncture is canonically equivalent to
using the structure morphism of that open subscheme in every degree. -/
def puncturedOpenComplexIso :
    puncturedComplex p U ≅ ((image (K := K) U).mapHomologicalComplex (.up ℕ)).obj (sheafDeRhamComplex ((Scheme.Opens.ι (X := X) U) ≫ p)) := by
  let e := openDeRhamComplexIso (Scheme.Opens.ι (X := X) U) p
  refine Iso.trans ?_ (((image (K := K) U).mapHomologicalComplex (.up ℕ)).mapIso e)
  refine HomologicalComplex.Hom.isoOfComponents (fun _ => Iso.refl _) ?_
  rintro n j rfl
  simp only [Category.id_comp, Category.comp_id, Functor.mapHomologicalComplex_obj_d]
  rw [UniversalExterior.fromAlgebraPresheaf_d]
  symm
  apply CochainComplex.of_d

/-- The logarithmic inclusion, with target the actual ordinary direct image
of the intrinsic relative de Rham complex of the open subscheme. -/
def toOpenDeRham : logarithmicComplex p U ⟶
    ((image (K := K) U).mapHomologicalComplex (.up ℕ)).obj (sheafDeRhamComplex ((Scheme.Opens.ι (X := X) U) ≫ p)) :=
  fullToPunctured p U ≫ (puncturedOpenComplexIso p U).hom

theorem toOpenDeRham_quasiIso_iff : QuasiIso (toOpenDeRham p U) ↔ QuasiIso (fullToPunctured p U) :=
  quasiIso_iff_comp_right _ _

end
end BinomialPowerSums.DivisorialLog
