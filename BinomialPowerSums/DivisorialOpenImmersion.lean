import BinomialPowerSums.DivisorialAffineForms
import BinomialPowerSums.DerivedOpenDirectImage

/-! # Comparison with the given open immersion

Let j : Y → X be an open immersion over the ground field. The complex
defined by taking sections of the ambient sheaves on V ∩ j(Y) is the
ordinary direct image of the de Rham complex of Y. This identification
uses the restriction of regular algebras and commutes with exterior
differentiation in every degree.
-/

namespace BinomialPowerSums
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite UniversalExterior
noncomputable section
universe u
variable {K : Type u} [Field K] {X Y : Scheme.{u}}
variable (p : X ⟶ Spec (.of K)) (j : Y ⟶ X) [IsOpenImmersion j]
set_option backward.isDefEq.respectTransparency false

namespace UniversalExterior
private instance pullZero :
    (j.isOpenEmbedding.sheafPullback (ModuleCat.{u} K)).PreservesZeroMorphisms where
  map_zero _ _ := rfl

/-- Sheafification of exterior powers commutes with restriction to the
images of opens. The comparison is natural for the de Rham differential. -/
def openPullbackComplexIso :
    fromAlgebraPresheaf (j.opensFunctor.op ⋙ SchemeForms.regularAlgebras p) ≅
      ((j.isOpenEmbedding.sheafPullback (ModuleCat.{u} K)).mapHomologicalComplex (.up ℕ)).obj
        (sheafDeRhamComplex p) := by
  let J := Opens.grothendieckTopology (TopCat.of Y)
  let L := Opens.grothendieckTopology (TopCat.of X)
  let e := j.opensFunctor.pushforwardContinuousSheafificationCompatibility
    (ModuleCat.{u} K) J L
  refine HomologicalComplex.Hom.isoOfComponents
    (fun q => e.app (formPresheaf (SchemeForms.regularAlgebras p) q)) ?_
  rintro q i rfl
  rw [Functor.mapHomologicalComplex_obj_d]
  simp only [sheafDeRhamComplex, fromAlgebraPresheaf_d]
  exact (e.hom.naturality (presheafDifferential (SchemeForms.regularAlgebras p) q)).symm

/-- The full relative de Rham complex restricts to that of the open subscheme. -/
def deRhamOpenIso :
    ((j.isOpenEmbedding.sheafPullback (ModuleCat.{u} K)).mapHomologicalComplex (.up ℕ)).obj
      (sheafDeRhamComplex p) ≅ sheafDeRhamComplex (j ≫ p) :=
  (openPullbackComplexIso p j).symm ≪≫ algebraPresheafComplexIso (regularAlgebrasOpenIso p j)

end UniversalExterior

namespace DivisorialLog

private abbrev imageMeet := Opens.map j.base ⋙ j.opensFunctor
private abbrev rangeMeet :=
  Opens.map j.opensRange.inclusion' ⋙ j.opensRange.isOpenEmbedding.functor

private def meetIso : (rangeMeet j).op ≅ (imageMeet j).op :=
  NatIso.ofComponents (fun V => eqToIso (by
    apply congrArg op
    change j.opensRange.isOpenEmbedding.functor.obj ((Opens.map j.opensRange.inclusion').obj V.unop) =
      j ''ᵁ (j ⁻¹ᵁ V.unop)
    rw [Opens.functor_map_eq_inf, Scheme.Hom.image_preimage_eq_opensRange_inf, inf_comm]))
    (by intros; apply Subsingleton.elim)

private abbrev rangeFunctor (K : Type u) [Field K] :=
  j.opensRange.isOpenEmbedding.sheafPullback (ModuleCat.{u} K) ⋙
    TopCat.Sheaf.pushforward (ModuleCat.{u} K) j.opensRange.inclusion'
private abbrev imageFunctor (K : Type u) [Field K] :=
  j.isOpenEmbedding.sheafPullback (ModuleCat.{u} K) ⋙
    TopCat.Sheaf.pushforward (ModuleCat.{u} K) j.base

private def meetSheafIso : rangeFunctor j K ≅ imageFunctor j K := by
  refine NatIso.ofComponents
    (fun F => (fullyFaithfulSheafToPresheaf _ _).preimageIso
      (Functor.isoWhiskerRight (meetIso j) F.obj)) ?_
  intro F G f
  apply CategoryTheory.Sheaf.hom_ext
  apply NatTrans.ext
  funext V
  exact (f.hom.naturality ((meetIso j).hom.app V)).symm

private def puncturedPullbackIso :
    puncturedComplex p j.opensRange ≅
      ((DerivedOpenDirectImage.direct K j.base).mapHomologicalComplex (.up ℕ)).obj
        (((j.isOpenEmbedding.sheafPullback (ModuleCat.{u} K)).mapHomologicalComplex (.up ℕ)).obj
          (sheafDeRhamComplex p)) := by
  let E := meetSheafIso (K := K) j
  refine HomologicalComplex.Hom.isoOfComponents
    (fun q => E.app (formSheaf (SchemeForms.regularAlgebras p) q)) ?_
  rintro q i rfl
  simp only [Functor.mapHomologicalComplex_obj_d, sheafDeRhamComplex, fromAlgebraPresheaf_d,
    puncturedComplex, CochainComplex.of_d]
  exact (E.hom.naturality (sheafDifferential (SchemeForms.regularAlgebras p) q)).symm

/-- The target of the logarithmic inclusion computes the ordinary direct
image along the original immersion, with its actual structure morphism. -/
def puncturedComplexIso :
    puncturedComplex p j.opensRange ≅
      ((DerivedOpenDirectImage.direct K j.base).mapHomologicalComplex (.up ℕ)).obj
        (sheafDeRhamComplex (j ≫ p)) :=
  puncturedPullbackIso p j ≪≫
    ((DerivedOpenDirectImage.direct K j.base).mapHomologicalComplex (.up ℕ)).mapIso
      (deRhamOpenIso p j)

end DivisorialLog
end
end BinomialPowerSums
