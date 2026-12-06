import BinomialPowerSums.UniversalDeRhamSheaf
import Mathlib.AlgebraicGeometry.OpenImmersion
import Mathlib.Algebra.Homology.Additive

/-! # Relative Kähler forms under restriction to an open subscheme

An open immersion identifies the section rings, including their base
algebra structures. Since the open-image functor is both continuous and
cocontinuous, sheafification commutes with restriction. These two natural
isomorphisms identify the restricted exterior de Rham complex of the
ambient scheme with that of the open subscheme.
-/

namespace BinomialPowerSums.UniversalExterior
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
universe u
variable {K : Type u} [Field K] {X Y : Scheme.{u}} (i : X ⟶ Y) [IsOpenImmersion i]
  (p : Y ⟶ Spec (.of K))
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

private abbrev V := SchemeForms.regularAlgebras p
private abbrev W := SchemeForms.regularAlgebras (i ≫ p)
private def openAlgIso (U : X.Opens) :
    (V p).obj (op (i ''ᵁ U)) ≃ₐ[K] (W i p).obj (op U) := by
  let e := i.appIso U
  refine { e.commRingCatIsoToRingEquiv with commutes' := fun r ↦ ?_ }
  let v := ((i ''ᵁ U).leTop).op
  let u := U.leTop.op
  have h : Y.presheaf.map v ≫ e.hom = i.appTop ≫ X.presheaf.map u := by
    change _ ≫ (i.appIso U).hom = i.app ⊤ ≫ _
    rw [i.appIso_hom', Scheme.Hom.map_appLE, i.app_eq_appLE, Scheme.Hom.appLE_map]
  have hc : (((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ p.appTop) ≫ Y.presheaf.map v) ≫ e.hom =
      ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ (i ≫ p).appTop) ≫ X.presheaf.map u := by
    rw [Category.assoc, h, Scheme.Hom.comp_appTop]
    simp only [Category.assoc]
  exact congrArg (fun m : CommRingCat.of K ⟶ _ ↦ m.hom r) hc

/-- Restriction to an open subscheme identifies the presheaves of regular
K-algebras. -/
def openAlgebrasIso : i.opensFunctor.op ⋙ V p ≅ W i p :=
  NatIso.ofComponents (fun U ↦ CommAlgCat.isoMk (openAlgIso i p U.unop)) (by
    intro U T h
    ext a
    exact congrArg (fun m : Γ(Y, i ''ᵁ U.unop) ⟶ Γ(X, T.unop) ↦ m.hom a) (i.appIso_hom_naturality h))

private abbrev restrictS := i.opensFunctor.sheafPushforwardContinuous (ModuleCat.{u} K)
  (Opens.grothendieckTopology (TopCat.of X)) (Opens.grothendieckTopology (TopCat.of Y))

/-- Every functor of section algebras commutes with open restriction after
sheafification. The comparison uses the adjunction for the open-image functor. -/
def openAlgebraFunctorIso (F : CommAlgCat.{u} K ⥤ ModuleCat.{u} K) :
    (restrictS (K := K) i).obj ((presheafToSheaf (Opens.grothendieckTopology (TopCat.of Y)) _).obj (V p ⋙ F)) ≅
      (presheafToSheaf (Opens.grothendieckTopology (TopCat.of X)) _).obj (W i p ⋙ F) :=
  ((i.opensFunctor.pushforwardContinuousSheafificationCompatibility (ModuleCat.{u} K)
    (Opens.grothendieckTopology (TopCat.of X)) (Opens.grothendieckTopology (TopCat.of Y))).app
      (V p ⋙ F)).symm ≪≫
    (presheafToSheaf (Opens.grothendieckTopology (TopCat.of X)) _).mapIso
      ((Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight (openAlgebrasIso i p) F)

/-- The sheafified relative cotangent module on an open subscheme. -/
def openOmegaSheafIso :
    (restrictS (K := K) i).obj (SchemeForms.omegaSheaf p) ≅ SchemeForms.omegaSheaf (i ≫ p) :=
  openAlgebraFunctorIso i p (SchemeForms.omegaFunctor K)

/-- Restriction of the sheaf of regular functions as a sheaf of K-vector spaces. -/
def openFunctionsSheafIso :
    (restrictS (K := K) i).obj (SchemeForms.functionsSheaf p) ≅ SchemeForms.functionsSheaf (i ≫ p) :=
  openAlgebraFunctorIso i p (forget₂ (CommAlgCat.{u} K) (AlgCat.{u} K) ⋙ forget₂ (AlgCat.{u} K) (ModuleCat.{u} K))

/-- The canonical sheaf of exterior Kähler forms pulls back to that of the
open subscheme. -/
def openFormSheafIso (n : ℕ) :
    (restrictS (K := K) i).obj (formSheaf (V p) n) ≅ formSheaf (W i p) n :=
  openAlgebraFunctorIso i p (formFunctor K n)

/-- Compatibility of the sheaf comparison with the exterior differential. -/
theorem openFormSheafIso_d (n : ℕ) :
    (restrictS (K := K) i).map (sheafDifferential (V p) n) ≫ (openFormSheafIso i p (n+1)).hom =
      (openFormSheafIso i p n).hom ≫ sheafDifferential (W i p) n := by
  let G := i.opensFunctor
  let S := presheafToSheaf (Opens.grothendieckTopology (TopCat.of X)) (ModuleCat.{u} K)
  let J := i.opensFunctor.pushforwardContinuousSheafificationCompatibility (ModuleCat.{u} K)
    (Opens.grothendieckTopology (TopCat.of X)) (Opens.grothendieckTopology (TopCat.of Y))
  let e (j : ℕ) := (Functor.associator G.op (V p) (formFunctor K j)).symm ≪≫
    Functor.isoWhiskerRight (openAlgebrasIso i p) (formFunctor K j)
  have h : Functor.whiskerLeft G.op (presheafDifferential (V p) n) ≫ (e (n+1)).hom =
      (e n).hom ≫ presheafDifferential (W i p) n := by
    apply NatTrans.ext
    funext U
    apply ModuleCat.hom_ext
    exact pullForm_d ((openAlgebrasIso i p).hom.app U).hom n
  change _ ≫ (J.inv.app _ ≫ S.map (e (n+1)).hom) = (J.inv.app _ ≫ S.map (e n).hom) ≫ _
  have hJ : (restrictS (K := K) i).map (sheafDifferential (V p) n) ≫ J.inv.app _ =
      J.inv.app _ ≫ S.map (Functor.whiskerLeft G.op (presheafDifferential (V p) n)) :=
    J.inv.naturality (presheafDifferential (V p) n)
  rw [← Category.assoc, hJ, Category.assoc, Category.assoc]
  change J.inv.app _ ≫ S.map _ ≫ S.map _ = J.inv.app _ ≫ S.map _ ≫ S.map _
  rw [← S.map_comp, ← S.map_comp, h]

private instance : (restrictS (K := K) i).PreservesZeroMorphisms where
  map_zero _ _ := rfl

/-- The whole relative de Rham complex restricts canonically along an open immersion. -/
def openDeRhamComplexIso :
    ((restrictS (K := K) i).mapHomologicalComplex (ComplexShape.up ℕ)).obj (sheafDeRhamComplex p) ≅
      sheafDeRhamComplex (i ≫ p) := by
  refine HomologicalComplex.Hom.isoOfComponents (openFormSheafIso i p) ?_
  rintro n m rfl
  simpa only [Functor.mapHomologicalComplex_obj_d, sheafDeRhamComplex, fromAlgebraPresheaf_d]
    using (openFormSheafIso_d i p n).symm

end
end BinomialPowerSums.UniversalExterior
