import BinomialPowerSums.UniversalDeRhamSheaf
import Mathlib.AlgebraicGeometry.OpenImmersion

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
    rfl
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

/-- The canonical sheaf of exterior Kähler forms pulls back to that of the
open subscheme. -/
def openFormSheafIso (n : ℕ) :
    (restrictS (K := K) i).obj (formSheaf (V p) n) ≅ formSheaf (W i p) n :=
  ((i.opensFunctor.pushforwardContinuousSheafificationCompatibility (ModuleCat.{u} K)
    (Opens.grothendieckTopology (TopCat.of X)) (Opens.grothendieckTopology (TopCat.of Y))).app
      (formPresheaf (V p) n)).symm ≪≫
    (presheafToSheaf (Opens.grothendieckTopology (TopCat.of X)) _).mapIso
      ((Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight (openAlgebrasIso i p) (formFunctor K n))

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
    exact (pullForm_d ((openAlgebrasIso i p).hom.app U).hom n).symm
  change _ ≫ (J.inv.app _ ≫ S.map (e (n+1)).hom) = (J.inv.app _ ≫ S.map (e n).hom) ≫ _
  rw [← Category.assoc, J.inv.naturality, Category.assoc, Category.assoc, ← S.map_comp, ← S.map_comp]
  exact congrArg (fun m ↦ J.inv.app _ ≫ S.map m) h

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
