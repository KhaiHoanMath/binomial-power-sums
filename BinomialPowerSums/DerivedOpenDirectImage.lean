import BinomialPowerSums.AffineDerivedSections
import Mathlib.Topology.Sheaves.Functors
import Mathlib.CategoryTheory.Preadditive.Injective.Preserves

/-! # Derived sections of a direct image

Direct image along an open immersion sends injective vector sheaves to injectives. Applying
an injective resolution on the open therefore computes both derived global
sections there and derived global sections of its derived direct image.
-/
namespace BinomialPowerSums.DerivedOpenDirectImage
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
noncomputable section
universe u
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false

variable (K : Type u) [Field K] {X Y : TopCat.{u}} (j : X ⟶ Y)
abbrev Sh (X : TopCat.{u}) := TopCat.Sheaf (ModuleCat.{u} K) X
abbrev direct : Sh K X ⥤ Sh K Y := TopCat.Sheaf.pushforward (ModuleCat K) j
abbrev sections (X : TopCat.{u}) : Sh K X ⥤ ModuleCat.{u} K :=
  (sheafSections (Opens.grothendieckTopology X) (ModuleCat K)).obj (op ⊤)

instance : (sections K X).Additive where map_add := rfl
instance : (direct K j).Additive where map_add := rfl

/-- For an open immersion, inverse image acts on a sheaf by restriction
to image opens. It therefore preserves monomorphisms section by section. -/
theorem direct_preserves_injectives (hj : Topology.IsOpenEmbedding j) :
    (direct K j).PreservesInjectiveObjects := by
  have : (hj.sheafPullback (ModuleCat.{u} K)).PreservesMonomorphisms where
    preserves {M N} a ha := by
      apply (Sheaf.Hom.mono_iff_presheaf_mono _ _ _).mpr
      apply (NatTrans.mono_iff_mono_app _).mpr
      intro V
      exact (NatTrans.mono_iff_mono_app a.hom).mp
        ((Sheaf.Hom.mono_iff_presheaf_mono _ _ a).mp ha) (hj.functor.op.obj V)
  have : (TopCat.Sheaf.pullback (ModuleCat.{u} K) j).PreservesMonomorphisms :=
    Functor.PreservesMonomorphisms.of_iso (hj.sheafPullbackIso (ModuleCat.{u} K)).symm
  exact Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{u} K) j)

/-- Sections on the target of the direct image are sections on the source. -/
def directSections : direct K j ⋙ sections K Y ≅ sections K X :=
  NatIso.ofComponents (fun F ↦ F.obj.mapIso (eqToIso (by rfl))) (fun f ↦ by simp)

variable [(direct K j).PreservesInjectiveObjects]

private abbrev onInjectives : InjectiveObject (Sh K X) ⥤ InjectiveObject (Sh K Y) :=
  (isInjective (Sh K Y)).lift (InjectiveObject.ι _ ⋙ direct K j)
    fun F ↦ (direct K j).injective_obj_of_injective F.property

private instance : (onInjectives K j).Additive where map_add := rfl

variable (I : HomotopyCategory.Plus (InjectiveObject (Sh K X)))
private abbrev forgetI := (InjectiveObject.ι (Sh K X)).mapHomotopyCategoryPlus.obj I
private abbrev imageI := (direct K j).mapHomotopyCategoryPlus.obj (forgetI K I)

private def imageIso : imageI K j I ≅ (InjectiveObject.ι (Sh K Y)).mapHomotopyCategoryPlus.obj
    ((onInjectives K j).mapHomotopyCategoryPlus.obj I) :=
  (Functor.mapHomotopyCategoryPlusCompIso
    (show InjectiveObject.ι (Sh K X) ⋙ direct K j ≅ InjectiveObject.ι _ ⋙ direct K j from Iso.refl _)).app I ≪≫
  ((Functor.mapHomotopyCategoryPlusCompIso
    (show onInjectives K j ⋙ InjectiveObject.ι _ ≅ InjectiveObject.ι _ ⋙ direct K j from Iso.refl _)).app I).symm

private theorem unit_image : IsIso ((sections K Y).rightDerivedFunctorPlusUnit.app (imageI K j I)) := by
  let e := imageIso K j I
  have hi : IsIso ((sections K Y).rightDerivedFunctorPlusUnit.app
    ((InjectiveObject.ι (Sh K Y)).mapHomotopyCategoryPlus.obj
      ((onInjectives K j).mapHomotopyCategoryPlus.obj I))) := inferInstance
  exact (NatTrans.isIso_app_iff_of_iso (sections K Y).rightDerivedFunctorPlusUnit e).mpr hi

/-- The composition formula for any bounded-below complex presented by a
bounded-below complex of injective sheaves. -/
def comparisonOnInjectives :
    (sections K Y).rightDerivedFunctorPlus.obj ((direct K j).rightDerivedFunctorPlus.obj
      (DerivedCategory.Plus.Qh.obj (forgetI K I))) ≅
    (sections K X).rightDerivedFunctorPlus.obj (DerivedCategory.Plus.Qh.obj (forgetI K I)) := by
  have := unit_image K j I
  exact (sections K Y).rightDerivedFunctorPlus.mapIso
      (asIso ((direct K j).rightDerivedFunctorPlusUnit.app (forgetI K I))).symm ≪≫
    (asIso ((sections K Y).rightDerivedFunctorPlusUnit.app (imageI K j I))).symm ≪≫
    DerivedCategory.Plus.Qh.mapIso ((Functor.mapHomotopyCategoryPlusCompIso
      (directSections K j)).app (forgetI K I)) ≪≫
    asIso ((sections K X).rightDerivedFunctorPlusUnit.app (forgetI K I))

/-- Derived sections on the target of the derived direct image agree with
derived sections on the source, in every degree. The construction uses an
injective resolution of the given complex. -/
def comparison (F : CochainComplex.Plus (Sh K X)) :
    let A := DerivedCategory.Plus.Qh.obj ((HomotopyCategory.Plus.quotient _).obj F)
    (sections K Y).rightDerivedFunctorPlus.obj ((direct K j).rightDerivedFunctorPlus.obj A) ≅
      (sections K X).rightDerivedFunctorPlus.obj A := by
  classical
  let n := Classical.choose F.property
  have : F.obj.IsStrictlyGE n := Classical.choose_spec F.property
  let H := CochainComplex.Plus.exists_quasiIso_injective F n
  let I := Classical.choose H
  have hI := Classical.choose_spec H
  let hE := Classical.choose_spec hI
  let i := Classical.choose hE
  have hi := Classical.choose_spec hE
  let q := DerivedCategory.Plus.Qh.map ((HomotopyCategory.Plus.quotient _).map i)
  have : IsIso q := by
    apply Localization.inverts DerivedCategory.Plus.Qh (HomotopyCategory.Plus.quasiIso _) _
    exact (HomotopyCategory.quotient_map_mem_quasiIso_iff i.hom).mpr hi
  exact ((direct K j).rightDerivedFunctorPlus ⋙ (sections K Y).rightDerivedFunctorPlus).mapIso (asIso q) ≪≫
    comparisonOnInjectives K j ((HomotopyCategory.Plus.quotient _).obj I) ≪≫
    ((sections K X).rightDerivedFunctorPlus.mapIso (asIso q)).symm

end
end BinomialPowerSums.DerivedOpenDirectImage
