import BinomialPowerSums.TwoOpenCechModel
import Mathlib.AlgebraicTopology.ModelCategory.FibrantObjectHomotopy

/-! # Naturality of the two-open Čech comparison

One choice of injective replacement for each bounded-below complex supplies
the comparison on all complexes that are acyclic on the three members of the
Čech diagram. Lifting a sheaf-complex morphism to these replacements proves
that the comparison commutes with that morphism in the derived category.
-/

namespace BinomialPowerSums.OpenHypercohomology
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite TopologicalSpace CochainComplex
open HomotopicalAlgebra
open scoped CochainComplex.Plus.modelCategoryQuillen
noncomputable section
universe u
variable {K : Type u} [Field K] {X : TopCat.{u}}
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
variable {F G H : CochainComplex.Plus (Sheaves K X)}

private theorem sectionMap_comp (a : F ⟶ G) (b : G ⟶ H) (U : Opens X) :
    sectionMap (a ≫ b) U = sectionMap a U ≫ sectionMap b U :=
  ((sections K U).mapHomologicalComplex (.up ℤ)).map_comp a.hom b.hom

/-- Composition of morphisms induces composition of the actual maps on
two-open Čech cochain complexes. -/
theorem twoOpenCechMap_comp (a : F ⟶ G) (b : G ⟶ H) (U V : Opens X) :
    twoOpenCechMap (a ≫ b) U V = twoOpenCechMap a U V ≫ twoOpenCechMap b U V := by
  unfold twoOpenCechMap
  rw [← Functor.map_comp]
  apply congrArg
  rw [← mappingCone.map_comp]
  congr 1
  · change biprod.map (sectionMap (a ≫ b) U) (sectionMap (a ≫ b) V) =
      biprod.map (sectionMap a U) (sectionMap a V) ≫ biprod.map (sectionMap b U) (sectionMap b V)
    apply biprod.hom_ext <;>
      simp only [sectionMap_comp, Category.assoc, biprod.map_fst, biprod.map_snd,
        biprod.map_fst_assoc, biprod.map_snd_assoc]

/-- The comparison for injective complexes is natural under an
arbitrary map of those complexes. -/
theorem injectiveCechIso_naturality (a : F ⟶ G) (U V : Opens X)
    (hF : ∀ n, Injective (F.obj.X n)) (hG : ∀ n, Injective (G.obj.X n)) :
    DerivedCategory.Q.map (twoOpenCechMap a U V) ≫ (injectiveCechIso G U V hG).hom =
      (injectiveCechIso F U V hF).hom ≫ DerivedCategory.Q.map (sectionMap a (U ⊔ V)) := by
  let S := unionSectionSequence F U V
  let T := unionSectionSequence G U V
  let k : S ⟶ T := unionSectionSequenceMap a U V
  let L := CategoryTheory.shiftFunctor (CochainComplex (ModuleCat.{u} K) ℤ) (-1 : ℤ) ⋙ DerivedCategory.Q
  let uS := L.map (CechConeComparison.toCone S)
  let uT := L.map (CechConeComparison.toCone T)
  let vS := L.map (CechConeComparison.toShift S)
  let vT := L.map (CechConeComparison.toShift T)
  have huS : IsIso uS := (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr
    ((CochainComplex.quasiIso_shift_iff _ _).mpr (CechConeComparison.quasiIso_toCone S (unionSectionSequence_shortExact F U V hF)))
  have huT : IsIso uT := (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr
    ((CochainComplex.quasiIso_shift_iff _ _).mpr (CechConeComparison.quasiIso_toCone T (unionSectionSequence_shortExact G U V hG)))
  let c := mappingCone.map _ _ k.τ₂ k.τ₃ k.comm₂₃.symm
  have su : CommSq (L.map (CechConeComparison.rotationMap k)) (asIso uS).hom (asIso uT).hom (L.map c) :=
    L.map_commSq ⟨CechConeComparison.toCone_naturality k⟩
  have sv : CommSq (L.map (CechConeComparison.rotationMap k)) vS vT (L.map (k.τ₁⟦(1 : ℤ)⟧')) :=
    L.map_commSq ⟨CechConeComparison.toShift_naturality k⟩
  let η := shiftFunctorCompIsoId (CochainComplex (ModuleCat.{u} K) ℤ) (1 : ℤ) (-1) (by decide)
  have sw : CommSq (L.map (k.τ₁⟦(1 : ℤ)⟧')) (DerivedCategory.Q.map (η.hom.app S.X₁))
      (DerivedCategory.Q.map (η.hom.app T.X₁)) (DerivedCategory.Q.map k.τ₁) :=
    DerivedCategory.Q.map_commSq ⟨η.hom.naturality k.τ₁⟩
  exact (su.vert_inv.vert_comp (sv.vert_comp sw)).w

section Resolutions
variable {D : Type*} [Category D] [Abelian D] [EnoughInjectives D]

/-- A bounded-below injective replacement embedded by a monomorphic
quasi-isomorphism. The monomorphism permits strict comparison squares. -/
private structure Resolution (P : CochainComplex.Plus D) where
  I : CochainComplex.Plus (InjectiveObject D)
  i : P ⟶ (InjectiveObject.ι D).mapCochainComplexPlus.obj I
  hi : CochainComplex.Plus.quasiIso D i
  mono : Mono i

private def resolve (P : CochainComplex.Plus D) : Resolution P := by
  let n := Classical.choose P.property
  have : P.obj.IsStrictlyGE n := Classical.choose_spec P.property
  let h := CochainComplex.modelCategoryQuillen.exists_mono_quasiIso_injective P.obj (n-1) n (by omega)
  let L := Classical.choose h
  have hL := Classical.choose_spec h
  let m := Classical.choose hL
  have hmono := Classical.choose_spec hL
  let : Mono m := hmono.choose
  have hqi := hmono.choose_spec
  have hinj := hqi.choose_spec.choose
  have hb := hqi.choose_spec.choose_spec
  let I := HomologicalComplex.liftObjectProperty _ L hinj
  have hI : I.IsStrictlyGE (n-1) := by
    rwa [← CochainComplex.isStrictlyGE_mapHomologicalComplex_obj_iff _ (InjectiveObject.ι _)]
  let J : CochainComplex.Plus (InjectiveObject D) := ⟨I,n-1,hI⟩
  let i : P ⟶ (InjectiveObject.ι D).mapCochainComplexPlus.obj J := ObjectProperty.homMk m
  exact ⟨J,i,hqi.choose,(CochainComplex.Plus.ι D).mono_of_mono_map (f := i) (inferInstanceAs (Mono m))⟩

private theorem lift_resolution {P P' : CochainComplex.Plus D} (a : P ⟶ P') (E : Resolution P) (E' : Resolution P') :
    ∃ r, a ≫ E'.i = E.i ≫ r := by
  let W := (InjectiveObject.ι D).mapCochainComplexPlus.obj E'.I
  have : Cofibration E.i := (CochainComplex.Plus.modelCategoryQuillen.cofibration_iff E.i).mpr E.mono
  have : WeakEquivalence E.i := (CochainComplex.Plus.modelCategoryQuillen.weakEquivalence_iff E.i).mpr E.hi
  have : IsFibrant W := (CochainComplex.Plus.modelCategoryQuillen.isFibrant_iff W).mpr (fun n ↦ (E'.I.obj.X n).2)
  let sq : CommSq (a ≫ E'.i) E.i (terminal.from W) (terminal.from _) := ⟨Subsingleton.elim _ _⟩
  exact ⟨sq.lift,sq.fac_left.symm⟩

end Resolutions

private abbrev repI (F : CochainComplex.Plus (Sheaves K X)) := (resolve F).I
private abbrev rep (F : CochainComplex.Plus (Sheaves K X)) := (InjectiveObject.ι _).mapCochainComplexPlus.obj (repI F)
private abbrev inclusion (F : CochainComplex.Plus (Sheaves K X)) := (resolve F).i
private theorem rep_inj (F : CochainComplex.Plus (Sheaves K X)) (n : ℤ) : Injective ((rep F).obj.X n) := ((repI F).obj.X n).2
private theorem inclusion_quasiIso (F : CochainComplex.Plus (Sheaves K X)) :
    CochainComplex.Plus.quasiIso _ (inclusion F) := (resolve F).hi

private theorem comparison_isIso (F : CochainComplex.Plus (Sheaves K X)) (U V : Opens X)
    (hU : IsIso (sectionLocalizationComparison F U)) (hV : IsIso (sectionLocalizationComparison F V))
    (hW : IsIso (sectionLocalizationComparison F (U ⊓ V))) :
    IsIso (DerivedCategory.Q.map (twoOpenCechMap (inclusion F) U V)) :=
  (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr (quasiIso_twoOpenCechMap _ _ _
    (quasiIso_sectionMap_of_isIso (I := repI F) (inclusion F) (inclusion_quasiIso F) _ hU)
    (quasiIso_sectionMap_of_isIso (I := repI F) (inclusion F) (inclusion_quasiIso F) _ hV)
    (quasiIso_sectionMap_of_isIso (I := repI F) (inclusion F) (inclusion_quasiIso F) _ hW))

private theorem repDerived_iso (F : CochainComplex.Plus (Sheaves K X)) (U : Opens X) :
    IsIso (derivedSectionMap (inclusion F) U) := by
  let m := DerivedCategory.Plus.Qh.map ((HomotopyCategory.Plus.quotient _).map (inclusion F))
  have : IsIso m := by
    apply Localization.inverts DerivedCategory.Plus.Qh (HomotopyCategory.Plus.quasiIso _)
    exact (HomotopyCategory.quotient_map_mem_quasiIso_iff (inclusion F).hom).mpr (inclusion_quasiIso F)
  exact (DerivedCategory.Plus.ι (C := ModuleCat K)).map_isIso ((sections K U).rightDerivedFunctorPlus.map m)

/-- The Čech-to-derived isomorphism for fixed open sets, using a single
choice of injective replacement for each sheaf complex. -/
def twoOpenCechDerivedIso (F : CochainComplex.Plus (Sheaves K X)) (U V : Opens X)
    (hU : IsIso (sectionLocalizationComparison F U)) (hV : IsIso (sectionLocalizationComparison F V))
    (hW : IsIso (sectionLocalizationComparison F (U ⊓ V))) :
    DerivedCategory.Q.obj (twoOpenCechComplex F U V) ≅ derivedSections F (U ⊔ V) := by
  have := comparison_isIso F U V hU hV hW
  have := repDerived_iso F (U ⊔ V)
  have : IsIso (sectionLocalizationComparison (rep F) (U ⊔ V)) :=
    sectionLocalization_injective (repI F) _
  exact asIso (DerivedCategory.Q.map (twoOpenCechMap (inclusion F) U V)) ≪≫
    injectiveCechIso (rep F) U V (rep_inj F) ≪≫
    asIso (sectionLocalizationComparison (rep F) (U ⊔ V)) ≪≫
    (asIso (derivedSectionMap (inclusion F) (U ⊔ V))).symm

/-- The same Čech-to-derived isomorphisms commute with every morphism of
complexes satisfying the three openwise comparison hypotheses. -/
theorem twoOpenCechDerivedIso_naturality (a : F ⟶ G) (U V : Opens X)
    (fu : IsIso (sectionLocalizationComparison F U)) (fv : IsIso (sectionLocalizationComparison F V))
    (fw : IsIso (sectionLocalizationComparison F (U ⊓ V)))
    (gu : IsIso (sectionLocalizationComparison G U)) (gv : IsIso (sectionLocalizationComparison G V))
    (gw : IsIso (sectionLocalizationComparison G (U ⊓ V))) :
    DerivedCategory.Q.map (twoOpenCechMap a U V) ≫ (twoOpenCechDerivedIso G U V gu gv gw).hom =
      (twoOpenCechDerivedIso F U V fu fv fw).hom ≫ derivedSectionMap a (U ⊔ V) := by
  obtain ⟨r,hr⟩ := lift_resolution a (resolve F) (resolve G)
  have z : CommSq (twoOpenCechMap a U V) (twoOpenCechMap (inclusion F) U V)
      (twoOpenCechMap (inclusion G) U V) (twoOpenCechMap r U V) := by
    constructor
    rw [← twoOpenCechMap_comp, ← twoOpenCechMap_comp, hr]
  have z₁ := DerivedCategory.Q.map_commSq z
  have z₂ : CommSq _ _ _ _ := ⟨injectiveCechIso_naturality r U V (rep_inj F) (rep_inj G)⟩
  let T := U ⊔ V
  have z₃ : CommSq _ _ _ _ := ⟨sectionLocalization_naturality r T⟩
  let R := HomotopyCategory.Plus.quotient (Sheaves K X) ⋙ DerivedCategory.Plus.Qh ⋙
    (sections K T).rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.ι
  have := repDerived_iso F T
  have := repDerived_iso G T
  have z₄ : CommSq (R.map a) (asIso (derivedSectionMap (inclusion F) T)).hom
      (asIso (derivedSectionMap (inclusion G) T)).hom (R.map r) := R.map_commSq ⟨hr⟩
  exact (z₁.vert_comp (z₂.vert_comp (z₃.vert_comp z₄.vert_inv))).w

end
end BinomialPowerSums.OpenHypercohomology
