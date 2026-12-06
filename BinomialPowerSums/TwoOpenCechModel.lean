import BinomialPowerSums.DerivedMayerVietoris
import BinomialPowerSums.CechConeComparison
import Mathlib.Algebra.Homology.HomotopyCategory.MappingCocone

/-! # The two-open Čech complex and derived sections

The Čech complex for two opens is the shifted cone of the difference of the
ordinary restrictions. A map between sheaf complexes induces an actual map of
these cones. When ordinary sections on the two members and their intersection
already compute derived sections, the Čech complex computes derived sections on
the union.
-/

namespace BinomialPowerSums.OpenHypercohomology
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite TopologicalSpace CochainComplex
noncomputable section
universe u
variable {K : Type u} [Field K] {X : TopCat.{u}}
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
variable {F G : CochainComplex.Plus (Sheaves K X)} (a : F ⟶ G) (U V : Opens X)

/-- A morphism of sheaf complexes evaluated on an open. -/
abbrev sectionMap : sectionComplex F U ⟶ sectionComplex G U :=
  ((sections K U).mapHomologicalComplex (.up ℤ)).map a.hom

private theorem sectionMap_restrict {U V : Opens X} (i : V ⟶ U) :
    sectionMap a U ≫ resC G i = resC F i ≫ sectionMap a V :=
  (((sheafSections _ _).map i.op).mapHomologicalComplex (.up ℤ)).naturality a.hom

/-- The cochain maps on ordinary sections form a morphism of the two-open
section sequences. -/
def unionSectionSequenceMap : unionSectionSequence F U V ⟶ unionSectionSequence G U V :=
  ShortComplex.homMk (sectionMap a (U ⊔ V)) (biprod.map (sectionMap a U) (sectionMap a V))
    (sectionMap a (U ⊓ V)) (by
      change _ ≫ biprod.lift _ _ = biprod.lift _ _ ≫ biprod.map _ _
      apply biprod.hom_ext
      · simpa only [Category.assoc, biprod.map_fst, biprod.lift_fst, biprod.lift_fst_assoc]
          using sectionMap_restrict a (homOfLE le_sup_left : U ⟶ U ⊔ V)
      · simpa only [Category.assoc, biprod.map_snd, biprod.lift_snd, biprod.lift_snd_assoc]
          using sectionMap_restrict a (homOfLE le_sup_right : V ⟶ U ⊔ V)) (by
      change biprod.map _ _ ≫ biprod.desc _ (-_) = biprod.desc _ (-_) ≫ _
      apply biprod.hom_ext'
      · simpa only [biprod.inl_desc_assoc, biprod.inl_map_assoc, Category.assoc, biprod.inl_desc]
          using sectionMap_restrict a (homOfLE inf_le_left : U ⊓ V ⟶ U)
      · simpa only [biprod.inr_desc_assoc, biprod.inr_map_assoc, Category.assoc, biprod.inr_desc,
            Preadditive.neg_comp, Preadditive.comp_neg, neg_inj]
          using congrArg Neg.neg (sectionMap_restrict a (homOfLE inf_le_right : U ⊓ V ⟶ V)))

/-- Ordinary Čech totalization for two opens. -/
abbrev twoOpenCechComplex (F : CochainComplex.Plus (Sheaves K X)) (U V : Opens X) :=
  mappingCocone (unionSectionSequence F U V).g

/-- The functorial map on ordinary Čech totalizations induced by an actual
morphism of sheaf complexes. -/
def twoOpenCechMap : twoOpenCechComplex F U V ⟶ twoOpenCechComplex G U V :=
  (mappingCone.map _ _ (unionSectionSequenceMap a U V).τ₂ (unionSectionSequenceMap a U V).τ₃
    (unionSectionSequenceMap a U V).comm₂₃.symm)⟦(-1 : ℤ)⟧'

private theorem quasiIso_biprodMap {A B A' B' : CochainComplex (ModuleCat.{u} K) ℤ}
    (f : A ⟶ A') (g : B ⟶ B') (hf : QuasiIso f) (hg : QuasiIso g) : QuasiIso (biprod.map f g) := by
  let Q := DerivedCategory.Q (C := ModuleCat.{u} K)
  let : Q.Additive := inferInstanceAs (DerivedCategory.Q (C := ModuleCat K)).Additive
  let : PreservesBinaryBiproduct A B Q := preservesBinaryBiproduct_of_preservesBinaryProduct Q
  let : PreservesBinaryBiproduct A' B' Q := preservesBinaryBiproduct_of_preservesBinaryProduct Q
  have h : Q.map (biprod.map f g) ≫ (Q.mapBiprod A' B').hom =
      (Q.mapBiprod A B).hom ≫ biprod.map (Q.map f) (Q.map g) := by
    apply biprod.hom_ext
    · simp only [Functor.mapBiprod_hom, Category.assoc, biprod.map_fst, biprod.lift_fst, biprod.lift_fst_assoc]
      rw [← Q.map_comp, ← Q.map_comp, biprod.map_fst]
    · simp only [Functor.mapBiprod_hom, Category.assoc, biprod.map_snd, biprod.lift_snd, biprod.lift_snd_assoc]
      rw [← Q.map_comp, ← Q.map_comp, biprod.map_snd]
  have hf' : IsIso (Q.map f) := (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr hf
  have hg' : IsIso (Q.map g) := (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr hg
  have : IsIso (biprod.map (Q.map f) (Q.map g)) := (biprod.mapIso (asIso (Q.map f)) (asIso (Q.map g))).isIso_hom
  apply (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mp
  apply (isIso_comp_right_iff _ (Q.mapBiprod A' B').hom).mp
  rw [h]
  infer_instance

/-- The actual map of Čech totalizations is a quasi-isomorphism if the
map is a quasi-isomorphism on sections of the two opens and their intersection. -/
theorem quasiIso_twoOpenCechMap (hu : QuasiIso (sectionMap a U)) (hv : QuasiIso (sectionMap a V))
    (hw : QuasiIso (sectionMap a (U ⊓ V))) : QuasiIso (twoOpenCechMap a U V) := by
  apply (CochainComplex.quasiIso_shift_iff _ _).mpr
  exact CechConeComparison.quasiIso_coneMap _ _ _ _ _ (quasiIso_biprodMap _ _ hu hv) hw


/-- The localized Čech complex of an injective resolution computes the
ordinary sections of that resolution on the union. The two isomorphisms
in the middle are induced by the chain maps of the natural cone comparison. -/
def injectiveCechIso (W : CochainComplex.Plus (Sheaves K X)) (U V : Opens X)
    (hW : ∀ n, Injective (W.obj.X n)) :
    DerivedCategory.Q.obj (twoOpenCechComplex W U V) ≅ DerivedCategory.Q.obj (sectionComplex W (U ⊔ V)) := by
  let S := unionSectionSequence W U V
  let f := (CechConeComparison.toCone S)⟦(-1 : ℤ)⟧'
  let g := (CechConeComparison.toShift S)⟦(-1 : ℤ)⟧'
  have hf : QuasiIso f := (CochainComplex.quasiIso_shift_iff _ _).mpr
    (CechConeComparison.quasiIso_toCone S (unionSectionSequence_shortExact W U V hW))
  have hg : QuasiIso g := (CochainComplex.quasiIso_shift_iff _ _).mpr (CechConeComparison.quasiIso_toShift S)
  have : IsIso (DerivedCategory.Q.map f) := (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr hf
  have : IsIso (DerivedCategory.Q.map g) := (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr hg
  exact (asIso (DerivedCategory.Q.map f)).symm ≪≫ asIso (DerivedCategory.Q.map g) ≪≫
    DerivedCategory.Q.mapIso ((shiftFunctorCompIsoId _ (1 : ℤ) (-1) (by decide)).app S.X₁)

private abbrev locMap := DerivedCategory.Plus.Qh.map ((HomotopyCategory.Plus.quotient _).map a)

/-- Derived sections applied to a morphism of sheaf complexes. -/
abbrev derivedSectionMap : derivedSections F U ⟶ derivedSections G U :=
  ((sections K U).rightDerivedFunctorPlus.map (locMap a)).hom

/-- The ordinary-to-derived comparison is natural in the complex of sheaves. -/
theorem sectionLocalization_naturality :
    DerivedCategory.Q.map (sectionMap a U) ≫ sectionLocalizationComparison G U =
      sectionLocalizationComparison F U ≫ derivedSectionMap a U := by
  have h := congrArg (fun k ↦ k.hom)
    ((sections K U).rightDerivedFunctorPlusUnit.naturality ((HomotopyCategory.Plus.quotient _).map a))
  change DerivedCategory.Q.map (sectionMap a U) ≫ (DerivedCategory.quotientCompQhIso _).inv.app _ ≫ _ =
    ((DerivedCategory.quotientCompQhIso _).inv.app _ ≫ _) ≫ _
  rw [← Category.assoc, DerivedCategory.quotientCompQhIso_inv_naturality]
  exact (Category.assoc _ _ _).trans ((congrArg (fun k ↦ _ ≫ k) h).trans (Category.assoc _ _ _).symm)

/-- The edge map is invertible on complexes of injective sheaves. -/
theorem sectionLocalization_injective (I : CochainComplex.Plus (InjectiveObject (Sheaves K X))) (U : Opens X) :
    IsIso (sectionLocalizationComparison ((InjectiveObject.ι _).mapCochainComplexPlus.obj I) U) := by
  change IsIso ((DerivedCategory.quotientCompQhIso _).inv.app _ ≫
    (DerivedCategory.Plus.ι (C := ModuleCat K)).map ((sections K U).rightDerivedFunctorPlusUnit.app
      ((HomotopyCategory.Plus.quotient _).obj ((InjectiveObject.ι _).mapCochainComplexPlus.obj I))))
  infer_instance

/-- On an open where ordinary sections compute derived sections, evaluation
of a quasi-isomorphism into an injective resolution is a quasi-isomorphism. -/
theorem quasiIso_sectionMap_of_isIso {I : CochainComplex.Plus (InjectiveObject (Sheaves K X))}
    (i : F ⟶ (InjectiveObject.ι _).mapCochainComplexPlus.obj I) (hi : CochainComplex.Plus.quasiIso _ i)
    (U : Opens X) (hU : IsIso (sectionLocalizationComparison F U)) : QuasiIso (sectionMap i U) := by
  have hloc : IsIso (locMap i) := by
    apply Localization.inverts DerivedCategory.Plus.Qh (HomotopyCategory.Plus.quasiIso _)
    exact (HomotopyCategory.quotient_map_mem_quasiIso_iff i.hom).mpr hi
  have hm : IsIso (derivedSectionMap i U) :=
    (DerivedCategory.Plus.ι (C := ModuleCat K)).map_isIso ((sections K U).rightDerivedFunctorPlus.map (locMap i))
  have htarget := sectionLocalization_injective I U
  apply (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mp
  apply (isIso_comp_right_iff _ (sectionLocalizationComparison _ U)).mp
  rw [sectionLocalization_naturality]
  infer_instance

/-- Three comparisons on the open cover suffice to identify the ordinary
two-open Čech complex with derived sections on the union. -/
theorem nonempty_twoOpenCechIso (F : CochainComplex.Plus (Sheaves K X)) (U V : Opens X)
    (hU : IsIso (sectionLocalizationComparison F U)) (hV : IsIso (sectionLocalizationComparison F V))
    (hW : IsIso (sectionLocalizationComparison F (U ⊓ V))) :
    Nonempty (DerivedCategory.Q.obj (twoOpenCechComplex F U V) ≅ derivedSections F (U ⊔ V)) := by
  obtain ⟨n, hn⟩ := F.property
  let : F.obj.IsStrictlyGE n := hn
  obtain ⟨I, _, i, hi⟩ := CochainComplex.Plus.exists_quasiIso_injective F n
  let W := (InjectiveObject.ι _).mapCochainComplexPlus.obj I
  have hloc : IsIso (locMap i) := by
    apply Localization.inverts DerivedCategory.Plus.Qh (HomotopyCategory.Plus.quasiIso _)
    exact (HomotopyCategory.quotient_map_mem_quasiIso_iff i.hom).mpr hi
  let T := U ⊔ V
  have hm : IsIso (derivedSectionMap i T) :=
    (DerivedCategory.Plus.ι (C := ModuleCat K)).map_isIso ((sections K T).rightDerivedFunctorPlus.map (locMap i))
  have hu := sectionLocalization_injective I T
  have hcmp := quasiIso_twoOpenCechMap i U V (quasiIso_sectionMap_of_isIso i hi U hU)
    (quasiIso_sectionMap_of_isIso i hi V hV) (quasiIso_sectionMap_of_isIso i hi _ hW)
  have := (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr hcmp
  exact ⟨asIso (DerivedCategory.Q.map (twoOpenCechMap i U V)) ≪≫
    injectiveCechIso W U V (fun n ↦ (I.obj.X n).2) ≪≫ asIso (sectionLocalizationComparison W T) ≪≫
    (asIso (derivedSectionMap i T)).symm⟩

end
end BinomialPowerSums.OpenHypercohomology
