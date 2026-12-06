import BinomialPowerSums.TwoOpenSectionTriangle

/-! # Mayer–Vietoris for bounded-below sheaf hypercohomology

Evaluating a single injective resolution on all opens identifies each ordinary
section complex with its derived evaluation. Naturality identifies the arrows
of the two-open section sequence with the derived restriction maps.
-/

namespace BinomialPowerSums.OpenHypercohomology
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite TopologicalSpace
noncomputable section
universe u
variable {K : Type u} [Field K] {X : TopCat.{u}}
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false

private abbrev loc (F : CochainComplex.Plus (Sheaves K X)) :=
  DerivedCategory.Plus.Qh.obj ((HomotopyCategory.Plus.quotient _).obj F)

/-- Derived sections over an open, as an object of the derived category of
vector spaces. Its homology in degree q is the hypercohomology group. -/
abbrev derivedSections (F : CochainComplex.Plus (Sheaves K X)) (U : Opens X) :=
  ((sections K U).rightDerivedFunctorPlus.obj (loc F)).obj

/-- Derived restriction along an inclusion of opens. -/
abbrev derivedRestriction (F : CochainComplex.Plus (Sheaves K X)) {U V : Opens X} (i : V ⟶ U) :
    derivedSections F U ⟶ derivedSections F V :=
  ((derivedRestrictionTransformation i).app (loc F)).hom

/-- The induced cohomology map agrees with restriction on hypercohomology. -/
theorem homology_derivedRestriction (F : CochainComplex.Plus (Sheaves K X))
    {U V : Opens X} (i : V ⟶ U) (q : ℤ) :
    (DerivedCategory.homologyFunctor _ q).map (derivedRestriction F i) = restrict F i q := rfl

private abbrev resolutionComparison (F : CochainComplex.Plus (Sheaves K X)) (U : Opens X) :
    DerivedCategory.Q.obj (sectionComplex F U) ⟶ derivedSections F U :=
  (DerivedCategory.quotientCompQhIso _).inv.app _ ≫
    ((sections K U).rightDerivedFunctorPlusUnit.app ((HomotopyCategory.Plus.quotient _).obj F)).hom

/-- The comparison from ordinary sections, localized in the derived category,
to total right derived sections on the same open. -/
abbrev sectionLocalizationComparison (F : CochainComplex.Plus (Sheaves K X)) (U : Opens X) :=
  resolutionComparison F U

private theorem resolutionComparison_natural (F : CochainComplex.Plus (Sheaves K X)) {U V : Opens X} (i : V ⟶ U) :
    DerivedCategory.Q.map (resC F i) ≫ resolutionComparison F V =
      resolutionComparison F U ≫ derivedRestriction F i := by
  unfold resolutionComparison
  rw [← Category.assoc, DerivedCategory.quotientCompQhIso_inv_naturality, Category.assoc,
    Category.assoc, derivedRestriction_unit]

/-- Derived restriction commutes with the ordinary-to-derived section comparison. -/
theorem sectionLocalization_restriction (F : CochainComplex.Plus (Sheaves K X)) {U V : Opens X} (i : V ⟶ U) :
    sectionLocalizationComparison F U ≫ derivedRestriction F i =
      DerivedCategory.Q.map (resC F i) ≫ sectionLocalizationComparison F V :=
  (resolutionComparison_natural F i).symm

/-- A single injective resolution computes derived sections simultaneously
on every open, naturally for every inclusion. -/
theorem exists_natural_section_resolution (F : CochainComplex.Plus (Sheaves K X)) :
    ∃ (W : CochainComplex.Plus (Sheaves K X)) (_ : ∀ n, Injective (W.obj.X n))
      (e : ∀ U : Opens X, DerivedCategory.Q.obj (sectionComplex W U) ≅ derivedSections F U),
      ∀ {U V : Opens X} (i : V ⟶ U), DerivedCategory.Q.map (resC W i) ≫ (e V).hom =
        (e U).hom ≫ derivedRestriction F i := by
  obtain ⟨n, hn⟩ := F.property
  let : F.obj.IsStrictlyGE n := hn
  obtain ⟨I, _, a, ha⟩ := CochainComplex.Plus.exists_quasiIso_injective F n
  let W := (InjectiveObject.ι _).mapCochainComplexPlus.obj I
  let m : loc F ⟶ loc W := DerivedCategory.Plus.Qh.map ((HomotopyCategory.Plus.quotient _).map a)
  have hm : IsIso m := by
    apply Localization.inverts DerivedCategory.Plus.Qh (HomotopyCategory.Plus.quasiIso _)
    exact (HomotopyCategory.quotient_map_mem_quasiIso_iff a.hom).mpr ha
  let D (U : Opens X) := (sections K U).rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.ι
  let j (U : Opens X) := (D U).mapIso (asIso m).symm
  have hcmp (U : Opens X) : IsIso (resolutionComparison W U) := by
    have hunit : IsIso ((sections K U).rightDerivedFunctorPlusUnit.app
        ((HomotopyCategory.Plus.quotient _).obj ((InjectiveObject.ι _).mapCochainComplexPlus.obj I))) := inferInstance
    unfold resolutionComparison
    change IsIso ((DerivedCategory.quotientCompQhIso _).inv.app _ ≫
      (DerivedCategory.Plus.ι (C := ModuleCat K)).map ((sections K U).rightDerivedFunctorPlusUnit.app
        ((HomotopyCategory.Plus.quotient _).obj ((InjectiveObject.ι _).mapCochainComplexPlus.obj I))))
    infer_instance
  refine ⟨W, fun n ↦ (I.obj.X n).2, fun U ↦ asIso (resolutionComparison W U) ≪≫ j U, ?_⟩
  intro U V i
  have hn' := congrArg (fun k ↦ k.hom) ((derivedRestrictionTransformation (K := K) i).naturality (asIso m).inv)
  change DerivedCategory.Q.map (resC W i) ≫ resolutionComparison W V ≫ (j V).hom =
    (resolutionComparison W U ≫ (j U).hom) ≫ derivedRestriction F i
  calc
    _ = (DerivedCategory.Q.map (resC W i) ≫ resolutionComparison W V) ≫ (j V).hom :=
      (Category.assoc _ _ _).symm
    _ = (resolutionComparison W U ≫ derivedRestriction W i) ≫ (j V).hom :=
      congrArg (fun k ↦ k ≫ (j V).hom) (resolutionComparison_natural W i)
    _ = resolutionComparison W U ≫ (derivedRestriction W i ≫ (j V).hom) := Category.assoc _ _ _
    _ = resolutionComparison W U ≫ ((j U).hom ≫ derivedRestriction F i) :=
      congrArg (fun k ↦ resolutionComparison W U ≫ k) hn'.symm
    _ = _ := (Category.assoc _ _ _).symm


private abbrev leftUnion (U V : Opens X) : U ⟶ U ⊔ V := homOfLE le_sup_left
private abbrev rightUnion (U V : Opens X) : V ⟶ U ⊔ V := homOfLE le_sup_right
private abbrev leftInter (U V : Opens X) : U ⊓ V ⟶ U := homOfLE inf_le_left
private abbrev rightInter (U V : Opens X) : U ⊓ V ⟶ V := homOfLE inf_le_right

/-- Restriction from a union to its two members. -/
abbrev unionRestrictions (F : CochainComplex.Plus (Sheaves K X)) (U V : Opens X) :
    derivedSections F (U ⊔ V) ⟶ derivedSections F U ⊞ derivedSections F V :=
  biprod.lift (derivedRestriction F (leftUnion U V)) (derivedRestriction F (rightUnion U V))

/-- The signed difference of the two restrictions to the intersection. -/
abbrev intersectionDifference (F : CochainComplex.Plus (Sheaves K X)) (U V : Opens X) :
    derivedSections F U ⊞ derivedSections F V ⟶ derivedSections F (U ⊓ V) :=
  biprod.desc (derivedRestriction F (leftInter U V)) (-(derivedRestriction F (rightInter U V)))

/-- The derived two-open Mayer–Vietoris triangle, with its canonical
pair of restrictions and their signed difference. -/
theorem exists_distinguished_mayerVietoris (F : CochainComplex.Plus (Sheaves K X)) (U V : Opens X) :
    ∃ δ : derivedSections F (U ⊓ V) ⟶ (derivedSections F (U ⊔ V))⟦(1 : ℤ)⟧,
      Triangle.mk (unionRestrictions F U V) (intersectionDifference F U V) δ ∈
        distTriang (DerivedCategory (ModuleCat.{u} K)) := by
  obtain ⟨W, hW, e, he⟩ := exists_natural_section_resolution F
  let T := DerivedCategory.triangleOfSES (unionSectionSequence_shortExact W U V hW)
  let Q := DerivedCategory.Q (C := ModuleCat.{u} K)
  let : Q.Additive := inferInstanceAs (DerivedCategory.Q (C := ModuleCat K)).Additive
  let : PreservesBinaryBiproduct (sectionComplex W U) (sectionComplex W V) Q :=
    preservesBinaryBiproduct_of_preservesBinaryProduct Q
  let e₁ := e (U ⊔ V)
  let e₃ := e (U ⊓ V)
  let e₂ := Q.mapBiprod (sectionComplex W U) (sectionComplex W V) ≪≫ biprod.mapIso (e U) (e V)
  let δ := e₃.inv ≫ T.mor₃ ≫ e₁.hom⟦(1 : ℤ)⟧'
  refine ⟨δ, isomorphic_distinguished T (unionSectionTriangle_distinguished W U V hW) _ ?_⟩
  refine Iso.symm (Triangle.isoMk T _ e₁ e₂ e₃ ?_ ?_ ?_)
  · change Q.map (biprod.lift (resC W _) (resC W _)) ≫
      (Q.mapBiprod (sectionComplex W U) (sectionComplex W V)).hom ≫ biprod.map (e U).hom (e V).hom = e₁.hom ≫ unionRestrictions F U V
    rw [← Category.assoc, biprod.map_lift_mapBiprod]
    apply biprod.hom_ext
    · simpa only [unionRestrictions, Category.assoc, biprod.map_fst, biprod.lift_fst,
        biprod.lift_fst_assoc] using he (leftUnion U V)
    · simpa only [unionRestrictions, Category.assoc, biprod.map_snd, biprod.lift_snd,
        biprod.lift_snd_assoc] using he (rightUnion U V)
  · let c := resC W (leftInter U V)
    let d := resC W (rightInter U V)
    change Q.map (biprod.desc c (-d)) ≫ e₃.hom =
      ((Q.mapBiprod (sectionComplex W U) (sectionComplex W V)).hom ≫ biprod.map (e U).hom (e V).hom) ≫ intersectionDifference F U V
    rw [← biprod.mapBiprod_hom_desc, Category.assoc, Category.assoc]
    apply congrArg (fun k ↦ (Q.mapBiprod (sectionComplex W U) (sectionComplex W V)).hom ≫ k)
    apply biprod.hom_ext'
    · simpa only [intersectionDifference, biprod.inl_desc_assoc, biprod.inl_map_assoc,
        Category.assoc, biprod.inl_desc] using he (leftInter U V)
    · simpa only [intersectionDifference, biprod.inr_desc_assoc, biprod.inr_map_assoc,
        Category.assoc, biprod.inr_desc, Functor.map_neg, Preadditive.neg_comp, Preadditive.comp_neg,
        neg_inj] using congrArg Neg.neg (he (rightInter U V))
  · change T.mor₃ ≫ e₁.hom⟦(1 : ℤ)⟧' = e₃.hom ≫ e₃.inv ≫ T.mor₃ ≫ e₁.hom⟦(1 : ℤ)⟧'
    rw [Iso.hom_inv_id_assoc]

end
end BinomialPowerSums.OpenHypercohomology
