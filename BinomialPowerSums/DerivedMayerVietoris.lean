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

private theorem resolutionComparison_natural (F : CochainComplex.Plus (Sheaves K X)) {U V : Opens X} (i : V ⟶ U) :
    DerivedCategory.Q.map (resC F i) ≫ resolutionComparison F V =
      resolutionComparison F U ≫ derivedRestriction F i := by
  unfold resolutionComparison
  rw [← Category.assoc, DerivedCategory.quotientCompQhIso_inv_naturality, Category.assoc,
    Category.assoc, derivedRestriction_unit]

/-- A single injective resolution computes derived sections simultaneously
on every open, naturally for every inclusion. -/
theorem exists_natural_section_resolution (F : CochainComplex.Plus (Sheaves K X)) :
    ∃ (W : CochainComplex.Plus (Sheaves K X)) (_ : ∀ n, Injective (W.obj.X n))
      (e : ∀ U : Opens X, DerivedCategory.Q.obj (sectionComplex W U) ≅ derivedSections F U),
      ∀ {U V : Opens X} (i : V ⟶ U), DerivedCategory.Q.map (resC W i) ≫ (e V).hom =
        (e U).hom ≫ derivedRestriction F i := by
  obtain ⟨n, hn⟩ := F.property
  letI : F.obj.IsStrictlyGE n := hn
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
    exact IsIso.comp_isIso _ ((DerivedCategory.Plus.ι (C := ModuleCat K)).map
      ((sections K U).rightDerivedFunctorPlusUnit.app ((HomotopyCategory.Plus.quotient _).obj W)))
  refine ⟨W, fun n ↦ (I.obj.X n).2, fun U ↦ asIso (resolutionComparison W U) ≪≫ j U, ?_⟩
  intro U V i
  have hn' := congrArg (fun k ↦ k.hom) ((derivedRestrictionTransformation (K := K) i).naturality (asIso m).inv)
  change DerivedCategory.Q.map (resC W i) ≫ resolutionComparison W V ≫ (j V).hom =
    (resolutionComparison W U ≫ (j U).hom) ≫ derivedRestriction F i
  rw [← Category.assoc, resolutionComparison_natural, Category.assoc, Category.assoc]
  exact congrArg (fun k ↦ resolutionComparison W U ≫ k) hn'.symm

end
end BinomialPowerSums.OpenHypercohomology
