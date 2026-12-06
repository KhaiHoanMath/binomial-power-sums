import BinomialPowerSums.AffineDerivedSections

/-! # Hypercohomology classes of closed forms and restriction to an open

For a bounded-below complex of vector sheaves, evaluation on each open is
an additive functor. Its total right derived functor gives hypercohomology
on that open. Deriving the restriction natural transformation makes the
class of a closed section commute with restriction. No acyclicity of the
terms or affineness of the ambient space is needed.
-/

namespace BinomialPowerSums.OpenHypercohomology
open CategoryTheory Opposite TopologicalSpace
noncomputable section
universe u
variable {K : Type u} [Field K] {X : TopCat.{u}}
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false

abbrev Sheaves (K : Type u) [Field K] (X : TopCat.{u}) :=
  CategoryTheory.Sheaf (Opens.grothendieckTopology X) (ModuleCat.{u} K)

abbrev sections (K : Type u) [Field K] {X : TopCat.{u}} (U : Opens X) :=
  (sheafSections (Opens.grothendieckTopology X) (ModuleCat.{u} K)).obj (op U)

instance (U : Opens X) : (sections K U).Additive where
  map_add := rfl

variable (F : CochainComplex.Plus (Sheaves K X))
private abbrev Fh := (HomotopyCategory.Plus.quotient _).obj F
abbrev sectionComplex (U : Opens X) := ((sections K U).mapHomologicalComplex (.up ℤ)).obj F.obj

/-- The total right derived functor of evaluation on an open, followed by cohomology. -/
def group (U : Opens X) (q : ℤ) : ModuleCat.{u} K :=
  (DerivedCategory.homologyFunctor _ q).obj
    (((sections K U).rightDerivedFunctorPlus.obj (DerivedCategory.Plus.Qh.obj (Fh F))).obj)

private abbrev res {U V : Opens X} (i : V ⟶ U) : sections K U ⟶ sections K V :=
  (sheafSections _ _).map i.op

private def resH {U V : Opens X} (i : V ⟶ U) :
    (sections K U).mapHomotopyCategoryPlus ⟶ (sections K V).mapHomotopyCategoryPlus where
  app M := ObjectProperty.homMk (((res (K := K) i).mapHomotopyCategory (.up ℤ)).app M.obj)
  naturality M N f := by
    apply ObjectProperty.hom_ext
    exact ((res (K := K) i).mapHomotopyCategory (.up ℤ)).naturality f.hom

private abbrev resDerived {U V : Opens X} (i : V ⟶ U) :=
  Functor.rightDerivedNatTrans (sections K U).rightDerivedFunctorPlus (sections K V).rightDerivedFunctorPlus
    (sections K U).rightDerivedFunctorPlusUnit (sections K V).rightDerivedFunctorPlusUnit
    (HomotopyCategory.Plus.quasiIso (Sheaves K X)) (Functor.whiskerRight (resH i) DerivedCategory.Plus.Qh)

/-- The natural transformation between total right derived evaluation
functors attached to the inclusion of one open in another. -/
abbrev derivedRestrictionTransformation {U V : Opens X} (i : V ⟶ U) :=
  resDerived (K := K) i

/-- Naturality of the localization unit for derived restriction, at a
bounded-below complex of sheaves. -/
theorem derivedRestriction_unit {U V : Opens X} (i : V ⟶ U) :
    ((sections K U).rightDerivedFunctorPlusUnit.app (Fh F)).hom ≫
        ((derivedRestrictionTransformation (K := K) i).app (DerivedCategory.Plus.Qh.obj (Fh F))).hom =
      DerivedCategory.Qh.map ((HomotopyCategory.quotient _ _).map
        (((res (K := K) i).mapHomologicalComplex (.up ℤ)).app F.obj)) ≫
        ((sections K V).rightDerivedFunctorPlusUnit.app (Fh F)).hom := by
  exact congrArg (fun f ↦ f.hom)
    (Functor.rightDerivedNatTrans_app (sections K U).rightDerivedFunctorPlus (sections K V).rightDerivedFunctorPlus
      (sections K U).rightDerivedFunctorPlusUnit (sections K V).rightDerivedFunctorPlusUnit
      (HomotopyCategory.Plus.quasiIso (Sheaves K X)) (Functor.whiskerRight (resH i) DerivedCategory.Plus.Qh) (Fh F))

/-- Restriction on hypercohomology, obtained by deriving restriction of sections. -/
def restrict {U V : Opens X} (i : V ⟶ U) (q : ℤ) : group F U q ⟶ group F V q :=
  (DerivedCategory.Plus.ι (C := ModuleCat.{u} K) ⋙ DerivedCategory.homologyFunctor _ q).map
    ((resDerived (K := K) i).app (DerivedCategory.Plus.Qh.obj (Fh F)))

private abbrev underived (U : Opens X) (q : ℤ) : ModuleCat.{u} K :=
  (DerivedCategory.homologyFunctor _ q).obj
    ((DerivedCategory.Plus.Qh.obj ((sections K U).mapHomotopyCategoryPlus.obj (Fh F))).obj)

private def unitMap (U : Opens X) (q : ℤ) : underived F U q ⟶ group F U q :=
  (DerivedCategory.Plus.ι (C := ModuleCat.{u} K) ⋙ DerivedCategory.homologyFunctor _ q).map
    ((sections K U).rightDerivedFunctorPlusUnit.app (Fh F))

private def ordinaryIso (U : Opens X) (q : ℤ) :
    underived F U q ≅ (sectionComplex F U).homology q :=
  (DerivedCategory.homologyFunctorFactorsh _ q).app _ ≪≫ (HomotopyCategory.homologyFunctorFactors _ _ q).app _

/-- Edge comparison from ordinary cohomology of sections to sheaf hypercohomology. -/
def comparison (U : Opens X) (q : ℤ) : (sectionComplex F U).homology q ⟶ group F U q :=
  (ordinaryIso F U q).inv ≫ unitMap F U q

/-- Restriction between the ordinary section complexes, degree by degree. -/
abbrev resC {U V : Opens X} (i : V ⟶ U) : sectionComplex F U ⟶ sectionComplex F V :=
  ((res (K := K) i).mapHomologicalComplex (.up ℤ)).app F.obj

/-- The comparison is natural for restriction to a smaller open. -/
theorem comparison_restrict {U V : Opens X} (i : V ⟶ U) (q : ℤ) :
    comparison F U q ≫ restrict F i q =
    HomologicalComplex.homologyMap (resC F i) q ≫ comparison F V q := by
  let H := DerivedCategory.Plus.ι (C := ModuleCat K) ⋙ DerivedCategory.homologyFunctor _ q
  let a := (Functor.whiskerRight (resH (K := K) i) DerivedCategory.Plus.Qh).app (Fh F)
  have hunit : unitMap F U q ≫ restrict F i q = H.map a ≫ unitMap F V q := by
    have hh := Functor.rightDerivedNatTrans_app (sections K U).rightDerivedFunctorPlus (sections K V).rightDerivedFunctorPlus
      (sections K U).rightDerivedFunctorPlusUnit (sections K V).rightDerivedFunctorPlusUnit
      (HomotopyCategory.Plus.quasiIso (Sheaves K X)) (Functor.whiskerRight (resH i) DerivedCategory.Plus.Qh) (Fh F)
    unfold unitMap restrict
    change H.map _ ≫ H.map _ = H.map _ ≫ H.map _
    rw [← H.map_comp, ← H.map_comp]
    exact congrArg H.map hh
  have hn : (ordinaryIso F U q).inv ≫ H.map a =
      HomologicalComplex.homologyMap (resC F i) q ≫ (ordinaryIso F V q).inv := by
    let b := (HomotopyCategory.quotient _ _).map (resC F i)
    have h₁ := (DerivedCategory.homologyFunctorFactorsh (ModuleCat K) q).inv.naturality b
    have h₂ := (HomotopyCategory.homologyFunctorFactors (ModuleCat K) (.up ℤ) q).inv.naturality (resC F i)
    exact (Category.assoc _ _ _).trans ((congrArg (fun m ↦ _ ≫ m) h₁.symm).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (fun m ↦ m ≫ _) h₂.symm).trans (Category.assoc _ _ _))))
  simp only [comparison, Category.assoc, hunit]
  rw [← Category.assoc, hn, Category.assoc]

/-- A section of degree q annihilated by the differential defines its
hypercohomology class. A section may equivalently be a K-linear map from K. -/
def closedClass (U : Opens X) (q : ℤ) {T : ModuleCat.{u} K}
    (w : T ⟶ (sectionComplex F U).X q) (hw : w ≫ (sectionComplex F U).d q (q+1) = 0) :
    T ⟶ group F U q :=
  (sectionComplex F U).liftCycles w (q+1) (by simp) hw ≫
    (sectionComplex F U).homologyπ q ≫ comparison F U q

/-- A linear combination of closed sections induces the same linear combination
of hypercohomology classes. -/
theorem precomp_closedClass (U : Opens X) (q : ℤ) {T S : ModuleCat.{u} K}
    (w : T ⟶ (sectionComplex F U).X q) (hw : w ≫ (sectionComplex F U).d q (q+1) = 0)
    (a : S ⟶ T) :
    a ≫ closedClass F U q w hw =
      closedClass F U q (a ≫ w) (by rw [Category.assoc, hw, Limits.comp_zero]) := by
  unfold closedClass
  exact (Category.assoc _ _ _).symm.trans (congrArg (fun m ↦ m ≫ _)
    ((sectionComplex F U).comp_liftCycles w (q+1) (by simp) hw a))

/-- Restricting the hypercohomology class of a closed section gives the
class of its restricted section, for every open inclusion. -/
theorem closedClass_restrict {U V : Opens X} (i : V ⟶ U) (q : ℤ) {T : ModuleCat.{u} K}
    (w : T ⟶ (sectionComplex F U).X q) (hw : w ≫ (sectionComplex F U).d q (q+1) = 0) :
    closedClass F U q w hw ≫ restrict F i q =
      closedClass F V q (w ≫ (resC F i).f q) (by rw [Category.assoc, (resC F i).comm, ← Category.assoc, hw, Limits.zero_comp]) := by
  simp only [closedClass, Category.assoc, comparison_restrict, HomologicalComplex.homologyπ_naturality_assoc]
  simp only [HomologicalComplex.liftCycles_comp_cyclesMap_assoc]
/-- Exact forms give the zero hypercohomology class, without an acyclicity assumption. -/
theorem closedClass_boundary (U : Opens X) (q : ℤ) {T : ModuleCat.{u} K} {s : ℤ}
    (w : T ⟶ (sectionComplex F U).X s) :
    closedClass F U q (w ≫ (sectionComplex F U).d s q) (by rw [Category.assoc, (sectionComplex F U).d_comp_d, Limits.comp_zero]) = 0 := by
  unfold closedClass
  exact (Category.assoc _ _ _).symm.trans ((congrArg (fun m ↦ m ≫ comparison F U q)
    ((sectionComplex F U).liftCycles_homologyπ_eq_zero_of_boundary _ (q+1) (by simp) w rfl)).trans Limits.zero_comp)

end
end BinomialPowerSums.OpenHypercohomology
