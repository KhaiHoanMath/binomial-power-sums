import BinomialPowerSums.ComparisonDescentNaturality

/-!
# Simultaneous realization of all derived operations

On a bounded-below sheaf complex choose a single injective replacement.
Every derived endomorphism is represented by an actual map on it.
The same map computes the induced operations on hypercohomology of
every open, in every degree.
-/

namespace BinomialPowerSums.OpenHypercohomology
open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace HomologicalComplex
noncomputable section
universe u
variable {X : TopCat.{u}} {K : Type u} [Field K]
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 750000
attribute [local instance] HasDerivedCategory.standard

abbrev localize (K : Type u) [Field K] (X : TopCat.{u}) :=
  DerivedCategory.Plus.Q (C := Sheaves K X)

abbrev openH (K : Type u) [Field K] (U : Opens X) (i : ℤ) :=
  (sections K U).rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.homologyFunctor _ i

variable (U : Opens X) (i : ℤ)

/-- The ordinary cohomology of the complex of sections. -/
abbrev sectionsOrdinary :=
  CochainComplex.Plus.ι (Sheaves K X) ⋙ (sections K U).mapHomologicalComplex (.up ℤ) ⋙
    HomologicalComplex.homologyFunctor _ _ i

private abbrev sectionsViaHomotopy :=
  HomotopyCategory.Plus.quotient (Sheaves K X) ⋙ (sections K U).mapHomotopyCategoryPlus ⋙
    DerivedCategory.Plus.Qh ⋙ DerivedCategory.Plus.homologyFunctor _ i

open CategoryTheory.Functor

private def factorIso : sectionsViaHomotopy (K:=K) U i ≅ sectionsOrdinary U i :=
  let Γ := sections K U
  isoWhiskerLeft (CochainComplex.Plus.ι (Sheaves K X)) <|
    isoWhiskerLeft (HomotopyCategory.quotient _ _ ⋙ Γ.mapHomotopyCategory _)
      (DerivedCategory.homologyFunctorFactorsh _ i) ≪≫
    isoWhiskerRight (Γ.mapHomotopyCategoryFactors _) (HomotopyCategory.homologyFunctor _ _ i) ≪≫
    isoWhiskerLeft (Γ.mapHomologicalComplex _) (HomotopyCategory.homologyFunctorFactors _ _ i)

def sectionsCompare : sectionsOrdinary (K:=K) U i ⟶ localize K X ⋙ openH K U i :=
  (factorIso U i).inv ≫
    whiskerLeft (HomotopyCategory.Plus.quotient (Sheaves K X))
      (whiskerRight (sections K U).rightDerivedFunctorPlusUnit
        (DerivedCategory.Plus.homologyFunctor _ i))

theorem sectionsCompare_iso (J : CochainComplex.Plus (Sheaves K X))
    [∀ n, Injective (J.obj.X n)] : IsIso ((sectionsCompare U i).app J) := by
  change IsIso ((factorIso U i).inv.app J ≫
    (DerivedCategory.Plus.homologyFunctor (ModuleCat.{u} K) i).map
      ((sections K U).rightDerivedFunctorPlusUnit.app
        ((HomotopyCategory.Plus.quotient _).obj J)))
  infer_instance

theorem simultaneous (F : CochainComplex.Plus (Sheaves K X)) :
    ∃ (J : CochainComplex.Plus (Sheaves K X)) (_ : ∀ n, Injective (J.obj.X n))
      (e : ∀ U i, sectionH J U i ≅ group F U i),
      ∀ b : (localize K X).obj F ⟶ (localize K X).obj F,
      ∃ f : J ⟶ J, ∀ U i, onSections U i f ≫ (e U i).hom =
        (e U i).hom ≫ (openH K U i).map b := by
  obtain ⟨n,hn⟩ := F.property
  let : F.obj.IsStrictlyGE n := hn
  obtain ⟨I,_,a,ha⟩ := CochainComplex.Plus.exists_quasiIso_injective F n
  let J := (InjectiveObject.ι _).mapCochainComplexPlus.obj I
  have hJ (n : ℤ) : Injective (J.obj.X n) := (I.obj.X n).property
  let Q := HomotopyCategory.Plus.quotient (Sheaves K X)
  let L := DerivedCategory.Plus.Qh (C := Sheaves K X)
  have : IsIso ((localize K X).map a) := by
    apply Localization.inverts L (HomotopyCategory.Plus.quasiIso _)
    exact (HomotopyCategory.quotient_map_mem_quasiIso_iff a.hom).mpr ha
  let s : (localize K X).obj F ≅ (localize K X).obj J := asIso ((localize K X).map a)
  have cmp (U : Opens X) (i : ℤ) := sectionsCompare_iso U i J
  refine ⟨J,hJ,fun U i => asIso ((sectionsCompare U i).app J) ≪≫ (openH K U i).mapIso s.symm,?_⟩
  intro b
  have hki : CochainComplex.IsKInjective (Q.obj J).obj.as :=
    inferInstanceAs (CochainComplex.IsKInjective
      (((InjectiveObject.ι _).mapHomologicalComplex (.up ℤ)).obj I.obj))
  obtain ⟨g,hg⟩ := (DerivedCategory.Plus.Qh_map_bijective_of_isKInjective (Q.obj J) _ hki).surjective
    (s.inv ≫ b ≫ s.hom)
  obtain ⟨f,rfl⟩ := Q.map_surjective g
  refine ⟨f,fun U i => ?_⟩
  change (sectionsOrdinary U i).map f ≫ (sectionsCompare U i).app J ≫ (openH K U i).map s.inv =
    ((sectionsCompare U i).app J ≫ (openH K U i).map s.inv) ≫ _
  rw [← Category.assoc,(sectionsCompare U i).naturality,Category.assoc,Category.assoc]
  congr 1
  change (openH K U i).map ((localize K X).map f) ≫ _ = _
  rw [← Functor.map_comp,← Functor.map_comp]
  change (localize K X).map f = s.inv ≫ b ≫ s.hom at hg
  rw [hg,Category.assoc,Category.assoc,s.hom_inv_id,Category.comp_id]

end
end BinomialPowerSums.OpenHypercohomology
