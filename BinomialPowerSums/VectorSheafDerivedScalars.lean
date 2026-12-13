import BinomialPowerSums.InjectiveComparison
import BinomialPowerSums.VectorSheafScalars

/-! # Scalar restriction on derived sections

The comparison from ordinary to derived sections is natural in the input
complex. Restriction of scalars preserves quasi-isomorphisms and injective
objects. The ordinary comparison therefore induces a natural isomorphism
on all bounded-below hypercohomology groups.
-/

namespace BinomialPowerSums.VectorSheafScalars
open CategoryTheory CategoryTheory.Functor
open DerivedOpenDirectImage UniversalExterior
noncomputable section
universe u
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
variable (k K : Type u) [Field k] [Field K] [Algebra k K] (T : TopCat.{u}) (q : ℤ)

private abbrev rest := ModuleCat.restrictScalars.{u} (algebraMap k K)
private abbrev R := restrictVectorSheaves.{u,u} k K T

/-- Cohomology of the ordinary sections of a bounded-below complex. -/
abbrev ordinary :=
  CochainComplex.Plus.ι (Sh K T) ⋙ (sections K T).mapHomologicalComplex (.up ℤ) ⋙
    HomologicalComplex.homologyFunctor _ _ q

/-- Cohomology of derived global sections. -/
abbrev derived :=
  DerivedCategory.Plus.Q (C := Sh K T) ⋙
    (sections K T).rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.homologyFunctor _ q

private abbrev ordinary' :=
  HomotopyCategory.Plus.quotient (Sh K T) ⋙ (sections K T).mapHomotopyCategoryPlus ⋙
    DerivedCategory.Plus.Qh ⋙ DerivedCategory.Plus.homologyFunctor _ q

private def ordinaryFactors : ordinary' K T q ≅ ordinary K T q :=
  let Γ := sections K T
  isoWhiskerLeft (CochainComplex.Plus.ι (Sh K T)) <|
    isoWhiskerLeft (HomotopyCategory.quotient _ _ ⋙ Γ.mapHomotopyCategory _)
      (DerivedCategory.homologyFunctorFactorsh _ q) ≪≫
    isoWhiskerRight (Γ.mapHomotopyCategoryFactors _) (HomotopyCategory.homologyFunctor _ _ q) ≪≫
    isoWhiskerLeft (Γ.mapHomologicalComplex _) (HomotopyCategory.homologyFunctorFactors _ _ q)

/-- The natural map from ordinary cohomology to hypercohomology. -/
def comparison : ordinary K T q ⟶ derived K T q :=
  (ordinaryFactors K T q).inv ≫
    whiskerLeft (HomotopyCategory.Plus.quotient (Sh K T))
      (whiskerRight (sections K T).rightDerivedFunctorPlusUnit
        (DerivedCategory.Plus.homologyFunctor _ q))

theorem comparison_isIso (I : CochainComplex.Plus (Sh K T))
    [∀ n, Injective (I.obj.X n)] : IsIso ((comparison K T q).app I) := by
  change IsIso ((ordinaryFactors K T q).inv.app I ≫
    (DerivedCategory.Plus.homologyFunctor (ModuleCat.{u} K) q).map
      ((sections K T).rightDerivedFunctorPlusUnit.app
        ((HomotopyCategory.Plus.quotient _).obj I)))
  infer_instance

theorem derived_inverts : (CochainComplex.Plus.quasiIso (Sh K T)).IsInvertedBy (derived K T q) := by
  intro X Y f hf
  have : IsIso (DerivedCategory.Plus.Qh.map ((HomotopyCategory.Plus.quotient _).map f)) := by
    apply Localization.inverts DerivedCategory.Plus.Qh (HomotopyCategory.Plus.quasiIso _)
    exact (HomotopyCategory.quotient_map_mem_quasiIso_iff f.hom).mpr hf
  exact ((sections K T).rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.homologyFunctor _ q).map_isIso
    (DerivedCategory.Plus.Qh.map ((HomotopyCategory.Plus.quotient _).map f))

/-- On ordinary sections this is the canonical comparison for homology
under the exact functor on vector spaces. -/
def ordinaryRestriction :
    ordinary K T q ⋙ rest k K ≅ (R k K T).mapCochainComplexPlus ⋙ ordinary k T q := by
  let Γ := (sections K T).mapHomologicalComplex (.up ℤ)
  refine NatIso.ofComponents
    (fun I => (((Γ.obj I.obj).sc q).mapHomologyIso (rest k K)).symm) ?_
  intro I J f
  exact ShortComplex.mapHomologyIso_inv_naturality
    ((HomologicalComplex.shortComplexFunctor _ _ q).map (Γ.map f.hom)) (rest k K)

private abbrev α := whiskerRight (comparison K T q) (rest k K)
private abbrev β := (ordinaryRestriction k K T q).hom ≫
  whiskerLeft (R k K T).mapCochainComplexPlus (comparison k T q)

private theorem leftInverts :
    (CochainComplex.Plus.quasiIso (Sh K T)).IsInvertedBy (derived K T q ⋙ rest k K) := by
  intro X Y f hf
  have := derived_inverts K T q f hf
  exact (rest k K).map_isIso ((derived K T q).map f)

private theorem rightInverts :
    (CochainComplex.Plus.quasiIso (Sh K T)).IsInvertedBy
      ((R k K T).mapCochainComplexPlus ⋙ derived k T q) := by
  intro X Y f hf
  have : QuasiIso f.hom := hf
  have : (R k K T).Additive := ⟨rfl⟩
  have : (R k K T).PreservesHomology := restrictVectorSheaves_preservesHomology k K T
  exact derived_inverts k T q ((R k K T).mapCochainComplexPlus.map f)
    (HomologicalComplex.quasiIso_map_of_preservesHomology f.hom (R k K T))

private abbrev forgetInj := (InjectiveObject.ι (Sh K T)).mapCochainComplexPlus

private theorem leftIso (I : CochainComplex.Plus (InjectiveObject (Sh K T))) :
    IsIso ((α k K T q).app ((forgetInj K T).obj I)) := by
  have (n : ℤ) : Injective (((forgetInj K T).obj I).obj.X n) := (I.obj.X n).property
  have := comparison_isIso K T q ((forgetInj K T).obj I)
  exact (rest k K).map_isIso _

private theorem rightIso (I : CochainComplex.Plus (InjectiveObject (Sh K T))) :
    IsIso ((β k K T q).app ((forgetInj K T).obj I)) := by
  let J := (forgetInj K T).obj I
  have (n : ℤ) : Injective (((R k K T).mapCochainComplexPlus.obj J).obj.X n) :=
    (R k K T).injective_obj_of_injective (I.obj.X n).property
  have := comparison_isIso k T q ((R k K T).mapCochainComplexPlus.obj J)
  change IsIso ((ordinaryRestriction k K T q).hom.app J ≫
    (comparison k T q).app ((R k K T).mapCochainComplexPlus.obj J))
  infer_instance

/-- Scalar restriction commutes naturally with derived global cohomology
in every degree, on bounded-below complexes of vector sheaves. -/
def derivedRestriction :
    derived K T q ⋙ rest k K ≅ (R k K T).mapCochainComplexPlus ⋙ derived k T q :=
  InjectiveComparison.iso (α k K T q) (β k K T q) (leftInverts k K T q)
    (rightInverts k K T q) (leftIso k K T q) (rightIso k K T q)

/-- Compatibility with the ordinary-to-derived section maps. -/
theorem derivedRestriction_fac :
    whiskerRight (comparison K T q) (rest k K) ≫ (derivedRestriction k K T q).hom =
      (ordinaryRestriction k K T q).hom ≫
        whiskerLeft (R k K T).mapCochainComplexPlus (comparison k T q) :=
  InjectiveComparison.iso_fac (α k K T q) (β k K T q) (leftInverts k K T q)
    (rightInverts k K T q) (leftIso k K T q) (rightIso k K T q)

end
end BinomialPowerSums.VectorSheafScalars
