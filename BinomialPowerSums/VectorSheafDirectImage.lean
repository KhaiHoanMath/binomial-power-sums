import BinomialPowerSums.VectorSheafHypercohomology

/-! # The direct image comparison as a natural transformation

Ordinary direct image of a sheaf is left exact and sends injectives to
injectives. The comparison from cohomology of a termwise direct image
to cohomology on the source is therefore natural on all bounded-below
complexes, even when the termwise direct image is not derived.
-/

namespace BinomialPowerSums.VectorSheafImage
open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor DerivedOpenDirectImage VectorSheafScalars
noncomputable section
universe u
variable (K : Type u) [Field K] {X Y : TopCat.{u}} (j : X ⟶ Y) (q : ℤ)
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false

/-- Direct image of vector sheaves preserves injective objects for an
arbitrary continuous map. -/
theorem direct_injectives :
    (DerivedOpenDirectImage.direct K j).PreservesInjectiveObjects := by
  have : PreservesFiniteLimits (TopCat.Sheaf.pullback (ModuleCat.{u} K) j) := by
    unfold TopCat.Sheaf.pullback
    apply Functor.sheafPullbackConstruction.preservesFiniteLimits
  exact Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{u} K) j)

private abbrev J := direct K j
private abbrev L := (J K j).mapCochainComplexPlus
private abbrev R := (sections K Y).rightDerivedFunctorPlus ⋙
  DerivedCategory.Plus.homologyFunctor _ q

private abbrev through := DerivedCategory.Plus.Q ⋙ (J K j).rightDerivedFunctorPlus ⋙ R K (Y := Y) q

private def bridge : L K j ⋙ derived K Y q ⟶ through K j q :=
  whiskerLeft (HomotopyCategory.Plus.quotient (Sh K X))
    (whiskerRight (J K j).rightDerivedFunctorPlusUnit (R K (Y := Y) q))

/-- Sections on the ambient space of every termwise direct image are
the sections on the source. -/
def onOrdinary : ordinary K X q ≅ L K j ⋙ ordinary K Y q :=
  NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => by simp; rfl)

private abbrev toImage :=
  (onOrdinary K j q).hom ≫ whiskerLeft (L K j) (VectorSheafScalars.comparison K Y q)

private theorem throughInverts :
    (CochainComplex.Plus.quasiIso (Sh K X)).IsInvertedBy (through K j q) := by
  intro A B f hf
  have : IsIso (DerivedCategory.Plus.Q.map f) := by
    apply Localization.inverts DerivedCategory.Plus.Qh (HomotopyCategory.Plus.quasiIso _)
    exact (HomotopyCategory.quotient_map_mem_quasiIso_iff f.hom).mpr hf
  exact ((J K j).rightDerivedFunctorPlus ⋙ R K (Y := Y) q).map_isIso (DerivedCategory.Plus.Q.map f)

private abbrev inj := (InjectiveObject.ι (Sh K X)).mapCochainComplexPlus

private theorem throughIso (I : CochainComplex.Plus (InjectiveObject (Sh K X))) :
    IsIso ((toImage K j q ≫ bridge K j q).app ((inj K (X := X)).obj I)) := by
  let A := (inj K (X := X)).obj I
  let : (J K j).PreservesInjectiveObjects := direct_injectives K j
  have (n : ℤ) : Injective (((L K j).obj A).obj.X n) :=
    (J K j).injective_obj_of_injective (I.obj.X n).property
  have := comparison_isIso K Y q ((L K j).obj A)
  change IsIso (((onOrdinary K j q).hom.app A ≫
      (VectorSheafScalars.comparison K Y q).app ((L K j).obj A)) ≫
    (R K (Y := Y) q).map ((J K j).rightDerivedFunctorPlusUnit.app
      ((HomotopyCategory.Plus.quotient _).obj A)))
  infer_instance

private theorem originalIso (I : CochainComplex.Plus (InjectiveObject (Sh K X))) :
    IsIso ((VectorSheafScalars.comparison K X q).app ((inj K (X := X)).obj I)) := by
  have (n : ℤ) : Injective (((inj K (X := X)).obj I).obj.X n) := (I.obj.X n).property
  exact comparison_isIso K X q _

private def throughIsoDerived : through K j q ≅ derived K X q :=
  InjectiveComparison.iso (toImage K j q ≫ bridge K j q) (VectorSheafScalars.comparison K X q)
    (throughInverts K j q) (derived_inverts K X q) (throughIso K j q) (originalIso K q)

/-- Each hypercohomology degree of the canonical direct image map. -/
def comparison : (direct K j).mapCochainComplexPlus ⋙ derived K Y q ⟶ derived K X q :=
  bridge K j q ≫ (throughIsoDerived K j q).hom

/-- Characterization on ordinary cohomology of the complexes of sections. -/
theorem comparison_fac :
    (onOrdinary K j q).hom ≫ whiskerLeft (L K j) (VectorSheafScalars.comparison K Y q) ≫
      comparison K j q = VectorSheafScalars.comparison K X q := by
  have h := InjectiveComparison.iso_fac (toImage K j q ≫ bridge K j q)
    (VectorSheafScalars.comparison K X q) (throughInverts K j q) (derived_inverts K X q)
    (throughIso K j q) (originalIso K q)
  unfold comparison throughIsoDerived
  simpa only [toImage, Category.assoc] using h

/-- Invertibility whenever ordinary direct image computes the derived one. -/
theorem comparison_isIso (F : CochainComplex (Sh K X) ℕ)
    [IsIso (AffineDirectImage.comparison j F)] :
    IsIso ((comparison K j q).app (AffineDirectImage.bounded F)) := by
  change IsIso ((R K (Y := Y) q).map (AffineDirectImage.comparison j F) ≫
    (throughIsoDerived K j q).hom.app (AffineDirectImage.bounded F))
  infer_instance

/-- Naturality for nonnegative complexes, after commuting extension by zero
with the direct image. -/
def hyperComparison :
    (direct K j).mapHomologicalComplex (.up ℕ) ⋙ hyperFunctor K Y q ⟶ hyperFunctor K X q :=
  whiskerRight (mapNonnegativeIso (direct K j)).hom (derived K Y q) ≫
    whiskerLeft (extendNonnegative (Sh K X)) (comparison K j q)

variable (F : CochainComplex (Sh K X) ℕ) [IsIso (AffineDirectImage.comparison j F)]

instance : IsIso ((hyperComparison K j q).app F) := by
  change IsIso ((derived K Y q).map ((mapNonnegativeIso (direct K j)).hom.app F) ≫
    (comparison K j q).app (AffineDirectImage.bounded F))
  have := comparison_isIso K j q F
  infer_instance

/-- The natural direct image comparison, as an isomorphism when the direct
image of this complex computes its derived image. -/
def hyperIso :
    DivisorialLog.hypercohomology (DivisorialLog.directComplex j F) q ≅
      DivisorialLog.hypercohomology F q :=
  asIso ((hyperComparison K j q).app F)

end
end BinomialPowerSums.VectorSheafImage
