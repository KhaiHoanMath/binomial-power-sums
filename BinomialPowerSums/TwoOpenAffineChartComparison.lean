import BinomialPowerSums.TwoOpenCechModel
import BinomialPowerSums.AffineDirectImageCharts

/-! # Derived evaluation on the image of an affine chart

On an affine chart one can check the Čech comparison entirely on the
restrictions of the individual sheaves to its principal opens.
-/

namespace BinomialPowerSums.OpenHypercohomology
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open AffineRegular AffineCechLifting

noncomputable section
universe u
variable {K : Type u} [Field K] {X : TopCat.{u}}
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false

/-- For a nonnegative complex, a class adapted to evaluation on an open
suffices to identify ordinary sections and derived sections there. -/
theorem isIso_sectionLocalization_of_adapted (F : CochainComplex (Sheaves K X) ℕ) (U : Opens X)
    {P : Sheaves K X → Prop} (H : AdaptedClass (sections K U) P) (hF : ∀ n, P (F.X n)) :
    IsIso (sectionLocalizationComparison (AffineDirectImage.bounded F) U) := by
  let V := AffineDirectImage.bounded F
  obtain ⟨I,hI,i,hi⟩ := CochainComplex.Plus.exists_quasiIso_injective (C := Sheaves K X) V 0
  let W := (InjectiveObject.ι _).mapCochainComplexPlus.obj I
  have : W.obj.IsStrictlyGE 0 := by
    change CochainComplex.IsStrictlyGE (((InjectiveObject.ι _).mapHomologicalComplex (.up ℤ)).obj I.obj) 0
    rw [CochainComplex.isStrictlyGE_mapHomologicalComplex_obj_iff]
    exact hI
  have hv (q : ℤ) : P (V.obj.X q) := by
    cases q with
    | ofNat n => exact H.ofIso (F.extendXIso ComplexShape.embeddingUpNat (i := n) rfl).symm (hF n)
    | negSucc n => exact H.injectives _ (V.obj.isZero_of_isStrictlyGE 0 _ (by omega)).injective
  have hw (q : ℤ) : P (W.obj.X q) := H.injectives _ (I.obj.X q).2
  let : PreservesFiniteLimits (sections K U) := inferInstanceAs (PreservesFiniteLimits
    (sheafToPresheaf (Opens.grothendieckTopology X) (ModuleCat.{u} K) ⋙
      (evaluation _ _).obj (op U)))
  have hisec : QuasiIso (sectionMap i U) :=
    H.quasiIso_map (V := V.obj) (W := W.obj) i.hom hi hv hw
  have : IsIso (DerivedCategory.Q.map (sectionMap i U)) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr hisec
  let m := DerivedCategory.Plus.Qh.map ((HomotopyCategory.Plus.quotient _).map i)
  have : IsIso m := by
    apply Localization.inverts DerivedCategory.Plus.Qh (HomotopyCategory.Plus.quasiIso _)
    exact (HomotopyCategory.quotient_map_mem_quasiIso_iff i.hom).mpr hi
  have : IsIso (derivedSectionMap i U) :=
    (DerivedCategory.Plus.ι (C := ModuleCat K)).map_isIso ((sections K U).rightDerivedFunctorPlus.map m)
  have : IsIso (sectionLocalizationComparison W U) := by
    change IsIso ((DerivedCategory.quotientCompQhIso _).inv.app _ ≫
      (DerivedCategory.Plus.ι (C := ModuleCat K)).map ((sections K U).rightDerivedFunctorPlusUnit.app
        ((HomotopyCategory.Plus.quotient _).obj ((InjectiveObject.ι _).mapCochainComplexPlus.obj I))))
    infer_instance
  change IsIso (sectionLocalizationComparison V U)
  apply (isIso_comp_right_iff _ (derivedSectionMap i U)).mp
  rw [← sectionLocalization_naturality]
  exact inferInstanceAs (IsIso (DerivedCategory.Q.map (sectionMap i U) ≫ sectionLocalizationComparison W U))

/-- Evaluation on the actual image of an open affine chart computes
derived evaluation if the restricted terms are principal-cover acyclic. -/
theorem isIso_sectionLocalization_on_affine_chart {A : Type u} [CommRing A]
    (k : PrimeSpectrum.Top A ⟶ X) (hk : Topology.IsOpenEmbedding k)
    (F : CochainComplex (Sheaves K X) ℕ) (hF : ∀ n, AffineDirectImage.AcyclicOnChart k hk (F.X n)) :
    IsIso (sectionLocalizationComparison (AffineDirectImage.bounded F) (hk.functor.obj ⊤)) :=
  isIso_sectionLocalization_of_adapted F _ (AffineDirectImage.affineChart_adapted k hk) hF

end
end BinomialPowerSums.OpenHypercohomology
