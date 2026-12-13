import BinomialPowerSums.VectorSheafDirectImage
import BinomialPowerSums.VectorSheafBoundedCycles
import BinomialPowerSums.AffineHypercohomologyZero

/-! # Restriction of degree-zero hypercohomology

For sheaf complexes concentrated in nonnegative degrees on arbitrary
spaces, degree-zero classes have unique global cycle representatives.
Even the underived direct image of such a complex computes degree-zero
hypercohomology. These facts require no acyclicity of the individual
terms and no separatedness of the ambient scheme.
-/

namespace BinomialPowerSums.MiddleDescent
open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor
open DerivedOpenDirectImage VectorSheafScalars
noncomputable section
universe u
variable {K : Type u} [Field K] {X Y : TopCat.{u}}
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

private instance sections_preservesLimits : PreservesLimits (sections K X) :=
  inferInstanceAs (PreservesLimits (sheafToPresheaf _ (ModuleCat K) ⋙
    (evaluation _ _).obj (Opposite.op ⊤)))

private theorem preservesLowest (S : ShortComplex (Sh K X)) (hs : IsZero S.X₁) :
    (sections K X).PreservesLeftHomologyOf S where
  isPreservedBy h := ⟨inferInstance, preservesCokernel_zero' _ h.f' (hs.eq_of_src _ _)⟩

private theorem quasiIsoAt_zero_sections (V W : CochainComplex (Sh K X) ℤ)
    [V.IsStrictlyGE 0] [W.IsStrictlyGE 0] (f : V ⟶ W) (hf : QuasiIso f) :
    QuasiIsoAt (((sections K X).mapHomologicalComplex (.up ℤ)).map f) 0 := by
  let G := sections K X
  have hpres (A : CochainComplex (Sh K X) ℤ) [A.IsStrictlyGE 0] :
      G.PreservesLeftHomologyOf (A.sc 0) := by
    apply preservesLowest
    change IsZero (A.X ((ComplexShape.up ℤ).prev 0))
    rw [(ComplexShape.up ℤ).prev_eq' (show (ComplexShape.up ℤ).Rel (-1) 0 by decide)]
    exact A.isZero_of_isStrictlyGE 0 (-1)
  let := hpres V
  let := hpres W
  have hq : QuasiIsoAt f 0 := hf.quasiIsoAt 0
  rw [quasiIsoAt_iff] at hq ⊢
  exact ShortComplex.quasiIso_map_of_preservesLeftHomology G
    ((HomologicalComplex.shortComplexFunctor _ _ 0).map f)

/-- The ordinary-to-derived comparison in degree zero for any nonnegative complex. -/
theorem comparison_zero (F : CochainComplex.Plus (Sh K X)) [F.obj.IsStrictlyGE 0] :
    IsIso ((comparison K X 0).app F) := by
  obtain ⟨I,hI,i,hi⟩ := CochainComplex.Plus.exists_quasiIso_injective F 0
  let J := (InjectiveObject.ι _).mapCochainComplexPlus.obj I
  have : J.obj.IsStrictlyGE 0 := by
    change CochainComplex.IsStrictlyGE (((InjectiveObject.ι _).mapHomologicalComplex (.up ℤ)).obj I.obj) 0
    rw [CochainComplex.isStrictlyGE_mapHomologicalComplex_obj_iff]
    exact hI
  have h (n : ℤ) : Injective (J.obj.X n) := (I.obj.X n).property
  have hJ := comparison_isIso K X 0 J
  have hd : IsIso ((derived K X 0).map i) := derived_inverts K X 0 i hi
  have ho : IsIso ((ordinary K X 0).map i) :=
    (quasiIsoAt_iff_isIso_homologyMap _ _).mp (quasiIsoAt_zero_sections F.obj J.obj i.hom hi)
  apply (isIso_comp_right_iff _ ((derived K X 0).map i)).mp
  rw [← (comparison K X 0).naturality i]
  exact inferInstanceAs (IsIso ((ordinary K X 0).map i ≫ (comparison K X 0).app J))

private theorem image_zero (j : X ⟶ Y) (F : CochainComplex.Plus (Sh K X))
    [F.obj.IsStrictlyGE 0] : IsIso ((VectorSheafImage.comparison K j 0).app F) := by
  let G := (direct K j).mapCochainComplexPlus.obj F
  have : G.obj.IsStrictlyGE 0 := by
    change CochainComplex.IsStrictlyGE (((direct K j).mapHomologicalComplex (.up ℤ)).obj F.obj) 0
    infer_instance
  have := comparison_zero G
  apply (isIso_comp_left_iff ((comparison K Y 0).app G) _).mp
  apply (isIso_comp_left_iff ((VectorSheafImage.onOrdinary K j 0).hom.app F) _).mp
  exact (congrArg IsIso (NatTrans.congr_app
    (VectorSheafImage.comparison_fac K j 0) F)).mpr (comparison_zero F)

/-- Degree-zero hypercohomology commutes with termwise direct image. -/
theorem hyperComparison_zero (j : X ⟶ Y) (F : CochainComplex (Sh K X) ℕ) :
    IsIso ((VectorSheafImage.hyperComparison K j 0).app F) := by
  let B := (extendNonnegative (Sh K X)).obj F
  have : B.obj.IsStrictlyGE 0 :=
    inferInstanceAs (CochainComplex.IsStrictlyGE (F.extend ComplexShape.embeddingUpNat) 0)
  have := image_zero j B
  change IsIso ((derived K Y 0).map ((mapNonnegativeIso (direct K j)).hom.app F) ≫
    (VectorSheafImage.comparison K j 0).app B)
  infer_instance

private abbrev B (F : CochainComplex (Sh K X) ℕ) := (extendNonnegative (Sh K X)).obj F

private def classZero (F : CochainComplex (Sh K X) ℕ) :
    (sectionsZ (B F)).cycles 0 ≅ (hyperFunctor K X 0).obj F := by
  have : (B F).obj.IsStrictlyGE 0 :=
    inferInstanceAs (CochainComplex.IsStrictlyGE (F.extend ComplexShape.embeddingUpNat) 0)
  have hπ : IsIso ((sectionsZ (B F)).homologyπ 0) := by
    apply (sectionsZ (B F)).isIso_homologyπ (-1) 0
      ((ComplexShape.up ℤ).prev_eq' (show (ComplexShape.up ℤ).Rel (-1) 0 by decide))
    exact ((sections K X).map_isZero ((B F).obj.isZero_of_isStrictlyGE 0 (-1))).eq_of_src _ _
  have := comparison_zero (B F)
  have : IsIso (classZ (B F) 0) := by unfold classZ; infer_instance
  exact asIso (classZ (B F) 0)

/-- The section of the degree-zero term representing a cohomology class. -/
def value (F : CochainComplex (Sh K X) ℕ) :
    (hyperFunctor K X 0).obj F ⟶ (sections K X).obj (F.X 0) :=
  (classZero F).inv ≫ (sectionsZ (B F)).iCycles 0 ≫
    (sections K X).map (F.extendXIso ComplexShape.embeddingUpNat (i := 0) rfl).hom

theorem value_injective (F : CochainComplex (Sh K X) ℕ) : Function.Injective (value F) :=
  (ModuleCat.mono_iff_injective _).mp (by unfold value; infer_instance)

private theorem class_natural {A C : CochainComplex.Plus (Sh K X)} (f : A ⟶ C) :
    classZ A 0 ≫ (derived K X 0).map f =
      HomologicalComplex.cyclesMap (((sections K X).mapHomologicalComplex (.up ℤ)).map f.hom) 0 ≫
        classZ C 0 := by
  rw [classZ, classZ, Category.assoc, ← (comparison K X 0).naturality, ← Category.assoc]
  exact congrArg (· ≫ (comparison K X 0).app C)
    (HomologicalComplex.homologyπ_naturality _ _)

theorem value_natural {F G : CochainComplex (Sh K X) ℕ} (f : F ⟶ G) :
    (hyperFunctor K X 0).map f ≫ value G = value F ≫ (sections K X).map (f.f 0) := by
  let m := (extendNonnegative (Sh K X)).map f
  let u := ((sections K X).mapHomologicalComplex (.up ℤ)).map m.hom
  have hn : (classZero F).hom ≫ (hyperFunctor K X 0).map f =
      HomologicalComplex.cyclesMap u 0 ≫ (classZero G).hom :=
    class_natural m
  apply (cancel_epi (classZero F).hom).mp
  unfold value
  rw [← Category.assoc, hn]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  erw [← Category.assoc, HomologicalComplex.cyclesMap_i, Category.assoc]
  apply congrArg ((sectionsZ (B F)).iCycles 0 ≫ ·)
  change (sections K X).map ((HomologicalComplex.extendMap f ComplexShape.embeddingUpNat).f
      (ComplexShape.embeddingUpNat.f 0)) ≫ _ = _ ≫ _
  erw [HomologicalComplex.extendMap_f _ _ (i := 0) rfl, ← Functor.map_comp,
    Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id, Functor.map_comp]

end
end BinomialPowerSums.MiddleDescent
