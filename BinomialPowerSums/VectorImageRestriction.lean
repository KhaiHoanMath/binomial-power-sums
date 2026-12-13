import BinomialPowerSums.VectorSheafDirectImage

/-! # Direct image comparison and restriction of scalars

The comparison for hypercohomology of a direct image commutes
with scalar restriction. It is enough to check this on injective
resolutions, where both comparisons are fixed by their action on ordinary
sections. This lets us use acyclicity established over the function field
in the exact sequence of complexes over the constant field.
-/

namespace BinomialPowerSums.VectorSheafImage
noncomputable section
open CategoryTheory CategoryTheory.Functor DerivedOpenDirectImage UniversalExterior VectorSheafScalars
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
set_option maxRecDepth 4000
universe u

private theorem test_injectives {C D : Type*} [Category* C] [Abelian C] [EnoughInjectives C]
    [Category* D] {F G : CochainComplex.Plus C ⥤ D}
    (f g : F ⟶ G) (hG : (CochainComplex.Plus.quasiIso C).IsInvertedBy G)
    (h : ∀ I, f.app ((InjectiveObject.ι C).mapCochainComplexPlus.obj I) =
      g.app ((InjectiveObject.ι C).mapCochainComplexPlus.obj I)) : f = g := by
  apply NatTrans.ext
  funext A
  obtain ⟨n, hn⟩ := A.property
  obtain ⟨I, _, i, hi⟩ := CochainComplex.Plus.exists_quasiIso_injective A n
  have := hG i hi
  apply (cancel_mono (G.map i)).mp
  rw [← f.naturality, ← g.naturality, h]

variable (k K : Type u) [Field k] [Field K] [Algebra k K] {X Y : TopCat.{u}} (j : X ⟶ Y)
  (q : ℤ)
private abbrev J := (direct K j).mapCochainComplexPlus
private abbrev R (T : TopCat.{u}) := (restrictVectorSheaves.{u,u} k K T).mapCochainComplexPlus
private abbrev res := ModuleCat.restrictScalars.{u} (algebraMap k K)
private abbrev src := J K j ⋙ derived K Y q ⋙ res k K
private abbrev tgt := derived K X q ⋙ res k K


private def leftPath : src k K j q ⟶ tgt k K (X:=X) q :=
  whiskerRight (comparison K j q) (res k K)

private def rightPath : src k K j q ⟶ tgt k K (X:=X) q :=
  whiskerLeft (J K j) (derivedRestriction k K Y q).hom ≫
    whiskerLeft (R k K X) (comparison k j q) ≫ (derivedRestriction k K X q).inv

private theorem ordinaryComparison (K : Type u) [Field K] (A : CochainComplex.Plus (Sh K X)) :
    (VectorSheafScalars.comparison K Y q).app ((J K j).obj A) ≫ (comparison K j q).app A =
      (VectorSheafScalars.comparison K X q).app A := by
  have h := NatTrans.congr_app (comparison_fac K j q) A
  change 𝟙 _ ≫ _ = _ at h
  rwa [Category.id_comp] at h

private theorem scalarComparison (T : TopCat.{u}) (A : CochainComplex.Plus (Sh K T)) :
    (res k K).map ((VectorSheafScalars.comparison K T q).app A) ≫
      (derivedRestriction k K T q).hom.app A =
      (ordinaryRestriction k K T q).hom.app A ≫
        (VectorSheafScalars.comparison k T q).app ((R k K T).obj A) :=
  NatTrans.congr_app (derivedRestriction_fac k K T q) A


private theorem comparison_paths : leftPath k K j q = rightPath k K j q := by
  apply test_injectives
  · intro A B f hf
    have := derived_inverts K X q f hf
    exact (res k K).map_isIso ((derived K X q).map f)
  intro I
  let A := (InjectiveObject.ι (Sh K X)).mapCochainComplexPlus.obj I
  let : (direct K j).PreservesInjectiveObjects := direct_injectives K j
  have (n : ℤ) : Injective (((J K j).obj A).obj.X n) :=
    (direct K j).injective_obj_of_injective (I.obj.X n).property
  have := VectorSheafScalars.comparison_isIso K Y q ((J K j).obj A)
  change (res k K).map ((comparison K j q).app A) =
    (derivedRestriction k K Y q).hom.app ((J K j).obj A) ≫
    (comparison k j q).app ((R k K X).obj A) ≫ (derivedRestriction k K X q).inv.app A
  apply (cancel_epi ((res k K).map
    ((VectorSheafScalars.comparison K Y q).app ((J K j).obj A)))).mp
  rw [← Functor.map_comp, ordinaryComparison, ← Category.assoc, scalarComparison, Category.assoc]
  change (res k K).map ((VectorSheafScalars.comparison K X q).app A) =
    (ordinaryRestriction k K X q).hom.app A ≫
    (VectorSheafScalars.comparison k Y q).app ((J k j).obj ((R k K X).obj A)) ≫
    (comparison k j q).app ((R k K X).obj A) ≫ (derivedRestriction k K X q).inv.app A
  rw [← Category.assoc _ ((comparison k j q).app _), ordinaryComparison, ← Category.assoc,
    ← scalarComparison, Category.assoc, Iso.hom_inv_id_app]
  exact (Category.comp_id _).symm

/-- Direct image comparison commutes with scalar restriction. -/
theorem comparison_restrict (A : CochainComplex.Plus (Sh K X)) :
    (res k K).map ((comparison K j q).app A) ≫ (derivedRestriction k K X q).hom.app A =
      (derivedRestriction k K Y q).hom.app ((J K j).obj A) ≫
        (comparison k j q).app ((R k K X).obj A) := by
  change (leftPath k K j q).app A ≫ _ = _
  rw [comparison_paths]
  simp only [rightPath, NatTrans.comp_app, whiskerLeft_app, Category.assoc,
    Iso.inv_hom_id_app, Category.comp_id]


/-- Acyclicity over K suffices to invert the comparison after passing
to a smaller field. -/
theorem hyperComparison_isIso_restrict (F : CochainComplex (Sh K X) ℕ)
    [IsIso (AffineDirectImage.comparison j F)] :
    IsIso ((hyperComparison k j q).app
      (((restrictVectorSheaves.{u,u} k K X).mapHomologicalComplex (.up ℕ)).obj F)) := by
  let A := AffineDirectImage.bounded F
  have h₁ : IsIso ((comparison K j q).app A) := comparison_isIso K j q F
  have h₂ : IsIso ((comparison k j q).app ((R k K X).obj A)) := by
    apply (isIso_comp_left_iff ((derivedRestriction k K Y q).hom.app ((J K j).obj A)) _).mp
    rw [← comparison_restrict]
    infer_instance
  let B := ((restrictVectorSheaves.{u,u} k K X).mapHomologicalComplex (.up ℕ)).obj F
  have h₃ : IsIso ((comparison k j q).app (AffineDirectImage.bounded B)) :=
    (NatTrans.isIso_app_iff_of_iso (comparison k j q)
      ((mapNonnegativeIso (restrictVectorSheaves.{u,u} k K X)).app F)).mpr h₂
  change IsIso ((derived k Y q).map ((mapNonnegativeIso (direct k j)).hom.app B) ≫
    (comparison k j q).app (AffineDirectImage.bounded B))
  infer_instance

end
end BinomialPowerSums.VectorSheafImage
