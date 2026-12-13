import BinomialPowerSums.MiddleDescentDegrees
import BinomialPowerSums.CurveClassBoundaries

/-! # Degree-one classes under restriction to an affine open

Given a global one-form on a curve, its restriction class is computed
by its regular affine representative. Conversely, vanishing of such a
class on the affine scheme gives a primitive on the whole chart.
-/

namespace BinomialPowerSums.MiddleDescent.Classes
open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor
open DerivedOpenDirectImage VectorSheafScalars AffineRegular AlgebraicGeometry Opposite
noncomputable section
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
set_option maxRecDepth 5000
variable {k A : Type} [Field k] [CommRing A]
private abbrev T (A : Type) [CommRing A] := PrimeSpectrum.Top A
private abbrev emb := ComplexShape.embeddingUpNat
private abbrev B {X : TopCat.{0}} (C : CochainComplex (Sh k X) ℕ) :=
  (extendNonnegative (Sh k X)).obj C

private theorem mono_one (C : CochainComplex (Sh k (T A)) ℕ) :
    Mono (comparisonOnCohomology C 1) := by
  have : (B C).obj.IsStrictlyGE 0 :=
    inferInstanceAs (CochainComplex.IsStrictlyGE (C.extend emb) 0)
  have h := OpenHypercohomology.mono_comparison_one (B C) ⊤
  unfold OpenHypercohomology.comparison at h
  exact (mono_comp_iff_of_isIso _ _).mp h

theorem exact_of_class_zero (C : CochainComplex (Sh k (T A)) ℕ)
    (v : (globalComplex C).cycles 1) (hv : cycleClassMap C 1 v = 0) :
    ∃ b, (globalComplex C).d 0 1 b = (globalComplex C).iCycles 1 v := by
  let G := globalComplex C
  let p := (ordinarySectionsCohomologyIso C 1).inv ≫ comparisonOnCohomology C 1
  have := mono_one C
  have hp : Mono p := by unfold p; infer_instance
  have hz : G.homologyπ 1 v = 0 :=
    (map_eq_zero_iff _ ((ModuleCat.mono_iff_injective p).mp hp)).mp hv
  let S := ShortComplex.mk (G.toCycles 0 1) (G.homologyπ 1) (G.toCycles_comp_homologyπ 0 1)
  have hs := ShortComplex.exact_of_g_is_cokernel S
    (G.homologyIsCokernel 0 1 ((ComplexShape.up ℕ).prev_eq' (by decide)))
  obtain ⟨b,hb⟩ := (ShortComplex.moduleCat_exact_iff S).mp hs v hz
  refine ⟨b,?_⟩
  rw [← hb]
  exact (ConcreteCategory.congr_hom (G.toCycles_i 0 1) b).symm

variable {X : TopCat.{0}} (j : T A ⟶ X) (C : CochainComplex (Sh k X) ℕ)
    (D : CochainComplex (Sh k (T A)) ℕ)
    (f : C ⟶ ((direct k j).mapHomologicalComplex (.up ℕ)).obj D)

private def up : (globalComplex D).cycles 1 ⟶ (sectionsZ (B D)).cycles 1 :=
  ((globalComplex D).extendCyclesIso emb (j := 1) rfl).inv ≫
    HomologicalComplex.cyclesMap (extendSectionsIso D).inv 1

private abbrev insertAt {Y : TopCat.{0}} (E : CochainComplex (Sh k Y) ℕ) :=
  (sections k Y).map (E.extendXIso emb (i := 1) rfl).inv

private theorem up_i :
    up D ≫ (sectionsZ (B D)).iCycles 1 = (globalComplex D).iCycles 1 ≫ insertAt D := by
  unfold up
  erw [Category.assoc, HomologicalComplex.cyclesMap_i,
    HomologicalComplex.extendCyclesIso_inv_iCycles_assoc]
  change (globalComplex D).iCycles 1 ≫ ((globalComplex D).extendXIso emb (i := 1) rfl).inv ≫
    ((globalComplex D).extendXIso emb (i := 1) rfl).hom ≫ insertAt D = _
  rw [Iso.inv_hom_id_assoc]

private theorem up_class :
    up D ≫ classZ (B D) 1 = cycleClassMap D 1 := by
  unfold up classZ
  erw [Category.assoc, ← HomologicalComplex.homologyπ_naturality_assoc,
    ← HomologicalComplex.homologyπ_extendHomologyIso_inv_assoc]
  simp only [cycleClassMap, ordinarySectionsCohomologyIso, Iso.trans_inv, Category.assoc, VectorSheafScalars.comparison,
    NatTrans.comp_app]
  rfl

private abbrev liftF := (extendNonnegative (Sh k X)).map f ≫
    (mapNonnegativeIso (direct k j)).hom.app D
private abbrev liftΓ := ((sections k X).mapHomologicalComplex (.up ℤ)).map (liftF j C D f).hom

private theorem lifted :
    insertAt C ≫ (liftΓ j C D f).f 1 = (sections k X).map (f.f 1) ≫ insertAt D := by
  let F := direct k j
  let E := (F.mapHomologicalComplex (.up ℕ)).obj D
  have he : (C.extendXIso emb (i := 1) rfl).inv ≫ (liftF j C D f).hom.f 1 =
      f.f 1 ≫ F.map (D.extendXIso emb (i := 1) rfl).inv := by
    change _ ≫ (HomologicalComplex.extendMap f emb).f (emb.f 1) ≫
      (E.extendXIso emb (i := 1) rfl).hom ≫ F.map (D.extendXIso emb (i := 1) rfl).inv = _
    rw [HomologicalComplex.extendMap_f f emb (i := 1) rfl]
    simp only [Category.assoc,Iso.inv_hom_id_assoc]
    erw [Iso.inv_hom_id_assoc]
  have h := congrArg (sections k X).map he
  rw [Functor.map_comp,Functor.map_comp] at h
  exact h

private theorem class_natural {P Q : CochainComplex.Plus (Sh k X)} (m : P ⟶ Q) :
    classZ P 1 ≫ (derived k X 1).map m =
      HomologicalComplex.cyclesMap (((sections k X).mapHomologicalComplex (.up ℤ)).map m.hom) 1 ≫
        classZ Q 1 := by
  rw [classZ, classZ, Category.assoc, ← (comparison k X 1).naturality, ← Category.assoc]
  exact congrArg (· ≫ (comparison k X 1).app Q)
    (HomologicalComplex.homologyπ_naturality _ _)

private theorem class_image :
    classZ (B C) 1 ≫ (hyperFunctor k X 1).map f ≫ (VectorSheafImage.hyperComparison k j 1).app D =
      HomologicalComplex.cyclesMap (liftΓ j C D f) 1 ≫ classZ (B D) 1 := by
  let J := (direct k j).mapCochainComplexPlus
  have he : (comparison k X 1).app (J.obj (B D)) ≫
      (VectorSheafImage.comparison k j 1).app (B D) = (comparison k (T A) 1).app (B D) := by
    have h := NatTrans.congr_app (VectorSheafImage.comparison_fac k j 1) (B D)
    exact (Category.id_comp _).symm.trans h
  change _ ≫ (derived k X 1).map ((extendNonnegative (Sh k X)).map f) ≫
      (derived k X 1).map ((mapNonnegativeIso (direct k j)).hom.app D) ≫
      (VectorSheafImage.comparison k j 1).app (B D) = _
  rw [← Functor.map_comp_assoc, ← Category.assoc, class_natural, Category.assoc]
  change _ ≫ classZ (J.obj (B D)) 1 ≫ _ = _
  unfold classZ
  erw [Category.assoc, he]
  rfl

/-- Restricting a global one-form on a scheme with vanishing two-forms
produces its affine class in the genuine derived hypercohomology. -/
theorem in_image (hz : IsZero (C.X 2))
    (w : (sections k X).obj (C.X 1)) (v : (globalComplex D).cycles 1)
    (hv : (f.f 1).hom.app (op ⊤) w = (globalComplex D).iCycles 1 v) :
    ∃ x, ((hyperFunctor k X 1).map f ≫ (VectorSheafImage.hyperComparison k j 1).app D) x =
      cycleClassMap D 1 v := by
  let G := sectionsZ (B C)
  have h₂ : IsZero (G.X 2) :=
    (sections k X).map_isZero (IsZero.of_iso hz (C.extendXIso emb (i := 2) rfl))
  let z := G.liftCycles (insertAt C) 2 ((ComplexShape.up ℤ).next_eq' (by decide))
    (h₂.eq_of_tgt _ _)
  have hi : z ≫ G.iCycles 1 = insertAt C := G.liftCycles_i _ _ _ _
  have hu : HomologicalComplex.cyclesMap (liftΓ j C D f) 1 (z w) = up D v := by
    apply (ModuleCat.mono_iff_injective ((sectionsZ (B D)).iCycles 1)).mp inferInstance
    change (z ≫ HomologicalComplex.cyclesMap (liftΓ j C D f) 1 ≫ (sectionsZ (B D)).iCycles 1) w =
      (up D ≫ (sectionsZ (B D)).iCycles 1) v
    erw [HomologicalComplex.cyclesMap_i, ← Category.assoc, hi, lifted, up_i]
    exact congrArg (insertAt D) hv
  refine ⟨classZ (B C) 1 (z w),?_⟩
  refine (ConcreteCategory.congr_hom (class_image j C D f) (z w)).trans ?_
  rw [← up_class]
  exact congrArg (classZ (B D) 1) hu

end
end BinomialPowerSums.MiddleDescent.Classes
