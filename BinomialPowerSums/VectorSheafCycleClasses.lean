import BinomialPowerSums.VectorSheafBoundedCycles
import BinomialPowerSums.VectorSheafHypercohomology
import BinomialPowerSums.AffineHypercohomologyMap

/-! # Global cycle classes and operators over a smaller field

On an affine scheme, a morphism on complexes obtained by restricting
the scalar field takes classes of global cycles to classes of their
images. The statement uses the actual comparison from ordinary sections
to derived sections, in all nonnegative degrees including zero.
-/

namespace BinomialPowerSums.VectorSheafScalars
open CategoryTheory AlgebraicGeometry AffineRegular UniversalExterior DerivedOpenDirectImage Opposite
noncomputable section
universe u
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
variable {K A : Type u} [Field K] [CommRing A] (C : CochainComplex (VectorSheaf K A) ℕ)
  (q : ℕ)

private abbrev emb := ComplexShape.embeddingUpNat

/-- Termwise global sections. -/
abbrev globalComplex := ((globalSectionsFunctor K A).mapHomologicalComplex (.up ℕ)).obj C

/-- The class map on cycles into the sheaf hypercohomology. -/
def cycleClassMap : (globalComplex C).cycles q ⟶ hypercohomology C q :=
  (globalComplex C).homologyπ q ≫ (ordinarySectionsCohomologyIso C q).inv ≫
    comparisonOnCohomology C q

private abbrev B := (extendNonnegative (VectorSheaf K A)).obj C

private def liftCycles : (globalComplex C).cycles q ⟶ (sectionsZ (B C)).cycles (q : ℤ) :=
  ((globalComplex C).extendCyclesIso emb (j := q) rfl).inv ≫
    HomologicalComplex.cyclesMap (extendSectionsIso C).inv (q : ℤ)

private abbrev embed := (globalSectionsFunctor K A).map (C.extendXIso emb (i := q) rfl).inv

private theorem liftCycles_i :
    liftCycles C q ≫ (sectionsZ (B C)).iCycles (q : ℤ) =
      (globalComplex C).iCycles q ≫ embed C q := by
  unfold liftCycles
  erw [Category.assoc, HomologicalComplex.cyclesMap_i,
    HomologicalComplex.extendCyclesIso_inv_iCycles_assoc]
  change (globalComplex C).iCycles q ≫ ((globalComplex C).extendXIso emb (i := q) rfl).inv ≫
    ((globalComplex C).extendXIso emb (i := q) rfl).hom ≫ embed C q = _
  rw [Iso.inv_hom_id_assoc]

private theorem liftCycles_classZ :
    liftCycles C q ≫ classZ (B C) (q : ℤ) = cycleClassMap C q := by
  unfold liftCycles classZ
  erw [Category.assoc, ← HomologicalComplex.homologyπ_naturality_assoc,
    ← HomologicalComplex.homologyπ_extendHomologyIso_inv_assoc]
  simp only [cycleClassMap, ordinarySectionsCohomologyIso, Iso.trans_inv, Category.assoc, comparison,
    NatTrans.comp_app]
  rfl

variable (k : Type u) [Field k] [Algebra k K]
private abbrev R := restrictVectorSheaves.{u,u} k K (PrimeSpectrum.Top A)
private abbrev res := ModuleCat.restrictScalars.{u} (algebraMap k K)

private abbrev RC := ((R (K := K) (A := A) k).mapHomologicalComplex (.up ℕ)).obj C
private abbrev eC := (mapNonnegativeIso (R (K := K) (A := A) k)).app C

variable (D : CochainComplex (VectorSheaf K A) ℕ) (φ : RC C k ⟶ RC D k)

private def liftMap :
    (R (K := K) (A := A) k).mapCochainComplexPlus.obj (B C) ⟶
      (R (K := K) (A := A) k).mapCochainComplexPlus.obj (B D) :=
  (eC C k).inv ≫ (extendNonnegative (VectorSheaf k A)).map φ ≫ (eC D k).hom

private theorem liftMap_f :
    (R (K := K) (A := A) k).map (C.extendXIso emb (i := q) rfl).inv ≫
      (liftMap C k D φ).hom.f (q : ℤ) =
    φ.f q ≫ (R (K := K) (A := A) k).map (D.extendXIso emb (i := q) rfl).inv := by
  let F := R (K := K) (A := A) k
  change F.map (C.extendXIso emb (i := q) rfl).inv ≫
    (F.map (C.extendXIso emb (i := q) rfl).hom ≫ ((RC C k).extendXIso emb (i := q) rfl).inv) ≫
      (HomologicalComplex.extendMap φ emb).f (emb.f q) ≫
        ((RC D k).extendXIso emb (i := q) rfl).hom ≫ F.map (D.extendXIso emb (i := q) rfl).inv = _
  rw [HomologicalComplex.extendMap_f φ emb (i := q) rfl]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, ← Functor.map_comp_assoc,
    Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.id_comp]
  rfl

private theorem liftMap_embed :
    (res (K := K) k).map (embed C q) ≫
      (globalSectionsFunctor k A).map ((liftMap C k D φ).hom.f (q : ℤ)) =
    (globalSectionsFunctor k A).map (φ.f q) ≫ (res (K := K) k).map (embed D q) := by
  have h := congrArg (globalSectionsFunctor k A).map (liftMap_f C q k D φ)
  rw [Functor.map_comp, Functor.map_comp] at h
  exact h

private theorem derived_liftMap (x : (globalComplex C).cycles q) (y : (globalComplex D).cycles q)
    (h : ((φ.f q).hom.app (op ⊤)) ((globalComplex C).iCycles q x) = (globalComplex D).iCycles q y) :
    (derived k (PrimeSpectrum.Top A) q).map (liftMap C k D φ)
        ((derivedRestriction k K (PrimeSpectrum.Top A) q).hom.app (B C) (cycleClassMap C q x)) =
      (derivedRestriction k K (PrimeSpectrum.Top A) q).hom.app (B D) (cycleClassMap D q y) := by
  rw [← liftCycles_classZ, ← liftCycles_classZ]
  apply derivedRestriction_classZ (B C) q k (B D) (liftMap C k D φ) (liftCycles C q x) (liftCycles D q y)
  change (globalSectionsFunctor k A).map ((liftMap C k D φ).hom.f (q : ℤ))
    ((liftCycles C q ≫ (sectionsZ (B C)).iCycles (q : ℤ)) x) =
      (liftCycles D q ≫ (sectionsZ (B D)).iCycles (q : ℤ)) y
  rw [liftCycles_i, liftCycles_i]
  change ((res (K := K) k).map (embed C q) ≫
      (globalSectionsFunctor k A).map ((liftMap C k D φ).hom.f (q : ℤ)))
      ((globalComplex C).iCycles q x) = embed D q ((globalComplex D).iCycles q y)
  rw [liftMap_embed]
  exact congrArg (fun z => embed D q z) h

/-- Evaluation of a k-linear morphism on K-classes represented by
global cycles. The morphism need not be K-linear. -/
theorem restrictHyperIso_cycleClassMap (k : Type u) [Field k] [Algebra k K]
    (C D : CochainComplex (VectorSheaf K A) ℕ) (q : ℕ) (φ : RC C k ⟶ RC D k)
    (x : (globalComplex C).cycles q) (y : (globalComplex D).cycles q)
    (h : ((φ.f q).hom.app (op ⊤)) ((globalComplex C).iCycles q x) = (globalComplex D).iCycles q y) :
    (hyperFunctor k (PrimeSpectrum.Top A) q).map φ
        ((restrictHyperIso k K (PrimeSpectrum.Top A) q C).hom (cycleClassMap C q x)) =
      (restrictHyperIso k K (PrimeSpectrum.Top A) q D).hom (cycleClassMap D q y) := by
  let H := derived k (PrimeSpectrum.Top A) q
  let e := derivedRestriction k K (PrimeSpectrum.Top A) q
  have hi : H.map (liftMap C k D φ) ≫ H.map (eC D k).inv =
      H.map (eC C k).inv ≫ H.map ((extendNonnegative (VectorSheaf k A)).map φ) := by
    rw [← H.map_comp, ← H.map_comp, liftMap, Category.assoc, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  change (H.map (eC C k).inv ≫ H.map ((extendNonnegative (VectorSheaf k A)).map φ))
    (e.hom.app (B C) (cycleClassMap C q x)) =
    H.map (eC D k).inv (e.hom.app (B D) (cycleClassMap D q y))
  rw [← hi]
  exact congrArg (fun z => H.map (eC D k).inv z) (derived_liftMap C q k D φ x y h)

end
end BinomialPowerSums.VectorSheafScalars
