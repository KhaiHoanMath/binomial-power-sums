import Mathlib.Algebra.Homology.HomotopyCategory.Shift
import Mathlib.Algebra.Homology.Embedding.Extend

/-! # Extending the signed degree shift of a nonnegative complex
Shifting a nonnegative complex to the right and inserting zero in degree
zero gives the ordinary cohomological shift after extension to all integers. -/
namespace BinomialPowerSums.UniversalExterior
open CategoryTheory Limits
open scoped ZeroObject
noncomputable section
set_option backward.isDefEq.respectTransparency false
private abbrev emb := ComplexShape.embeddingUpNat
section
variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] (F : CochainComplex C ℕ)

private def delayX : ℕ → C
  | 0 => 0
  | n+1 => F.X n

private def delayD : (n : ℕ) → delayX F n ⟶ delayX F (n+1)
  | 0 => 0
  | n+1 => -F.d n (n+1)

/-- The cochain complex shifted right by one in nonnegative degrees. -/
def degreeDelay : CochainComplex C ℕ :=
  CochainComplex.of (delayX F) (delayD F) (fun n => by
    cases n with
    | zero => exact zero_comp
    | succ i => simp only [delayD, Preadditive.neg_comp, Preadditive.comp_neg, neg_neg, HomologicalComplex.d_comp_d])

theorem degreeDelay_zero_d : (degreeDelay F).d 0 1 = 0 :=
  CochainComplex.of_d _ (delayD F) 0

theorem degreeDelay_succ_d (q : ℕ) :
    (degreeDelay F).d (q+1) (q+2) = -F.d q (q+1) :=
  CochainComplex.of_d _ (delayD F) (q+1)

end
section
variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] (F : CochainComplex C ℕ)

private theorem zero_neg (j : ℕ) :
    IsZero ((F.extend emb).X (Int.negSucc j)) :=
  F.isZero_extend_X emb _ (fun i => by change (i : ℤ) ≠ _; omega)

private theorem zero_shifted_neg (j : ℕ) :
    IsZero ((((degreeDelay F).extend emb)⟦(1 : ℤ)⟧).X (Int.negSucc j)) := by
  cases j with
  | zero =>
    change IsZero (((degreeDelay F).extend emb).X 0)
    exact (isZero_zero C).of_iso ((degreeDelay F).extendXIso emb (i := 0) rfl)
  | succ j => exact zero_neg (degreeDelay F) j

private def delayIsoAt : (i : ℤ) →
    (((degreeDelay F).extend emb)⟦(1 : ℤ)⟧).X i ≅ (F.extend emb).X i
  | .ofNat n => ((degreeDelay F).extendXIso emb (i := n+1) rfl) ≪≫
      (F.extendXIso emb (i := n) rfl).symm
  | .negSucc j => (zero_shifted_neg F j).iso (zero_neg F j)

private theorem delayIsoAt_succ (n : ℕ) :
    (delayIsoAt F (Int.ofNat n + 1)).hom =
      ((degreeDelay F).extendXIso emb (i := n+2) rfl).hom ≫
      (F.extendXIso emb (i := n+1) rfl).inv := rfl

/-- Shifting the extended kernel complex left recovers the relative complex. -/
def shiftDelayIso : (((degreeDelay F).extend emb)⟦(1 : ℤ)⟧) ≅ F.extend emb := by
  refine HomologicalComplex.Hom.isoOfComponents (delayIsoAt F) ?_
  intro i j hij
  change i + 1 = j at hij
  subst j
  cases i with
  | negSucc j => exact (zero_shifted_neg F j).eq_of_src _ _
  | ofNat n =>
    rw [delayIsoAt_succ, CochainComplex.shiftFunctor_obj_d', Int.negOnePow_one, Units.neg_smul, one_smul]
    erw [F.extend_d_eq emb (i := n) (j := n+1) rfl rfl,
      (degreeDelay F).extend_d_eq emb (i := n+1) (j := n+2) rfl rfl]
    simp only [delayIsoAt, Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id_assoc,
      Preadditive.neg_comp]
    rw [degreeDelay_succ_d]
    simp

end
end
end BinomialPowerSums.UniversalExterior
