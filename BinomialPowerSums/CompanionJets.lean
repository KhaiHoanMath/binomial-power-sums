import Mathlib.FieldTheory.FinTrdeg
import Mathlib.RingTheory.Derivation.MapCoeffs
import Mathlib.Tactic.Ring

/-! # Initial derivatives as a transcendence basis

The differential-algebra step of the argument in §12 works even when the
field of coefficients is not constant.  The derivatives of the coefficients
of a minimal polynomial can lie in a larger field than the coefficients
themselves.  This is why the lemma on separability uses two intermediate
fields.
-/

namespace BinomialPowerSums.CompanionJets

open Polynomial Set Cardinal
open scoped IntermediateField.algebraAdjoinAdjoin

noncomputable section

variable {K : Type*} {L : Type*} [Field K] [Field L] [Algebra K L]
  (D : Derivation ℤ L L)

private theorem deriv_aeval_sub_mem {A B : IntermediateField K L}
    (hd : ∀ a ∈ A, D a ∈ B) {x : L} (hx : x ∈ B) (p : A[X]) :
    D (aeval x p) - aeval x (derivative p) * D x ∈ B := by
  induction p using Polynomial.induction_on with
  | C a =>
    rw [aeval_C, derivative_C, map_zero, zero_mul, sub_zero]
    exact hd a a.property
  | add p q hp hq =>
    rw [map_add, map_add, map_add, map_add, add_mul, add_sub_add_comm]
    exact B.add_mem hp hq
  | monomial n a ih =>
    rw [pow_succ, ← mul_assoc, derivative_mul, derivative_X, mul_one,
      map_add, map_mul (aeval x) _ X, map_mul (aeval x) _ X, aeval_X, D.leibniz, smul_eq_mul, smul_eq_mul]
    convert B.mul_mem hx ih using 1
    ring

/-- Separability puts the next derivative in the enlarged field. It suffices
that the enlarged field contain the derivatives of the coefficients. -/
theorem deriv_mem_of_isAlgebraic [CharZero L] {A B : IntermediateField K L} (hle : A ≤ B)
    (hd : ∀ a ∈ A, D a ∈ B) {x : L} (hx : x ∈ B) (ha : IsAlgebraic A x) : D x ∈ B := by
  let p := minpoly A x
  have h0 : aeval x p = 0 := minpoly.aeval A x
  have hne : aeval x (derivative p) ≠ 0 :=
    (minpoly.irreducible ha.isIntegral).separable.aeval_derivative_ne_zero h0
  have hmem (q : A[X]) : aeval x q ∈ B := by
    induction q using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add]; exact B.add_mem hp hq
    | monomial n a =>
      rw [aeval_monomial]
      exact B.mul_mem (hle a.property) (pow_mem hx n)
  have hh := deriv_aeval_sub_mem D hd hx p
  rw [h0, map_zero, zero_sub] at hh
  simpa only [neg_neg, ← mul_assoc, inv_mul_cancel₀ hne, one_mul] using
    B.mul_mem (B.inv_mem (hmem (derivative p))) (B.neg_mem hh)

variable (K) in
/-- Stability of the coefficient field under the ambient derivation. -/
def StableBase : Prop := ∀ a : K, ∃ b : K, D (algebraMap K L a) = algebraMap K L b

/-- To control derivatives on a generated field it suffices to control
the generators and the coefficient field. -/
theorem deriv_adjoin_mem {s : Set L} {B : IntermediateField K L}
    (hK : StableBase K D) (hle : IntermediateField.adjoin K s ≤ B)
    (hs : ∀ a ∈ s, D a ∈ B) {x : L} (hx : x ∈ IntermediateField.adjoin K s) : D x ∈ B := by
  induction hx using IntermediateField.adjoin_induction with
  | mem a ha => exact hs a ha
  | algebraMap a => obtain ⟨b, hb⟩ := hK a; rw [hb]; exact B.algebraMap_mem b
  | add a b _ _ ha hb => rw [map_add]; exact B.add_mem ha hb
  | inv a h ha =>
    rw [D.leibniz_inv, smul_eq_mul]
    exact B.mul_mem (B.neg_mem (pow_mem (B.inv_mem (hle h)) 2)) ha
  | mul a b h h' ha hb =>
    rw [D.leibniz, smul_eq_mul, smul_eq_mul]
    exact B.add_mem (B.mul_mem (hle h) hb) (B.mul_mem (hle h') ha)

variable {y : ℕ → L}

/-- If the derivative of order `n` is algebraic over the preceding ones,
the first `n+1` jets already generate the field of all derivatives. -/
theorem adjoin_jets_eq_of_isAlgebraic [CharZero L] (hK : StableBase K D)
    (hy : ∀ i, D (y i) = y (i + 1)) {n : ℕ}
    (ha : IsAlgebraic (Algebra.adjoin K (y '' Iio n)) (y n)) :
    IntermediateField.adjoin K (range y) = IntermediateField.adjoin K (y '' Iio (n+1)) := by
  let A := IntermediateField.adjoin K (y '' Iio n)
  let B := IntermediateField.adjoin K (y '' Iio (n+1))
  have hle : A ≤ B := IntermediateField.adjoin.mono K _ _
    (image_mono (Iio_subset_Iio (Nat.le_succ n)))
  have hmem (i : ℕ) (hi : i ≤ n) : y i ∈ B :=
    IntermediateField.subset_adjoin _ _ ⟨i, Nat.lt_succ_of_le hi, rfl⟩
  have hd : ∀ a ∈ A, D a ∈ B := by
    intro a h
    exact deriv_adjoin_mem D hK hle (by
      rintro _ ⟨i, hi, rfl⟩
      rw [hy]
      exact hmem (i + 1) hi) h
  have hna : IsAlgebraic A (y n) := ha.extendScalars
    (FaithfulSMul.algebraMap_injective _ (IntermediateField.adjoin K (y '' Iio n)))
  have hlast := deriv_mem_of_isAlgebraic D hle hd (hmem n le_rfl) hna
  have hB : ∀ a ∈ B, D a ∈ B := by
    intro a h
    refine deriv_adjoin_mem D hK (le_refl B) ?_ h
    rintro _ ⟨i, hi, rfl⟩
    rcases (Nat.le_of_lt_succ hi).eq_or_lt with rfl | hil
    · exact hlast
    · rw [hy]
      exact hmem _ hil
  refine le_antisymm (IntermediateField.adjoin_le_iff.mpr ?_)
    (IntermediateField.adjoin.mono K _ _ (image_subset_range _ _))
  rintro _ ⟨i, rfl⟩
  change y i ∈ B
  induction i with
  | zero => exact hmem 0 (Nat.zero_le n)
  | succ i ih => rw [← hy]; exact hB _ ih

/-- An algebraic relation at derivative order `n` bounds the transcendence
degree of the entire differential field. -/
theorem trdeg_le_of_isAlgebraic_jet [CharZero L] (hK : StableBase K D)
    (hy : ∀ i, D (y i) = y (i + 1))
    (hgen : IntermediateField.adjoin K (range y) = ⊤) {n : ℕ}
    (ha : IsAlgebraic (Algebra.adjoin K (y '' Iio n)) (y n)) :
    Algebra.trdeg K L ≤ n := by
  let R := Algebra.adjoin K (y '' Iio n)
  rw [adjoin_jets_eq_of_isAlgebraic D hK hy ha] at hgen
  have hAlg : Algebra.IsAlgebraic R L := by
    constructor
    intro x
    have hx : x ∈ IntermediateField.adjoin K (y '' Iio (n+1)) := by
      rw [hgen]; exact IntermediateField.mem_top
    induction hx using IntermediateField.adjoin_induction with
    | mem a h =>
      obtain ⟨i, hi, rfl⟩ := h
      rcases (Nat.le_of_lt_succ hi).eq_or_lt with rfl | hi'
      · exact ha
      · exact isAlgebraic_algebraMap (A := L)
          (⟨_, Algebra.subset_adjoin ⟨i, hi', rfl⟩⟩ : R)
    | algebraMap a => exact isAlgebraic_algebraMap (A := L) (⟨_, R.algebraMap_mem a⟩ : R)
    | add _ _ _ _ ha hb => exact ha.add hb
    | inv _ _ ha => exact ha.inv
    | mul _ _ _ _ ha hb => exact ha.mul hb
  refine (Algebra.IsAlgebraic.trdeg_le_cardinalMk K (y '' Iio n)).trans ?_
  have hr : y '' Iio n = range (fun i : Fin n ↦ y i) := by
    ext a
    exact ⟨fun ⟨i, hi, ha⟩ ↦ ⟨⟨i, hi⟩, ha⟩, fun ⟨i, ha⟩ ↦ ⟨i, i.isLt, ha⟩⟩
  rw [hr]
  simpa only [lift_uzero, lift_mk_fin] using mk_range_le_lift (f := fun i : Fin n ↦ y i)

/-- The first `s` derivatives (starting at order zero) form a transcendence
basis whenever adjoining all derivatives has transcendence degree `s`.
In §12 the coefficient field contains all the previously adjoined jets. -/
theorem initial_derivatives_basis [CharZero L] (hK : StableBase K D)
    (hy : ∀ i, D (y i) = y (i + 1))
    (hgen : IntermediateField.adjoin K (range y) = ⊤)
    (s : ℕ) (hs : Algebra.trdeg K L = s) :
    IsTranscendenceBasis K (fun i : Fin s ↦ y i) := by
  have hind (n : ℕ) (hn : n ≤ s) : AlgebraicIndepOn K y (Iio n) := by
    induction n with
    | zero =>
      rw [show Iio (0 : ℕ) = ∅ by ext; simp]
      exact algebraicIndependent_empty_type_iff.mpr (algebraMap K L).injective
    | succ n ih =>
      rw [show Iio (n+1) = insert n (Iio n) by ext a; simp]
      apply (ih (Nat.le_of_succ_le hn)).insert
      intro ha
      have hle := trdeg_le_of_isAlgebraic_jet D hK hy hgen ha
      rw [hs] at hle
      exact (not_lt_of_ge hle) (Nat.cast_lt.mpr hn)
  have hi : AlgebraicIndependent K (fun i : Fin s ↦ y i) :=
    (hind s le_rfl).comp (fun i : Fin s ↦ (⟨i, i.isLt⟩ : Iio s))
      (fun _ _ h ↦ Fin.ext (congrArg Subtype.val h))
  exact hi.isTranscendenceBasis_of_lift_trdeg_le_of_finite (by simp [hs])

end
end BinomialPowerSums.CompanionJets
