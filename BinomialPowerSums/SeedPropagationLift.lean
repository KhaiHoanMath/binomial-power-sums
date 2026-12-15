import BinomialPowerSums.SeedPropagationLine
import Mathlib.Data.Matrix.Basic

/-!
# Passing the normal grading to the action on minors

A connection on row relations induces a connection on all maximal minors
of a matrix of relations. We keep ordered tuples of columns, including
repetitions, so that the induced coefficient matrices are ordinary sums
of one-factor actions. Normality and the weight restrictions are preserved.
-/

namespace BinomialPowerSums.SeedPropagation

open Function Matrix Finset
noncomputable section

variable {ι J K : Type*} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J] [Field K]

def slot (j : J) (M : Matrix ι ι K) : Matrix (J → ι) (J → ι) K :=
  Matrix.of fun a b => if update a j (b j) = b then M (a j) (b j) else 0

theorem slot_apply (j : J) (M : Matrix ι ι K) (v : (J → ι) → K) (a : J → ι) :
    (slot j M *ᵥ v) a = ∑ k, M (a j) k * v (update a j k) := by
  have he (b : J → ι) :
      slot j M a b = ∑ k, if update a j k = b then M (a j) k else 0 := by
    rw [sum_eq_single (b j)]
    · simp only [slot, Matrix.of_apply]
    · intro k _ hk
      exact if_neg (fun he => hk (by simpa using congrFun he j))
    · exact fun h => (h (mem_univ _)).elim
  simp only [Matrix.mulVec, dotProduct, he, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp [ite_mul]

omit [Fintype ι] in
theorem slot_transpose (j : J) (M : Matrix ι ι K) : (slot j M)ᵀ = slot j Mᵀ := by
  ext a b
  have he : update b j (a j) = a ↔ update a j (b j) = b := by
    constructor
    · intro h
      conv_lhs => arg 1; rw [← h]
      simp
    · intro h
      conv_lhs => arg 1; rw [← h]
      simp
  simp only [slot, Matrix.transpose_apply, Matrix.of_apply, he]

theorem slot_mul (j : J) (M N : Matrix ι ι K) :
    slot j M * slot j N = slot j (M*N) := by
  apply Matrix.mulVec_injective
  funext v a
  rw [← mulVec_mulVec, slot_apply, slot_apply]
  simp only [slot_apply, update_self, update_idem, Matrix.mul_apply,
    Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

theorem slot_commute {i j : J} (h : i ≠ j) (M N : Matrix ι ι K) :
    slot i M * slot j N = slot j N * slot i M := by
  apply Matrix.mulVec_injective
  funext v a
  rw [← mulVec_mulVec, ← mulVec_mulVec]
  simp only [slot_apply, update_of_ne h, update_of_ne h.symm, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
  rw [update_comm h, mul_left_comm]

def liftMatrix (J : Type*) [Fintype J] [DecidableEq J] (M : Matrix ι ι K) :
    Matrix (J → ι) (J → ι) K := ∑ j, slot j M

omit [Fintype ι] in
theorem liftMatrix_add (A B : Matrix ι ι K) :
    liftMatrix J (A+B) = liftMatrix J A + liftMatrix J B := by
  unfold liftMatrix
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  ext a b
  simp only [slot, Matrix.of_apply, Matrix.add_apply]
  split <;> simp

theorem liftMatrix_normal {M : Matrix ι ι K} (hn : M * Mᵀ = Mᵀ * M) :
    liftMatrix J M * (liftMatrix J M)ᵀ = (liftMatrix J M)ᵀ * liftMatrix J M := by
  unfold liftMatrix
  rw [transpose_sum, Finset.sum_mul, Finset.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  refine sum_congr rfl fun j _ => ?_
  rw [slot_transpose]
  by_cases h : i = j
  · subst j
    rw [slot_mul, slot_mul, hn]
  · exact slot_commute h _ _

def tupleGrade (g : ι → ℕ) (a : J → ι) : ℕ := ∑ i, g (a i)

omit [Fintype ι] in
theorem grade_change {g : ι → ℕ} {M : Matrix ι ι K} {c : ℕ}
    (hM : ∀ a b, M a b ≠ 0 → g b + 1 = g a + c) (a b : J → ι)
    (hne : liftMatrix J M a b ≠ 0) : tupleGrade g b + 1 = tupleGrade g a + c := by
  by_contra h
  apply hne
  rw [liftMatrix, Matrix.sum_apply]
  refine sum_eq_zero fun j _ => ?_
  rw [slot, Matrix.of_apply]
  split
  next he =>
    by_contra hne'
    have hc := hM _ _ hne'
    have heq : ∑ i ∈ univ.erase j, g (a i) = ∑ i ∈ univ.erase j, g (b i) := by
      refine sum_congr rfl fun i hi => ?_
      exact congrArg g (by simpa only [update_of_ne (mem_erase.mp hi).1] using congrFun he i)
    apply h
    unfold tupleGrade
    rw [← sum_erase_add _ (fun i => g (a i)) (mem_univ j), heq,
      ← sum_erase_add _ (fun i => g (b i)) (mem_univ j)]
    omega
  next => rfl

omit [Fintype ι] in
theorem Grading.lift {g : ι → ℕ} {r : ℕ} {A B : Matrix ι ι K} (hg : Grading g r A B) :
    Grading (tupleGrade g) r (liftMatrix J A) (liftMatrix J B) := by
  refine ⟨hg.order, ?_, grade_change hg.wrap⟩
  intro a b hab
  exact grade_change (c := 0) (g := g) (M := A) hg.raise a b hab

end
end BinomialPowerSums.SeedPropagation
