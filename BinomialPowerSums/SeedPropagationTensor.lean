import BinomialPowerSums.SeedPropagationLine
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Data.Matrix.Basic

/-!
# Polynomial invariant lines in arbitrary signed Bessel tensor powers

There is one factor of the equation `δ^r y = ε x y` for each index in
a finite type `J`. The two coefficients of the transposed connection
act on relations between jet products. At `x = 1` their sum is normal,
because every factor acts by a signed cyclic permutation commuting with
all the other factors and their transposes.
-/

namespace BinomialPowerSums.SeedPropagation.Tensor

open Matrix Polynomial Finset Function
noncomputable section

variable {J K : Type*} [Fintype J] [DecidableEq J] [Field K] {s : ℕ}

/-- Multi-indices of jets, each of order strictly less than `s+1`. -/
abbrev Index (J : Type*) (s : ℕ) := J → Fin (s+1)

def grade (a : Index J s) : ℕ := ∑ j, (a j).val

def prev (j : J) (a : Index J s) : Index J s := update a j (a j - 1)
def next (j : J) (a : Index J s) : Index J s := update a j (a j + 1)

omit [Fintype J] in
@[simp] theorem next_prev (j : J) (a : Index J s) : next j (prev j a) = a := by
  simp [prev, next]

omit [Fintype J] in
@[simp] theorem prev_next (j : J) (a : Index J s) : prev j (next j a) = a := by
  simp [prev, next]

omit [Fintype J] in
theorem commute {i j : J} (h : i ≠ j) (a : Index J s) :
    next j (prev i a) = prev i (next j a) := by
  simp only [next, prev, update_of_ne h, update_of_ne h.symm, update_comm h]

/-- A single factor, evaluated at `x=1`. -/
def cycle (s : ℕ) (ε : J → K) (j : J) : Matrix (Index J s) (Index J s) K :=
  Matrix.of fun a b => if prev j a = b then (if a j = 0 then ε j else 1) else 0

theorem cycle_apply (ε : J → K) (j : J) (v : Index J s → K) (a : Index J s) :
    (cycle s ε j *ᵥ v) a = (if a j = 0 then ε j else 1) * v (prev j a) := by
  simp [Matrix.mulVec, dotProduct, cycle, ite_mul]

theorem cycle_transpose_apply (ε : J → K) (j : J) (v : Index J s → K) (a : Index J s) :
    ((cycle s ε j)ᵀ *ᵥ v) a =
      (if next j a j = 0 then ε j else 1) * v (next j a) := by
  have he (b : Index J s) : prev j b = a ↔ b = next j a := by
    constructor
    · intro h
      rw [← h, next_prev]
    · rintro rfl
      rw [prev_next]
  simp [Matrix.mulVec, dotProduct, cycle, he, ite_mul]

theorem cycle_commutes_transpose (s : ℕ) (ε : J → K) (hε : ∀ j, ε j * ε j = 1) (i j : J) :
    cycle s ε i * (cycle s ε j)ᵀ = (cycle s ε j)ᵀ * cycle s ε i := by
  apply Matrix.mulVec_injective
  funext v a
  rw [← mulVec_mulVec, ← mulVec_mulVec, cycle_apply, cycle_transpose_apply,
    cycle_transpose_apply, cycle_apply]
  by_cases hij : i = j
  · subst j
    simp only [next_prev, prev_next, ← mul_assoc]
    split_ifs <;> simp [hε]
  · have h1 : next j a i = a i := update_of_ne hij _ _
    have h2 : next j (prev i a) j = next j a j := by
      rw [commute hij]
      exact update_of_ne (Ne.symm hij) _ _
    rw [h1, h2, commute hij, mul_left_comm]

theorem cycles_normal (s : ℕ) (ε : J → K) (hε : ∀ j, ε j * ε j = 1) :
    (∑ i, cycle s ε i) * (∑ i, cycle s ε i)ᵀ =
      (∑ i, cycle s ε i)ᵀ * (∑ i, cycle s ε i) := by
  rw [transpose_sum, Finset.sum_mul, Finset.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  exact sum_congr rfl fun j _ => cycle_commutes_transpose s ε hε i j

/-- The coefficient of the connection that raises one jet index. -/
def raise (s : ℕ) (ε : J → K) : Matrix (Index J s) (Index J s) K :=
  Matrix.of fun a b => ∑ j, if a j = 0 then 0 else cycle s ε j a b

/-- The coefficient multiplying `x` when a jet wraps from order `s` to zero. -/
def wrap (s : ℕ) (ε : J → K) : Matrix (Index J s) (Index J s) K :=
  Matrix.of fun a b => ∑ j, if a j = 0 then cycle s ε j a b else 0

theorem raise_add_wrap (s : ℕ) (ε : J → K) : raise s ε + wrap s ε = ∑ j, cycle s ε j := by
  ext a b
  rw [Matrix.add_apply, Matrix.sum_apply]
  simp only [raise, wrap, Matrix.of_apply, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  split <;> simp

theorem grade_prev (j : J) (a : Index J s) :
    grade (prev j a) + 1 = grade a + if a j = 0 then s+1 else 0 := by
  have hsum : ∑ i ∈ univ.erase j, (prev j a i).val = ∑ i ∈ univ.erase j, (a i).val := by
    refine sum_congr rfl fun i hi => ?_
    rw [prev, update_of_ne (mem_erase.mp hi).1]
  unfold grade
  rw [← sum_erase_add _ _ (mem_univ j), hsum,
    ← sum_erase_add _ (fun i => (a i).val) (mem_univ j)]
  simp only [prev, update_self]
  by_cases hj : a j = 0
  · rw [if_pos hj, hj, zero_sub, Fin.coe_neg_one, Fin.val_zero]
    omega
  · have hpos := (Fin.val_ne_zero_iff.mpr hj)
    rw [if_neg hj, Fin.val_sub_one_of_ne_zero hj]
    omega

theorem grading (hs : 0 < s) (ε : J → K) : Grading grade (s+1) (raise s ε) (wrap s ε) := by
  refine ⟨by omega, ?_, ?_⟩
  · intro a b hab
    by_contra h
    apply hab
    refine sum_eq_zero fun j _ => ?_
    by_cases hj : a j = 0
    · rw [if_pos hj]
    have hne : prev j a ≠ b := by
      rintro rfl
      exact h (by simpa only [if_neg hj, add_zero] using grade_prev j a)
    simp [cycle, hne]
  · intro a b hab
    by_contra h
    apply hab
    refine sum_eq_zero fun j _ => ?_
    by_cases hj : a j = 0
    · have hne : prev j a ≠ b := by
        rintro rfl
        exact h (by simpa only [if_pos hj] using grade_prev j a)
      simp [cycle, hne]
    rw [if_neg hj]

/-- For any number of factors, each independently signed, polynomial
invariant lines are constant after choosing a generator nonzero at zero. -/
theorem invariant_line_constant [LinearOrder K] [IsStrictOrderedRing K]
    (hs : 0 < s) (ε : J → K) (hε : ∀ j, ε j * ε j = 1)
    {p : Index J s → K[X]} {q : K[X]} (h : LineEquation (raise s ε) (wrap s ε) p q)
    (hp : ∃ a, (p a).coeff 0 ≠ 0) :
    q = 0 ∧ ∀ a, p a = C ((p a).coeff 0) := by
  apply (grading hs ε).constant h _ hp
  rw [raise_add_wrap]
  exact cycles_normal s ε hε

end
end BinomialPowerSums.SeedPropagation.Tensor
