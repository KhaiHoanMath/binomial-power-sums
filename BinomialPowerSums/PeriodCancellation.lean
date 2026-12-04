import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-! Removable cube-face factors in the rational-period integrand.

Multiplying one argument of a polynomial by a block parameter `v` and taking the
difference introduces a factor `1-v`. Iteration on numerator–denominator pairs
retains the entire product of these factors, over an arbitrary coefficient ring.
-/

namespace BinomialPowerSums.PeriodCancellation

open MvPolynomial

variable {R σ : Type*} [CommRing R] [DecidableEq σ]

/-- Rescale variable `i` by the scalar `v`. -/
noncomputable def dilate (i : σ) (v : R) : MvPolynomial σ R →ₐ[R] MvPolynomial σ R :=
  aeval (fun j ↦ if j = i then C v * X j else X j)

@[simp] theorem dilate_C (i : σ) (v a : R) : dilate i v (C a) = C a := by simp [dilate]

@[simp] theorem dilate_X (i j : σ) (v : R) :
    dilate i v (X j) = if j = i then C v * X j else X j := by simp [dilate]

/-- A multiplicative finite difference of a polynomial is divisible by its step factor. -/
theorem step_dvd (i : σ) (v : R) (p : MvPolynomial σ R) : C (1-v) ∣ p - dilate i v p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    simpa only [map_add, add_sub_add_comm] using dvd_add hp hq
  | mul_X p j hp =>
    by_cases h : j = i
    · rw [map_mul, dilate_X, if_pos h]
      have ht : (C (1-v) : MvPolynomial σ R)*X j = X j - C v*X j := by simp; ring
      obtain ⟨u,hu⟩ := hp
      refine ⟨u * X j + dilate i v p * X j, ?_⟩
      calc _ = (p-dilate i v p)*X j + dilate i v p*(X j - C v*X j) := by ring
           _ = _ := by rw [hu, ← ht]; ring
    · rw [map_mul, dilate_X, if_neg h, ← sub_mul]
      exact dvd_mul_of_dvd_left hp _

theorem cross_dvd (i : σ) (v : R) (p q : MvPolynomial σ R) :
    C (1-v) ∣ p*dilate i v q - dilate i v p*q := by
  rw [show p*dilate i v q - dilate i v p*q =
        (p-dilate i v p)*q - p*(q-dilate i v q) by ring]
  exact dvd_sub (dvd_mul_of_dvd_left (step_dvd i v p) _) (dvd_mul_of_dvd_right (step_dvd i v q) _)

/-- Unreduced numerator and denominator after taking successive rescaling differences.
Each step subtracts the transformed fraction using its common denominator. -/
noncomputable def iteratedDifference (p q : MvPolynomial σ R) :
    List (σ × R) → MvPolynomial σ R × MvPolynomial σ R
  | [] => (p,q)
  | (i,v) :: rest =>
    let (a,b) := iteratedDifference p q rest
    (a * dilate i v b - dilate i v a * b, b * dilate i v b)

/-- All the cube-face factors cancel in the common numerator simultaneously, even
when scalar block parameters coincide. -/
theorem blockFactors_dvd (p q : MvPolynomial σ R) (steps : List (σ × R)) :
    C ((steps.map fun s ↦ 1-s.2).prod) ∣ (iteratedDifference p q steps).1 := by
  induction steps with
  | nil => simp [iteratedDifference]
  | cons s rest ih =>
    obtain ⟨i,v⟩ := s
    let a := (iteratedDifference p q rest).1
    let b := (iteratedDifference p q rest).2
    let c := (rest.map fun s ↦ 1-s.2).prod
    obtain ⟨u,hu⟩ : (C c : MvPolynomial σ R) ∣ a := ih
    obtain ⟨w,hw⟩ := cross_dvd i v u b
    refine ⟨w, ?_⟩
    change a*dilate i v b - dilate i v a*b = C ((1-v)*c)*w
    rw [hu, map_mul, dilate_C, map_mul]
    linear_combination (C c) * hw

/-- Evaluation of a coordinate dilation is evaluation at the rescaled point. -/
theorem eval_dilate (x : σ → R) (i : σ) (v : R) (p : MvPolynomial σ R) :
    eval x (dilate i v p) = eval (fun j ↦ if j=i then v*x j else x j) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp,hq]
  | mul_X p j hp =>
    by_cases h : j=i <;> simp [h,hp]

/-- The common denominator retains value one when all generating variables vanish. -/
theorem denominator_at_origin (p q : MvPolynomial σ R) (steps : List (σ × R))
    (hq : eval (fun _ ↦ 0) q = 1) :
    eval (fun _ ↦ 0) (iteratedDifference p q steps).2 = 1 := by
  induction steps with
  | nil => exact hq
  | cons s rest ih =>
    obtain ⟨i,v⟩ := s
    simp only [iteratedDifference, map_mul, eval_dilate]
    simp only [mul_zero, ite_self] at *
    rw [ih, one_mul]

/-- Alternately sum over subsets of the selected coordinate rescalings. -/
def finiteDifference {K : Type*} [Field K] (f : (σ → K) → K) :
    List (σ × K) → (σ → K) → K
  | [], x => f x
  | (i,v) :: rest, x => finiteDifference f rest x -
      finiteDifference f rest (fun j ↦ if j=i then v*x j else x j)

/-- Evaluating the unreduced numerator and denominator gives the literal iterated difference
of the initial rational function wherever the common denominator is nonzero. -/
theorem eval_fraction {K : Type*} [Field K] (p q : MvPolynomial σ K)
    (steps : List (σ × K)) (x : σ → K)
    (hn : eval x (iteratedDifference p q steps).2 ≠ 0) :
    finiteDifference (fun y ↦ eval y p / eval y q) steps x =
      eval x (iteratedDifference p q steps).1 / eval x (iteratedDifference p q steps).2 := by
  induction steps generalizing x with
  | nil => rfl
  | cons s rest ih =>
    obtain ⟨i,v⟩ := s
    simp only [iteratedDifference, map_mul, eval_dilate, mul_ne_zero_iff] at hn
    simp only [finiteDifference, iteratedDifference, map_sub, map_mul, eval_dilate,
      ih _ hn.1, ih _ hn.2]
    rw [div_sub_div _ _ hn.1 hn.2]
    ring

/-- A single polynomial numerator regularizes the divided differences. Taking the coefficient
ring to be a polynomial ring in the block parameters expresses cancellation before any
specialization, including specialization to a cube face. -/
theorem regular_numerator (p q : MvPolynomial σ R) (steps : List (σ × R)) :
    ∃ u : MvPolynomial σ R, ∀ x : σ → R,
      eval x (iteratedDifference p q steps).1 =
        (steps.map fun s ↦ 1-s.2).prod * eval x u := by
  obtain ⟨u,hu⟩ := blockFactors_dvd p q steps
  exact ⟨u, fun x ↦ by simp [hu]⟩

end BinomialPowerSums.PeriodCancellation
