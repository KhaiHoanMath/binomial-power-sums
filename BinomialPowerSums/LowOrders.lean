import BinomialPowerSums.Basic
import Mathlib.Algebra.Polynomial.Roots

/-!
# Least recurrence order in the first cases

Coefficients may lie in any characteristic-zero field, including `ℂ`. Both
endpoints of a recurrence must be nonzero polynomials, and the identity is
required only on a tail, as in (1.3) of the manuscript.
-/

namespace BinomialPowerSums

open Finset Polynomial

variable {K : Type*} [Field K] [CharZero K]

/-- A polynomial recurrence of shift width `m`, valid on an eventual tail. -/
def HasPolynomialRecurrence (u : ℕ → K) (m : ℕ) : Prop :=
  ∃ p : ℕ → Polynomial K, p 0 ≠ 0 ∧ p m ≠ 0 ∧
    ∃ N : ℕ, ∀ n ≥ N, ∑ j ∈ range (m + 1), (p j).eval (n : K) * u (n+j) = 0

/-- The set of attainable recurrence widths has least element `m`. -/
def HasLeastRecurrenceOrder (u : ℕ → K) (m : ℕ) : Prop :=
  IsLeast {d | HasPolynomialRecurrence u d} m

/-- A sequence nonzero at every natural argument has no order-zero recurrence. -/
theorem no_order_zero {u : ℕ → K} (hu : ∀ n, u n ≠ 0) : ¬ HasPolynomialRecurrence u 0 := by
  rintro ⟨p, h0, _, N, h⟩
  apply h0
  apply (p 0).eq_zero_of_infinite_isRoot
  let f : ℕ → K := fun k => ((k + N : ℕ) : K)
  have hi : Function.Injective f := by
    intro i j hij
    have he : i + N = j + N := Nat.cast_injective (R := K) hij
    omega
  apply (Set.infinite_range_of_injective hi).mono
  rintro _ ⟨k, rfl⟩
  have hz : (p 0).eval ((k + N : ℕ) : K) * u (k + N) = 0 := by
    simpa using h (k + N) (by omega)
  exact (mul_eq_zero.mp hz).resolve_right (hu _)

/-- A nonvanishing sequence with a genuine two-term relation has least width one. -/
theorem leastOrder_one_of_step {u : ℕ → K} {a b : Polynomial K}
    (ha : a ≠ 0) (hb : b ≠ 0) (hu : ∀ n, u n ≠ 0)
    (hstep : ∀ n : ℕ, a.eval (n : K) * u n + b.eval (n : K) * u (n+1) = 0) :
    HasLeastRecurrenceOrder u 1 := by
  constructor
  · refine ⟨fun j => if j = 0 then a else b, ?_, ?_, 0, ?_⟩
    · simpa using ha
    · simpa using hb
    · intro n _
      simpa [sum_range_succ] using hstep n
  · intro m hm
    cases m with
    | zero => exact False.elim (no_order_zero hu hm)
    | succ _ => omega

/-- The least recurrence order of `F₁` over any characteristic-zero field. -/
theorem ordinary_one_least_order :
    HasLeastRecurrenceOrder (fun n => (ordinary 1 n : K)) 1 := by
  apply leastOrder_one_of_step (a := C (-2 : K)) (b := 1)
  · simp
  · exact one_ne_zero
  · intro n
    exact_mod_cast (ordinary_pos 1 n).ne'
  · intro n
    rw [ordinary_one_step, Nat.cast_mul]
    simp
    <;> ring

/-- The central binomial sequence has least width one over any characteristic-zero field. -/
theorem centralBinom_least_order :
    HasLeastRecurrenceOrder (fun n : ℕ => (n.centralBinom : K)) 1 := by
  apply leastOrder_one_of_step (a := -2 * (2*X + 1)) (b := X + 1)
  · intro h
    have hz := congrArg (fun p : Polynomial K => p.eval 0) h
    norm_num at hz
  · intro h
    have hz := congrArg (fun p : Polynomial K => p.eval 0) h
    norm_num at hz
  · intro n
    exact_mod_cast Nat.centralBinom_ne_zero n
  · intro n
    have hs : ((n : K) + 1) * ((n+1).centralBinom : K) =
        2 * (2*(n : K)+1) * (n.centralBinom : K) := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ n
    simp
    <;> linear_combination hs

/-- The least recurrence order of `F₂` over any characteristic-zero field. -/
theorem ordinary_two_least_order :
    HasLeastRecurrenceOrder (fun n => (ordinary 2 n : K)) 1 := by
  simpa only [ordinary_two] using (centralBinom_least_order (K := K))

/-- The least recurrence order of `T₂` over any characteristic-zero field. -/
theorem alternating_two_least_order :
    HasLeastRecurrenceOrder (fun n => (alternating 2 n : K)) 1 := by
  simpa only [alternating_two, Int.cast_natCast] using (centralBinom_least_order (K := K))

end BinomialPowerSums
