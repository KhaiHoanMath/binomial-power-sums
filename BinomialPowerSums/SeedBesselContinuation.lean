module

public import BinomialPowerSums.SeedFactorialContinuation

/-! # All-exponent formal logarithmic solutions of the Kloosterman equation

For every exponent `r`, factorial restoration identifies the formal
logarithmic solutions of `δ^r y = ε x y` with their constant coefficients
in `x`. The permitted initial coefficients are exactly the polynomials
in the logarithm of degree less than `r`. This supplies the formal local
solution construction before the product and Galois-group comparison.
-/

@[expose] public section

namespace BinomialPowerSums.SeedBesselContinuation

open Polynomial SeedFactorialContinuation
noncomputable section

variable {K : Type*} [Field K]

/-- The actual coefficient equations for `δ^r y = ε x y`, with
`δ = x ∂_x + ∂_L`, on formal series with polynomial log coefficients. -/
def BesselSolution (r : ℕ) (ε : K) (f : LogSeries K) : Prop :=
  ∀ n : ℕ, action ((X + C (n : K)) ^ r) (f n) =
    if n = 0 then 0 else ε • f (n - 1)

/-- The coefficient predicate is exactly the formal Euler equation. -/
theorem bessel_iff_euler_equation (r : ℕ) (ε : K) (f : LogSeries K) :
    BesselSolution r ε f ↔
      eulerAction (X ^ r) f = shift 1 (fun n => ε • f n) := by
  have h (n : ℕ) : (if n = 0 then (0 : K[X]) else ε • f (n - 1)) =
      (if 1 ≤ n then ε • f (n - 1) else 0) := by
    cases n <;> simp
  simp only [BesselSolution, funext_iff, eulerAction, pow_comp, X_comp, shift, h]

@[simp] theorem restore_zero (r : ℕ) (f : LogSeries K) : restore r f 0 = f 0 := by
  simp [restore, factorialPolynomial, falling, action]

theorem restore_succ (r : ℕ) (f : LogSeries K) (n : ℕ) :
    restore r f (n + 1) = action (factorialPolynomial n ^ r)
      (action ((X + C ((n + 1 : ℕ) : K)) ^ r) (f (n + 1))) := by
  change action (factorialPolynomial (n + 1) ^ r) (f (n + 1)) = _
  rw [factorialPolynomial_split n 1]
  simp only [falling, descPochhammer_one, X_comp, mul_pow, action_mul]
  exact action_commute _ _ _

theorem bessel_origin {r : ℕ} {ε : K} {f : LogSeries K}
    (h : BesselSolution r ε f) : derivative^[r] (f 0) = 0 := by
  simpa using h 0

theorem bessel_step {r : ℕ} {ε : K} {f : LogSeries K}
    (h : BesselSolution r ε f) (n : ℕ) :
    action ((X + C ((n + 1 : ℕ) : K)) ^ r) (f (n + 1)) = ε • f n := by
  have hs := h (n + 1)
  rw [if_neg (by omega : n + 1 ≠ 0), Nat.add_sub_cancel] at hs
  exact hs

/-- Complete formal classification of the all-exponent Kloosterman
equation after the explicit factorial-restoration transform. -/
theorem bessel_iff_restored_geometric [CharZero K] (r : ℕ) (ε : K) (f : LogSeries K) :
    BesselSolution r ε f ↔ derivative^[r] (f 0) = 0 ∧
      ∀ n, restore r f n = ε ^ n • f 0 := by
  constructor
  · intro h
    refine ⟨bessel_origin h, ?_⟩
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      calc
        restore r f (n + 1) = action (factorialPolynomial n ^ r) (ε • f n) := by
          rw [restore_succ, bessel_step h]
        _ = ε • restore r f n := map_smul _ _ _
        _ = ε ^ (n + 1) • f 0 := by
          rw [ih]
          simpa only [pow_succ, mul_smul] using smul_comm ε (ε ^ n) (f 0)
  · rintro ⟨hd, hf⟩ n
    cases n with
    | zero => simpa using hd
    | succ n =>
      rw [if_neg (by omega : n + 1 ≠ 0), Nat.add_sub_cancel]
      apply action_injective (factorialPolynomial n ^ r) (by
        rw [coeff_zero_eq_eval_zero, eval_pow, factorialPolynomial_eval_zero]
        exact pow_ne_zero _ (by exact_mod_cast n.factorial_ne_zero))
      rw [← restore_succ, map_smul]
      change restore r f (n + 1) = ε • restore r f n
      rw [hf (n + 1), hf n]
      simpa only [pow_succ, mul_smul] using (smul_comm ε (ε ^ n) (f 0)).symm

/-- A formal logarithmic solution exists uniquely for each allowed
initial log polynomial, with no analyticity or convergence premise. -/
theorem existsUnique_bessel_solution [CharZero K] (r : ℕ) (ε : K) (p : K[X])
    (hp : derivative^[r] p = 0) :
    ∃! f : LogSeries K, BesselSolution r ε f ∧ f 0 = p := by
  obtain ⟨f, hf⟩ := (restore_bijective (K := K) r).surjective (fun n => ε ^ n • p)
  have h0 : f 0 = p := by
    simpa using congrFun hf 0
  have hs : BesselSolution r ε f := by
    apply (bessel_iff_restored_geometric r ε f).mpr
    refine ⟨?_, ?_⟩
    · simpa only [h0] using hp
    · intro n
      rw [h0]
      exact congrFun hf n
  refine ⟨f, ⟨hs, h0⟩, ?_⟩
  intro g hg
  apply restore_injective r
  funext n
  rw [((bessel_iff_restored_geometric r ε g).mp hg.1).2 n, hg.2]
  exact (congrFun hf n).symm

/-- The precise restriction on the initial logarithmic coefficient is
degree `< r`, with the zero polynomial allowed also when `r = 0`. -/
theorem bessel_initial_values [CharZero K] (r : ℕ) (ε : K) (p : K[X]) :
    (∃ f : LogSeries K, BesselSolution r ε f ∧ f 0 = p) ↔
      p = 0 ∨ p.natDegree < r := by
  constructor
  · rintro ⟨f, hf, h0⟩
    apply (iterate_derivative_zero_iff r p).mp
    rw [← h0]
    exact bessel_origin hf
  · intro hp
    exact (existsUnique_bessel_solution r ε p ((iterate_derivative_zero_iff r p).mpr hp)).exists

end
end BinomialPowerSums.SeedBesselContinuation
