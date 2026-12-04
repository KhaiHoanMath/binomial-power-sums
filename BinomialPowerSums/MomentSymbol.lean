import BinomialPowerSums.MomentIdentity
import Mathlib.Algebra.Group.ForwardDiff

/-!
# The principal coefficient of the moment operator

Repeated commutation with multiplication by `X` extracts the coefficient of
the highest derivative. For the test operator of a recurrence, this operation
is the forward difference of the coefficient polynomials, term by term.
-/

namespace BinomialPowerSums.Moment

open Polynomial
open scoped BigOperators

variable {K : Type*} [CommRing K]

/-- Commutation with multiplication by the independent variable. -/
noncomputable def commutatorX (T : Module.End K K[X]) : Module.End K K[X] :=
  T.comp (LinearMap.mulLeft K X) - (LinearMap.mulLeft K X).comp T

private theorem commutatorX_apply (T : Module.End K K[X]) (q : K[X]) :
    commutatorX T q = T (X * q) - X * T q := rfl

private theorem iterated_commutator_X_pow {M : ℕ} (p : Fin (M + 1) → K[X]) (d n : ℕ) :
    (commutatorX^[d] (testOperator p)) (X ^ n) =
      ∑ j, ((fwdDiff (1 : K))^[d] (p j).eval) (n : K) • X ^ (n + j.val + d) := by
  induction d generalizing n with
  | zero =>
    simp only [Function.iterate_zero_apply, Nat.add_zero, testOperator, LinearMap.sum_apply,
      LinearMap.comp_apply, LinearMap.mulLeft_apply,
      Module.End.aeval_apply_of_mem_apply_eq_smul (euler_X_pow n)]
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_smul_comm, ← pow_add, Nat.add_comm]
  | succ d ih =>
    rw [Function.iterate_succ_apply', commutatorX_apply, ← pow_succ', ih, ih,
      Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_smul_comm, ← pow_succ',
      show n + 1 + j.val + d = n + j.val + (d + 1) by omega,
      show n + j.val + d + 1 = n + j.val + (d + 1) by omega,
      ← sub_smul, Function.iterate_succ_apply', Nat.cast_add_one]
    rfl

/-- The polynomial whose coefficient of `X^j` is the degree-`D` coefficient of
the recurrence polynomial at shift `j`. -/
noncomputable def leadingColumn {M : ℕ} (p : Fin (M + 1) → K[X]) (D : ℕ) : K[X] :=
  ∑ j, C ((p j).coeff D) * X ^ j.val

private theorem top_difference (p : K[X]) (D : ℕ) (hp : p.natDegree ≤ D) (x : K) :
    ((fwdDiff (1 : K))^[D] p.eval) x = p.coeff D * (D.factorial : K) := by
  rcases hp.eq_or_lt with h | h
  · subst D
    exact congrFun p.fwdDiff_iter_degree_eq_factorial x
  · rw [Polynomial.fwdDiff_iter_eq_zero_of_degree_lt h, coeff_eq_zero_of_natDegree_lt h]
    simp

/-- The `D`-fold commutator is multiplication by `D! X^D χ(X)`, where
`χ` is the leading characteristic polynomial at degree `D`. This is the
principal-coefficient computation on the polynomial test-function side. -/
theorem iterated_commutator_eq_mul {M D : ℕ} (p : Fin (M + 1) → K[X])
    (h : ∀ j, (p j).natDegree ≤ D) :
    commutatorX^[D] (testOperator p) =
      LinearMap.mulLeft K (C (D.factorial : K) * X ^ D * leadingColumn p D) := by
  apply LinearMap.ext
  intro q
  induction q using Polynomial.induction_on' with
  | add a b ha hb => rw [map_add, map_add, ha, hb]
  | monomial n c =>
    rw [← smul_X_eq_monomial, map_smul, map_smul]
    congr 1
    rw [iterated_commutator_X_pow, LinearMap.mulLeft_apply, leadingColumn,
      Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [top_difference _ _ (h j), smul_eq_C_mul, map_mul,
      show n + j.val + D = D + j.val + n by omega, pow_add, pow_add]
    ac_rfl

end BinomialPowerSums.Moment
