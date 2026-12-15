import BinomialPowerSums.OrdinarySecondDigitWeights
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

/-!
# The separate derivative identities of a polynomial relation

For a variable at exponent `r` and companion index `j`, evaluate at
the quotient by the corresponding seed and assign weight `2j`.
A polynomial relation splits by weight. In each component one may
differentiate only the variables at a chosen exponent. This remains
true when many variables share an exponent or a weight.
-/

namespace BinomialPowerSums.Coincident.DigitTangent

open Finset MvPolynomial
open scoped PowerSeries
noncomputable section

variable {ι σ : Type*} [Fintype ι] [Fintype σ]
variable {e : ι → ℕ} {w : σ → ℕ} {x : σ → ℚ⟦X⟧} {t : σ → ι → ℚ⟦X⟧}

/-- The Jacobian applied to a vector of directions in the series ring. -/
def direction (x : σ → ℚ⟦X⟧) (t : σ → ι → ℚ⟦X⟧)
    (P : MvPolynomial σ ℚ) (i : ι) : ℚ⟦X⟧ :=
  ∑ j, aeval x (pderiv j P) * t j i

omit [Fintype ι] in
private theorem direction_mul (P Q : MvPolynomial σ ℚ) :
    direction x t (P*Q) =
      fun i ↦ direction x t P i * aeval x Q + aeval x P * direction x t Q i := by
  funext i
  simp only [direction, pderiv_mul, map_add, map_mul, add_mul, sum_add_distrib,
    Finset.sum_mul, Finset.mul_sum]
  congr 1 <;> apply sum_congr rfl <;> intro j _ <;> ring

omit [Fintype ι] in
private theorem direction_pow (P : MvPolynomial σ ℚ) (n : ℕ) :
    direction x t (P^n) = fun i ↦ n * aeval x P ^ (n-1) * direction x t P i := by
  funext i
  simp only [direction, pderiv_pow, map_mul, map_pow, map_natCast, Finset.mul_sum, mul_assoc]

omit [Fintype ι] in
private theorem direction_X (j : σ) : direction x t (X j) = t j := by
  classical
  funext i
  unfold direction
  rw [sum_eq_single_of_mem j (mem_univ _),pderiv_X_self,map_one,one_mul]
  intro k _ hkj
  rw [pderiv_X_of_ne hkj.symm,map_zero,zero_mul]

omit [Fintype ι] in
private theorem direction_C (q : ℚ) : direction x t (C q) = 0 := by
  funext i
  simp [direction]

theorem monomial_law (h : ∀ j, Law e (w j) (x j) (t j)) (m : σ →₀ ℕ) (q : ℚ) :
    Law e (Finsupp.weight w m) (aeval x (monomial m q))
      (direction x t (monomial m q)) := by
  induction m using Finsupp.induction with
  | zero =>
    rw [map_zero, ← C_apply, direction_C, aeval_C]
    exact Law.constant q
  | @single_add j a m _ _ ih =>
    rw [add_comm, monomial_add_single, map_add, Finsupp.weight_single, smul_eq_mul,
      mul_comm a, map_mul, map_pow, aeval_X, direction_mul, direction_pow, direction_X,
      map_pow, aeval_X]
    exact ih.mul ((h j).pow a)

omit [Fintype ι] in
private theorem direction_sum {κ : Type*} (s : Finset κ) (F : κ → MvPolynomial σ ℚ) :
    direction x t (∑ k ∈ s, F k) = ∑ k ∈ s,direction x t (F k) := by
  funext i
  simp only [direction,map_sum,Finset.sum_mul,Finset.sum_apply]
  rw [sum_comm]

theorem homogeneous_law (h : ∀ j, Law e (w j) (x j) (t j)) {d : ℕ}
    (P : MvPolynomial σ ℚ) (hd : P.IsWeightedHomogeneous w d) :
    Law e d (aeval x P) (direction x t P) := by
  rw [P.as_sum, map_sum, direction_sum]
  apply Law.sum
  intro m hm
  rw [← hd (mem_support_iff.mp hm)]
  exact monomial_law h m _

end
end BinomialPowerSums.Coincident.DigitTangent
