import BinomialPowerSums.SeedPropagationCyclic

/-!
# Propagation of a scalar annihilator by vanishing of its cyclic row

An Euler operator in polynomial normal form has a distinguished row in the
jet system. This file proves that if the row is a relation for a solution
detecting the distinguished coordinate, every entry of the row vanishes.
Thus the relation holds on the entire system. The argument uses neither a
differential Galois group computation nor analytic continuation.
-/

namespace BinomialPowerSums.SeedPropagation

open Polynomial Matrix Finset
noncomputable section

variable {ι K : Type*} [Fintype ι] [Field K]

/-- Coefficients in a given subspace form a polynomial submodule. -/
def coefficientModule (U : Submodule K (ι → K)) : Submodule K[X] (ι → K[X]) where
  carrier := {p | ∀ n : ℕ, (fun i => (p i).coeff n) ∈ U}
  zero_mem' n := by simp only [Pi.zero_apply, coeff_zero]; exact U.zero_mem
  add_mem' {p q} hp hq n := by
    simp only [Pi.add_apply, coeff_add]
    exact U.add_mem (hp n) (hq n)
  smul_mem' a p hp n := by
    have he : (fun i => ((a • p) i).coeff n) =
        ∑ ij ∈ antidiagonal n, a.coeff ij.1 • (fun i => (p i).coeff ij.2) := by
      funext i
      simp only [Pi.smul_apply, smul_eq_mul, coeff_mul, Finset.sum_apply]
    rw [he]
    exact U.sum_mem fun ij _ => U.smul_mem _ (hp _)

variable {A B : Matrix ι ι K} {g : ι → ℕ} {r : ℕ} {N : Submodule K[X] (ι → K[X])}

theorem connection_mem {U : Submodule K (ι → K)}
    (hu : ∀ v ∈ U, A *ᵥ v ∈ U ∧ B *ᵥ v ∈ U)
    {p : ι → K[X]} (hp : p ∈ coefficientModule U) :
    connection A B p ∈ coefficientModule U := by
  intro n
  have hx := (coefficientModule U).smul_mem (X : K[X]) hp
  have hd (i : ι) : (X * derivative (p i)).coeff n = (n : K) * (p i).coeff n := by
    cases n with
    | zero => simp
    | succ n => rw [coeff_X_mul, coeff_derivative, mul_comm, Nat.cast_succ]
  simp only [connection, coeff_add, hd, finsetSum_coeff, coeff_C_mul, sum_add_distrib]
  exact U.add_mem (U.smul_mem (n : K) (hp n)) (U.add_mem (hu _ (hp n)).1 (hu _ (hx n)).2)

variable [DecidableEq ι]

/-- The cyclic row of the normal-form operator `∑ x^j Q_j(δ)`. -/
def operatorRow (A B : Matrix ι ι K) (i : ι) {d : ℕ} (Q : Fin (d+1) → K[X]) :
    ι → K[X] :=
  ∑ j, (X ^ j.val : K[X]) •
    (Q j).sum (fun k a => C a • (connection A B)^[k] (Pi.single i 1))

/-- If a scalar annihilator gives a relation in the module, it gives the
identically zero jet row. Only constant relations have to be tested at `i`. -/
theorem Stable.operatorRow_zero [LinearOrder K] [IsStrictOrderedRing K]
    (h : Stable A B N) (hg : Grading g r A B) (hn : (A+B) * (A+B)ᵀ = (A+B)ᵀ * (A+B))
    (i : ι) (hi : ∀ c : ι → K, (fun j => C (c j)) ∈ N → c i = 0)
    {d : ℕ} (Q : Fin (d+1) → K[X]) (hp : operatorRow A B i Q ∈ N) :
    operatorRow A B i Q = 0 := by
  let U := visible g N
  let V := coefficientModule U
  have hv (k : ℕ) : (connection A B)^[k] (Pi.single i 1) ∈ V := by
    induction k with
    | zero =>
      intro n
      have he : (fun j => ((Pi.single i 1 : ι → K[X]) j).coeff n) =
          (1 : K[X]).coeff n • Pi.single i (1 : K) := by
        funext j
        by_cases hij : i = j
        · subst j
          simp
        · simp [Ne.symm hij]
      rw [Function.iterate_zero_apply, he]
      exact U.smul_mem _ (visible_single i hi)
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact connection_mem (h.visible_shifts hg hn) ih
  have hv' : operatorRow A B i Q ∈ V := by
    refine V.sum_mem fun j _ => V.smul_mem _ ?_
    rw [Polynomial.sum_def]
    exact V.sum_mem fun k _ => V.smul_mem _ (hv k)
  funext j
  ext n
  rw [Pi.zero_apply, coeff_zero]
  exact congrFun (visible_disjoint (hv' n) (h.coefficient hg hn _ hp n)) j

end
end BinomialPowerSums.SeedPropagation
