import BinomialPowerSums.SeedPropagationLift
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# The determinant line of polynomial jet relations

The connection on a stable family of rows gives a scalar connection
on their maximal minors, with scalar the trace of the change-of-basis
matrix. This is proved directly by differentiating determinants. We do
not require any minor to be invertible for that calculation.
-/

namespace BinomialPowerSums.SeedPropagation

open Function Matrix Finset Polynomial
noncomputable section

variable {J K : Type*} [Fintype J] [DecidableEq J] [Field K]

theorem derivative_det (M : Matrix J J K[X]) :
    derivative M.det = ∑ j, M.cramer (fun k => derivative (M k j)) j := by
  simp only [Matrix.cramer_apply, Matrix.det_apply', map_sum, derivative_mul, derivative_intCast,
    zero_mul, zero_add, derivative_prod_finset, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun σ _ => ?_
  rw [← prod_erase_mul _ (fun i => (M.updateCol j _) (σ i) i) (mem_univ j),
    Matrix.updateCol_self]
  congr 2
  refine prod_congr rfl fun i hi => ?_
  rw [Matrix.updateCol_ne (mem_erase.mp hi).1]

theorem cramer_trace (M Q : Matrix J J K[X]) :
    (∑ j, M.cramer (fun i => (Q*M) i j) j) = Q.trace * M.det := by
  have ht : (∑ j, M.cramer (fun i => (Q*M) i j) j) = (M.adjugate * (Q*M)).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.cramer_eq_adjugate_mulVec,
      Matrix.mul_apply, Matrix.mulVec, dotProduct]
  rw [ht, Matrix.trace_mul_comm, Matrix.mul_assoc, Matrix.mul_adjugate, Matrix.mul_smul,
    Matrix.mul_one, Matrix.trace_smul, smul_eq_mul, mul_comm]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The rows of `E` span a polynomial module of jet relations preserved
by the Euler connection. The rows of `Q` give the corresponding combinations. -/
def StableRows (A B : Matrix ι ι K) (E : Matrix J ι K[X]) (Q : Matrix J J K[X]) : Prop :=
  ∀ i k, X * derivative (E i k) +
    ∑ l, (C (A k l) * E i l + C (B k l) * (X * E i l)) = (Q*E) i k

def minor (E : Matrix J ι K[X]) (a : J → ι) : K[X] := (E.submatrix id a).det

omit [Fintype ι] [DecidableEq ι] in
theorem minor_update (E : Matrix J ι K[X]) (a : J → ι) (j : J) (l : ι) :
    minor E (update a j l) = (E.submatrix id a).cramer (fun i => E i l) j := by
  rw [minor, Matrix.cramer_apply]
  congr 1
  ext i k
  by_cases h : k = j
  · subst k
    simp
  · simp [h, Matrix.updateCol_ne]

theorem liftMatrix_sum (A : Matrix ι ι K) (w : (J → ι) → K[X]) (a : J → ι) :
    ∑ b, C (liftMatrix J A a b) * w b =
      ∑ j, ∑ l, C (A (a j) l) * w (update a j l) := by
  simp only [liftMatrix, Matrix.sum_apply, map_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun j _ => ?_
  have he (b : J → ι) :
      slot j A a b = ∑ k, if update a j k = b then A (a j) k else 0 := by
    rw [sum_eq_single (b j)]
    · simp only [slot, Matrix.of_apply]
    · intro k _ hk
      exact if_neg (fun he => hk (by simpa using congrFun he j))
    · exact fun h => (h (mem_univ _)).elim
  simp only [he, map_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp [ite_mul, apply_ite C]

theorem StableRows.minors {A B : Matrix ι ι K} {E : Matrix J ι K[X]} {Q : Matrix J J K[X]}
    (h : StableRows A B E Q) :
    LineEquation (liftMatrix J A) (liftMatrix J B) (minor E) Q.trace := by
  intro a
  let M := E.submatrix id a
  change X * derivative M.det + _ = Q.trace * M.det
  rw [derivative_det, Finset.sum_add_distrib, liftMatrix_sum A (minor E),
    liftMatrix_sum B (fun b => X * minor E b), ← cramer_trace,
    Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  have he : (fun i => (Q*M) i j) =
      (X : K[X]) • (fun i => derivative (M i j)) +
      ((∑ l, C (A (a j) l) • (fun i => E i l)) +
       (∑ l, C (B (a j) l) • ((X : K[X]) • (fun i => E i l)))) := by
    funext i
    simp only [M, Matrix.submatrix_apply, id_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_apply, ← sum_add_distrib]
    exact (h i (a j)).symm
  rw [he]
  simp only [map_add, map_sum, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_apply, minor_update, M]

theorem StableRows.constant_minors [LinearOrder K] [IsStrictOrderedRing K]
    {A B : Matrix ι ι K} {E : Matrix J ι K[X]} {Q : Matrix J J K[X]}
    {r : ℕ} {g : ι → ℕ} (h : StableRows A B E Q)
    (hg : Grading g r A B) (hn : (A+B) * (A+B)ᵀ = (A+B)ᵀ * (A+B))
    (hp : ∃ a, (minor E a).coeff 0 ≠ 0) :
    Q.trace = 0 ∧ ∀ a, minor E a = C ((minor E a).coeff 0) := by
  apply hg.lift.constant h.minors _ hp
  rw [← liftMatrix_add]
  exact liftMatrix_normal hn

end
end BinomialPowerSums.SeedPropagation
