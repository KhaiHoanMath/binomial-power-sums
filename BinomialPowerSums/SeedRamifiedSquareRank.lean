import BinomialPowerSums.SeedRamifiedLogDerivative

/-! # The constant logarithm coefficient has full rank

If `∂_L P = N P`, all coefficients are recovered from the constant one
by `k! P_k = N^k P_0`. A nonzero kernel vector for `P_0` would thus
annihilate the entire fundamental matrix. The bound on log degrees
also implies `N^b = 0` on the full square coordinate space.
-/

namespace BinomialPowerSums.GeometricObstruction.Ramified.Square

open QuarticJet QuarticJet.Frobenius PrimeJet CompanionJets PeriodSubquotient RelativePeriodAlgebra
open scoped Differential PowerSeries LaurentSeries RatFunc Polynomial
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] rationalParameter
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000
local notation "QK" => RatFunc ℚ
local notation "z" => (RatFunc.X : QK)
attribute [local instance] instDifferentialL
attribute [local instance] instCharZeroL

open Polynomial
local notation "E" => QuarticJet.Frobenius.LogField
local notation "inc" => (@algebraMap (Polynomial L) (RatFunc L)
  (inferInstance : CommSemiring (Polynomial L)) (inferInstance : Semiring (RatFunc L)) inferInstance)

variable {e b n : ℕ} {he : 0 < e} {c : ℂ} {hc : c ≠ 0}

open Exponential
local notation "oneC" => (one_ne_zero : (1 : ℂ) ≠ 0)
variable {V : Type} [AddCommGroup V] [Module QK V] {D : Connection QK V}

local notation "cL" => (algebraMap ℂ L)
variable (B : Module.Basis (Fin n) QK V) (P : Fin n → V →+ L[X])
  {N : Matrix (Fin n) (Fin n) ℂ}

/-- Coefficients of the solution matrix in a fixed module basis. -/
def matrix (k : ℕ) : Matrix (Fin n) (Fin n) L :=
  Matrix.of fun i j => (P i (B j)).coeff k

variable (hN : ∀ i v, derivative (P i v) = ∑ j, C (cL (N i j)) * P j v)
include hN

theorem coeff_step (k : ℕ) :
    (cL).mapMatrix N * matrix B P k = (k + 1 : L) • matrix B P (k+1) := by
  ext i j : 1
  have h := congrArg (fun p : L[X] => p.coeff k) (hN i (B j))
  simp only [coeff_derivative,finsetSum_coeff,coeff_C_mul] at h
  rw [Matrix.mul_apply,Matrix.smul_apply,smul_eq_mul,mul_comm ((k : L)+1)]
  exact h.symm

theorem coeff_power (k : ℕ) (i j : Fin n) :
    (((cL).mapMatrix N)^k * matrix B P 0) i j =
      (k.factorial : L) * matrix B P k i j := by
  induction k generalizing i with
  | zero => rw [pow_zero,one_mul,Nat.factorial_zero,Nat.cast_one,one_mul]
  | succ k ih =>
    let A := (cL).mapMatrix N
    rw [pow_succ',Matrix.mul_assoc,Matrix.mul_apply]
    calc
      _ = (k.factorial : L) * (A * matrix B P k) i j := by
        rw [Matrix.mul_apply,Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ => by rw [ih,mul_left_comm]
      _ = _ := by
        unfold A
        rw [coeff_step B P hN,Matrix.smul_apply,smul_eq_mul,
          Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
        ring

theorem inverse_and_nilpotent
    (hdeg : ∀ i v k, b ≤ k → (P i v).coeff k = 0)
    (hrank : ∀ c : Fin n → L, (∀ i, ∑ j, P i (B j) * C (c j) = 0) → c = 0) :
    (∃ H, H * matrix B P 0 = (1 : Matrix (Fin n) (Fin n) L)) ∧ N^b = 0 := by
  have hk : ∀ c, (matrix B P 0).mulVec c = 0 → c = 0 := by
    intro c hc
    apply hrank
    intro i
    apply Polynomial.ext
    intro k
    rw [finsetSum_coeff,coeff_zero]
    simp only [coeff_mul_C]
    apply mul_left_cancel₀ (show (k.factorial : L) ≠ 0 by exact_mod_cast (Nat.factorial_pos k).ne')
    have hzero : ((((cL).mapMatrix N)^k * matrix B P 0).mulVec c) i = 0 := by
      rw [← Matrix.mulVec_mulVec,hc,Matrix.mulVec_zero,Pi.zero_apply]
    rw [mul_zero,← hzero,Matrix.mulVec_apply,dotProduct,Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.row,coeff_power B P hN,mul_assoc]
    rfl
  obtain ⟨H,hH⟩ := matrix_left_inverse hk
  refine ⟨⟨H,hH⟩,?_⟩
  have hz : matrix B P b = 0 := by
    ext i j : 1
    exact hdeg i (B j) b le_rfl
  have hh : ((cL).mapMatrix N)^b * matrix B P 0 = 0 := by
    ext i j : 1
    rw [coeff_power B P hN,hz,Matrix.zero_apply,mul_zero]
  have h := congrArg (fun M : Matrix (Fin n) (Fin n) L => M*H) hh
  rw [Matrix.mul_assoc,mul_eq_one_comm.mp hH,mul_one,zero_mul,← map_pow] at h
  ext i j : 1
  apply (cL).injective
  rw [Matrix.zero_apply,map_zero]
  exact congrArg (fun M : Matrix (Fin n) (Fin n) L => M i j) h

end
end BinomialPowerSums.GeometricObstruction.Ramified.Square
