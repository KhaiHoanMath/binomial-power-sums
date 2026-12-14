import BinomialPowerSums.FormalNilpotentGauge
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Log-free fundamental matrices at ordinary formal points

An arbitrary matrix of characteristic-zero power series has a unique
normalized formal fundamental matrix.  The construction specializes the
nilpotent-residue gauge to residue zero.  In particular the fundamental
matrix lies in the power-series ring itself, so an automorphism fixing
that ring fixes every column.  This is the ordinary-point input needed
to isolate one singular factor in a simultaneous differential system.
-/

namespace BinomialPowerSums.OrdinaryPoint

open PowerSeries
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {K n : Type*} [Field K] [Fintype n] [DecidableEq n]

/-- Move a matrix coefficient outside the power-series variable. -/
def entries : PowerSeries (Matrix n n K) →+* Matrix n n K⟦X⟧ where
  toFun P i j := mk (fun k => coeff k P i j)
  map_zero' := by ext i j k; simp
  map_one' := by
    ext i j k
    by_cases hk : k = 0 <;> by_cases hij : i = j <;>
      simp [hk,hij,Matrix.one_apply]
  map_add' P Q := by ext i j k; simp [Matrix.add_apply]
  map_mul' P Q := by
    ext i j k
    rw [coeff_mk]
    change (coeff k (P*Q)) i j = coeff k
      (∑ l, mk (fun k => coeff k P i l)*mk (fun k => coeff k Q l j))
    rw [coeff_mul,map_sum]
    simp only [Matrix.sum_apply,Matrix.mul_apply]
    change (∑ p ∈ Finset.antidiagonal k,
      ∑ l, coeff p.1 P i l*coeff p.2 Q l j) =
      ∑ l, coeff k (mk (fun k => coeff k P i l)*mk (fun k => coeff k Q l j))
    simp only [coeff_mul,coeff_mk]
    exact Finset.sum_comm

@[simp] theorem coeff_entries (P : PowerSeries (Matrix n n K)) (i j : n) (k : ℕ) :
    coeff k (entries P i j) = coeff k P i j := by
  change coeff k (mk (fun k => coeff k P i j)) = _
  rw [coeff_mk]

/-- Collect the power-series coefficients of a matrix. -/
def collect (A : Matrix n n K⟦X⟧) : PowerSeries (Matrix n n K) :=
  mk (fun k i j => coeff k (A i j))

@[simp] theorem entries_collect (A : Matrix n n K⟦X⟧) : entries (collect A) = A := by
  ext i j k
  simp [collect]

@[simp] theorem collect_entries (P : PowerSeries (Matrix n n K)) : collect (entries P) = P := by
  ext k i j
  simp [collect]

theorem entries_injective : Function.Injective (entries (K := K) (n := n)) := by
  intro P Q h
  simpa only [collect_entries] using congrArg collect h

@[simp] theorem entries_C (A : Matrix n n K) : entries (C A) = A.map C := by
  ext i j k
  by_cases hk : k = 0 <;> simp [coeff_C,hk]

@[simp] theorem entries_X_mul (P : PowerSeries (Matrix n n K)) (i j : n) :
    entries (X*P) i j = X*entries P i j := by
  ext k
  rw [coeff_entries]
  cases k <;> simp only [coeff_zero_X_mul,coeff_succ_X_mul,coeff_entries,Matrix.zero_apply]

theorem entries_euler (P : PowerSeries (Matrix n n K)) (i j : n) :
    entries (FormalNilpotentGauge.euler (K := K) P) i j =
      X*derivative K (entries P i j) := by
  ext k
  cases k with
  | zero => simp [FormalNilpotentGauge.coeff_euler]
  | succ k =>
    simp only [coeff_entries,FormalNilpotentGauge.coeff_euler,Matrix.smul_apply,
      smul_eq_mul,coeff_succ_X_mul,coeff_derivative,coeff_entries,Nat.cast_add,
      Nat.cast_one]
    exact mul_comm _ _

private theorem residue_zero (A : Matrix n n K⟦X⟧) :
    coeff 0 (X*collect A) = 0 := by simp

private theorem residue_nilpotent (A : Matrix n n K⟦X⟧) :
    IsNilpotent (coeff 0 (X*collect A)) := by
  rw [residue_zero]
  exact ⟨1,by simp⟩

variable [CharZero K]

/-- The normalized log-free fundamental matrix of `Y' = A Y`. -/
def fundamental (A : Matrix n n K⟦X⟧) : Matrix n n K⟦X⟧ :=
  entries (FormalNilpotentGauge.gauge (K := K) (X*collect A) (residue_nilpotent A))

theorem fundamental_isUnit (A : Matrix n n K⟦X⟧) : IsUnit (fundamental A) :=
  (FormalNilpotentGauge.gauge_isUnit (K := K) (X*collect A) (residue_nilpotent A)).map entries

@[simp] theorem fundamental_initial (A : Matrix n n K⟦X⟧) :
    (fundamental A).map constantCoeff = 1 := by
  ext i j
  change coeff 0
    (FormalNilpotentGauge.gauge (K := K) (X*collect A) (residue_nilpotent A)) i j = _
  rw [coeff_zero_eq_constantCoeff_apply,FormalNilpotentGauge.constantCoeff_gauge]

/-- The construction solves the original ordinary differential system. -/
theorem fundamental_equation (A : Matrix n n K⟦X⟧) :
    (fun i j => derivative K (fundamental A i j)) = A*fundamental A := by
  have h := congrArg entries
    (FormalNilpotentGauge.gauge_equation (K := K) (X*collect A) (residue_nilpotent A))
  rw [residue_zero,map_zero,mul_zero,sub_zero,map_mul] at h
  funext i j
  apply mul_left_cancel₀ (PowerSeries.X_ne_zero (R := K))
  change X*derivative K (fundamental A i j) = X*(A*fundamental A) i j
  have hij := congrFun (congrFun h i) j
  rw [entries_euler] at hij
  change X*derivative K (fundamental A i j) =
    ((entries (X*collect A) : Matrix n n K⟦X⟧)*fundamental A) i j at hij
  rw [hij]
  simp only [Matrix.mul_apply,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  rw [entries_X_mul,entries_collect]
  exact mul_assoc _ _ _

/-- Uniqueness with prescribed identity initial matrix. -/
theorem fundamental_unique (A Y : Matrix n n K⟦X⟧)
    (h0 : Y.map constantCoeff = 1)
    (hY : (fun i j => derivative K (Y i j)) = A*Y) : Y = fundamental A := by
  have hc : constantCoeff (collect Y) = 1 := by
    funext i j
    simpa only [collect,constantCoeff_mk,Matrix.map_apply,coeff_zero_eq_constantCoeff_apply] using
      congrFun (congrFun h0 i) j
  have he : FormalNilpotentGauge.euler (K := K) (collect Y) =
      (X*collect A)*collect Y-collect Y*C (coeff 0 (X*collect A)) := by
    apply entries_injective
    rw [residue_zero,map_zero,mul_zero,sub_zero,map_mul]
    funext i j
    rw [entries_euler,entries_collect]
    have hij := congrFun (congrFun hY i) j
    change derivative K (Y i j) = (A*Y) i j at hij
    rw [hij,Matrix.mul_apply,Matrix.mul_apply,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    rw [entries_X_mul,entries_collect]
    exact (mul_assoc _ _ _).symm
  have hu := FormalNilpotentGauge.gauge_unique (K := K) (X*collect A) (collect Y)
    (residue_nilpotent A) hc he
  exact (entries_collect Y).symm.trans (congrArg entries hu)

theorem existsUnique_fundamental (A : Matrix n n K⟦X⟧) :
    ∃! Y : Matrix n n K⟦X⟧, Y.map constantCoeff = 1 ∧ IsUnit Y ∧
      (fun i j => derivative K (Y i j)) = A*Y := by
  refine ⟨fundamental A,⟨fundamental_initial A,fundamental_isUnit A,
    fundamental_equation A⟩,?_⟩
  intro Y hY
  exact fundamental_unique A Y hY.1 hY.2.2

end
end BinomialPowerSums.OrdinaryPoint
