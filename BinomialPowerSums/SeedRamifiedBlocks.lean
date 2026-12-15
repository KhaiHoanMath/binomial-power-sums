import BinomialPowerSums.SeedRamifiedDescent

/-! # Coefficient matrices for a finite family of logarithmic solutions

Stacking all logarithmic coefficients gives a rectangular Laurent
matrix. Differentiation in the logarithm acts on the rows by a constant
nilpotent matrix. This construction avoids choices of a logarithm at a
base point and does not require the constant terms of the solutions to
give a nonsingular matrix.
-/

namespace BinomialPowerSums.GeometricObstruction.Ramified

open QuarticJet QuarticJet.Frobenius PrimeJet CompanionJets PeriodSubquotient RelativePeriodAlgebra
open scoped Differential PowerSeries LaurentSeries RatFunc Polynomial
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] rationalParameter baseAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000
local notation "QK" => RatFunc ℚ
local notation "z" => (RatFunc.X : QK)
local instance : Differential L := ⟨laurentD⟩
local instance : CharZero L := charZero_of_injective_algebraMap (algebraMap ℂ L).injective

variable {d n b : ℕ} {ι : Type} (σ : Fin d ≃ ι × Fin b)

private def nextRow (i : Fin d) (h : (σ i).2.val+1 < b) : Fin d :=
  σ.symm ((σ i).1,⟨(σ i).2.val+1,h⟩)

/-- On each block, row `k` takes `k+1` times the next component. -/
def blocks : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun i j => if h : (σ i).2.val+1 < b then
    if nextRow σ i h = j then ((σ i).2.val+1 : ℂ) else 0 else 0

private theorem blocks_apply (v : Fin d → ℂ) (i : Fin d) :
    (blocks σ).mulVec v i = if h : (σ i).2.val+1 < b then
      ((σ i).2.val+1 : ℂ) * v (nextRow σ i h) else 0 := by
  rw [Matrix.mulVec_apply,dotProduct]
  by_cases h : (σ i).2.val+1 < b
  · simp [blocks,Matrix.row,h,ite_mul]
  · simp [blocks,Matrix.row,h]

/-- The block matrix is killed by the same power as the logarithmic derivative. -/
theorem blocks_pow : (blocks σ)^b = 0 := by
  have aux (v : Fin d → ℂ) (k : ℕ) (i : Fin d) (h : b ≤ k + (σ i).2.val) :
      ((blocks σ)^k).mulVec v i = 0 := by
    induction k generalizing i with
    | zero => omega
    | succ k ih =>
      rw [pow_succ',← Matrix.mulVec_mulVec,blocks_apply]
      split
      · rename_i hi
        rw [ih _ (by simp only [nextRow,Equiv.apply_symm_apply]; omega),mul_zero]
      · rfl
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [Matrix.zero_mulVec]
  exact funext fun i => aux _ b i (by omega)

theorem series_C_entry (A : Matrix (Fin d) (Fin d) ℂ) (i j : Fin d) :
    matrixSeries (PowerSeries.C A) i j = algebraMap ℂ L (A i j) := by
  have h : (PowerSeries.mk fun k => PowerSeries.coeff k (PowerSeries.C A) i j) =
      PowerSeries.C (A i j) := by
    ext k
    simp only [PowerSeries.coeff_mk,PowerSeries.coeff_C]
    split <;> rfl
  change emb _ = _
  rw [h]
  change ((PowerSeries.C (A i j) : ℂ⟦X⟧) : L) = _
  rw [PowerSeries.coe_C,← LaurentSeries.algebraMap_apply]

theorem series_blocks_apply (v : Fin d → L) (i : Fin d) :
    (matrixSeries (PowerSeries.C (blocks σ))).mulVec v i =
      if h : (σ i).2.val+1 < b then ((σ i).2.val+1 : L) * v (nextRow σ i h) else 0 := by
  rw [Matrix.mulVec_apply,dotProduct]
  by_cases h : (σ i).2.val+1 < b
  · simp [Matrix.row,series_C_entry,blocks,h,apply_ite,ite_mul]
  · simp [Matrix.row,series_C_entry,blocks,h]

theorem series_blocks_coeff (v : Fin d → L) (p : ι → L[X])
    (hv : ∀ i, v i = (p (σ i).1).coeff (σ i).2.val)
    (hp : ∀ j k, b ≤ k → (p j).coeff k = 0) (i : Fin d) :
    (matrixSeries (PowerSeries.C (blocks σ))).mulVec v i =
      ((σ i).2.val+1 : L) * (p (σ i).1).coeff ((σ i).2.val+1) := by
  rw [series_blocks_apply]
  split
  · simp only [hv,nextRow,Equiv.apply_symm_apply]
  · rw [hp _ _ (by omega),mul_zero]

theorem matrix_left_inverse {M : Matrix (Fin d) (Fin n) L}
    (h : ∀ v, M.mulVec v = 0 → v = 0) : ∃ N : Matrix (Fin n) (Fin d) L, N * M = 1 := by
  have hk : (Matrix.toLin' M).ker = ⊥ := by
    apply eq_bot_iff.mpr
    exact fun v hv => h v hv
  obtain ⟨f,hf⟩ := LinearMap.exists_leftInverse_of_injective _ hk
  refine ⟨LinearMap.toMatrix' f,?_⟩
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [← Matrix.mulVec_mulVec,Matrix.one_mulVec,← Matrix.toLin'_apply]
  rw [show Matrix.toLin' (LinearMap.toMatrix' f) = f from Matrix.toLin'_toMatrix' f]
  exact DFunLike.congr_fun hf _

end
end BinomialPowerSums.GeometricObstruction.Ramified
