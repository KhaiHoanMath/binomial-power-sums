import BinomialPowerSums.DifferentialSolutionRing
import Mathlib.Data.Matrix.Block

/-! # Fundamental matrices and generated rings of direct-sum systems -/

namespace BinomialPowerSums.DifferentialMatrix

open scoped Differential
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
set_option backward.isDefEq.respectTransparency false

variable {R K n m : Type*} [CommRing R]
  [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- The block diagonal sum of two invertible fundamental matrices. -/
def directSumUnit (Y : (Matrix n n R)ˣ) (Z : (Matrix m m R)ˣ) :
    (Matrix (n ⊕ m) (n ⊕ m) R)ˣ where
  val := Matrix.fromBlocks Y 0 0 Z
  inv := Matrix.fromBlocks (↑Y⁻¹) 0 0 (↑Z⁻¹)
  val_inv := by simp [Matrix.fromBlocks_multiply]
  inv_val := by simp [Matrix.fromBlocks_multiply]

@[simp] theorem directSumUnit_val (Y : (Matrix n n R)ˣ) (Z : (Matrix m m R)ˣ) :
    (directSumUnit Y Z : Matrix (n ⊕ m) (n ⊕ m) R) = Matrix.fromBlocks Y 0 0 Z := rfl

@[simp] theorem directSumUnit_inv_val (Y : (Matrix n n R)ˣ) (Z : (Matrix m m R)ˣ) :
    (↑(directSumUnit Y Z)⁻¹ : Matrix (n ⊕ m) (n ⊕ m) R) =
      Matrix.fromBlocks (↑Y⁻¹) 0 0 (↑Z⁻¹) := rfl

variable [Field K] [Algebra K R]

theorem solutionRing_directSum_left (Y : (Matrix n n R)ˣ) (Z : (Matrix m m R)ˣ) :
    solutionRing (K := K) Y ≤ solutionRing (K := K) (directSumUnit Y Z) := by
  apply Algebra.adjoin_le_iff.mpr
  rintro _ ⟨p,rfl⟩
  rcases p with ⟨i,j⟩ | ⟨i,j⟩
  · exact coordinate_mem_solutionRing (directSumUnit Y Z) (.inl (.inl i,.inl j))
  · exact coordinate_mem_solutionRing (directSumUnit Y Z) (.inr (.inl i,.inl j))

theorem solutionRing_directSum_right (Y : (Matrix n n R)ˣ) (Z : (Matrix m m R)ˣ) :
    solutionRing (K := K) Z ≤ solutionRing (K := K) (directSumUnit Y Z) := by
  apply Algebra.adjoin_le_iff.mpr
  rintro _ ⟨p,rfl⟩
  rcases p with ⟨i,j⟩ | ⟨i,j⟩
  · exact coordinate_mem_solutionRing (directSumUnit Y Z) (.inl (.inr i,.inr j))
  · exact coordinate_mem_solutionRing (directSumUnit Y Z) (.inr (.inr i,.inr j))

/-- A direct-sum system generates precisely the two individual rings together. -/
theorem solutionRing_directSum (Y : (Matrix n n R)ˣ) (Z : (Matrix m m R)ˣ) :
    solutionRing (K := K) (directSumUnit Y Z) =
      solutionRing (K := K) Y ⊔ solutionRing (K := K) Z := by
  have hl : solutionRing (K := K) Y ≤
      solutionRing (K := K) Y ⊔ solutionRing (K := K) Z := le_sup_left
  have hr : solutionRing (K := K) Z ≤
      solutionRing (K := K) Y ⊔ solutionRing (K := K) Z := le_sup_right
  apply le_antisymm
  · apply Algebra.adjoin_le_iff.mpr
    rintro _ ⟨p,rfl⟩
    rcases p with ⟨i,j⟩ | ⟨i,j⟩
    · cases i with
      | inl i =>
        cases j with
        | inl j => exact hl (coordinate_mem_solutionRing Y (.inl (i,j)))
        | inr j => exact Subalgebra.zero_mem _
      | inr i =>
        cases j with
        | inl j => exact Subalgebra.zero_mem _
        | inr j => exact hr (coordinate_mem_solutionRing Z (.inl (i,j)))
    · cases i with
      | inl i =>
        cases j with
        | inl j => exact hl (coordinate_mem_solutionRing Y (.inr (i,j)))
        | inr j => exact Subalgebra.zero_mem _
      | inr i =>
        cases j with
        | inl j => exact Subalgebra.zero_mem _
        | inr j => exact hr (coordinate_mem_solutionRing Z (.inr (i,j)))
  · exact sup_le (solutionRing_directSum_left Y Z) (solutionRing_directSum_right Y Z)

variable [Differential R]

omit [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] in
theorem derivative_fromBlocks (Y : Matrix n n R) (Z : Matrix m m R) :
    derivative (Matrix.fromBlocks Y 0 0 Z) =
      Matrix.fromBlocks (derivative Y) 0 0 (derivative Z) := by
  funext i j
  cases i <;> cases j <;> simp [derivative,Matrix.fromBlocks]

/-- Combining two systems preserves the certified differential equation. -/
theorem directSumUnit_equation (A : Matrix n n K) (B : Matrix m m K)
    (Y : (Matrix n n R)ˣ) (Z : (Matrix m m R)ˣ)
    (hY : derivative (Y : Matrix n n R) = A.map (algebraMap K R)*Y)
    (hZ : derivative (Z : Matrix m m R) = B.map (algebraMap K R)*Z) :
    derivative (directSumUnit Y Z : Matrix (n ⊕ m) (n ⊕ m) R) =
      (Matrix.fromBlocks A 0 0 B).map (algebraMap K R)*directSumUnit Y Z := by
  rw [directSumUnit_val,derivative_fromBlocks,hY,hZ,Matrix.fromBlocks_map]
  simp [Matrix.fromBlocks_multiply]

end
end BinomialPowerSums.DifferentialMatrix
