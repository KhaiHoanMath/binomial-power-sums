import BinomialPowerSums.DifferentialSolutionRing
import Mathlib.Data.Matrix.Block
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra

/-!
# Fundamental matrices for inhomogeneous systems

An actual fundamental matrix for a homogeneous system and columns solving
inhomogeneous equations form an invertible triangular fundamental matrix.
Its generated field is exactly the old fundamental field with those columns
adjoined. No independence or Galois-group hypothesis enters the construction.
-/

namespace BinomialPowerSums.DifferentialMatrix

open scoped Differential
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
set_option backward.isDefEq.respectTransparency false

variable {K S m n : Type*} [Field K] [Field S] [Algebra K S]
  [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- Adjoin inhomogeneous columns by an upper triangular invertible matrix. -/
def affineUnit (Y : (Matrix m m S)ˣ) (U : Matrix m n S) :
    (Matrix (m ⊕ n) (m ⊕ n) S)ˣ where
  val := Matrix.fromBlocks Y U 0 1
  inv := Matrix.fromBlocks (↑Y⁻¹) (-((↑Y⁻¹ : Matrix m m S)*U)) 0 1
  val_inv := by
    simp only [Matrix.fromBlocks_multiply,Matrix.mul_zero,Matrix.zero_mul,
      Matrix.mul_one,Matrix.one_mul,add_zero,zero_add,Matrix.mul_neg,
      ← Matrix.mul_assoc,Units.mul_inv,neg_add_cancel,neg_zero,Matrix.fromBlocks_one]
  inv_val := by
    simp only [Matrix.fromBlocks_multiply,Matrix.mul_zero,Matrix.zero_mul,
      Matrix.mul_one,add_zero,zero_add,Units.inv_mul,
      add_neg_cancel,Matrix.fromBlocks_one]

/-- The augmented matrix generates exactly the homogeneous coordinates
and the specified inhomogeneous columns. -/
theorem affineUnit_generated_field (Y : (Matrix m m S)ˣ) (U : Matrix m n S) :
    IntermediateField.adjoin K (Set.range (coordinates (affineUnit Y U))) =
      IntermediateField.adjoin K (Set.range (coordinates Y)) ⊔
        IntermediateField.adjoin K (Set.range fun p : m × n ↦ U p.1 p.2) := by
  let T : IntermediateField K S :=
    IntermediateField.adjoin K (Set.range (coordinates Y)) ⊔
      IntermediateField.adjoin K (Set.range fun p : m × n ↦ U p.1 p.2)
  have hl : IntermediateField.adjoin K (Set.range (coordinates Y)) ≤ T := le_sup_left
  have hr : IntermediateField.adjoin K
      (Set.range fun p : m × n ↦ U p.1 p.2) ≤ T := le_sup_right
  have hY (i : (m × m) ⊕ (m × m)) : coordinates Y i ∈ T :=
    hl (IntermediateField.subset_adjoin K _ ⟨i,rfl⟩)
  have hU (i : m) (j : n) : U i j ∈ T :=
    hr (IntermediateField.subset_adjoin K _ ⟨(i,j),rfl⟩)
  apply le_antisymm
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨p,rfl⟩
    change coordinates (affineUnit Y U) p ∈ T
    rcases p with ⟨i,j⟩ | ⟨i,j⟩ <;> cases i <;> cases j
    · exact hY (.inl (_,_))
    · exact hU _ _
    · exact T.zero_mem
    · change (1 : Matrix n n S) _ _ ∈ T
      rw [Matrix.one_apply]
      split_ifs <;> simp
    · exact hY (.inr (_,_))
    · change (-((↑Y⁻¹ : Matrix m m S)*U)) _ _ ∈ T
      rw [Matrix.neg_apply,Matrix.mul_apply]
      exact T.neg_mem (T.sum_mem fun k _ ↦ T.mul_mem (hY (.inr (_,k))) (hU k _))
    · exact T.zero_mem
    · change (1 : Matrix n n S) _ _ ∈ T
      rw [Matrix.one_apply]
      split_ifs <;> simp
  · apply sup_le
    · apply IntermediateField.adjoin_le_iff.mpr
      rintro _ ⟨p,rfl⟩
      rcases p with ⟨i,j⟩ | ⟨i,j⟩
      · exact IntermediateField.subset_adjoin K _
          ⟨.inl (.inl i,.inl j),rfl⟩
      · exact IntermediateField.subset_adjoin K _
          ⟨.inr (.inl i,.inl j),rfl⟩
    · apply IntermediateField.adjoin_le_iff.mpr
      rintro _ ⟨⟨i,j⟩,rfl⟩
      exact IntermediateField.subset_adjoin K _ ⟨.inl (.inl i,.inr j),rfl⟩

variable [Differential S]

/-- The same augmentation converts the inhomogeneous equations to one
homogeneous matrix equation over the original base field. -/
theorem affineUnit_equation (A : Matrix m m K) (B : Matrix m n K)
    (Y : (Matrix m m S)ˣ) (U : Matrix m n S)
    (hY : derivative (Y : Matrix m m S) = A.map (algebraMap K S)*Y)
    (hU : (fun i j ↦ (U i j)′) = A.map (algebraMap K S)*U+B.map (algebraMap K S)) :
    derivative (affineUnit Y U : Matrix (m ⊕ n) (m ⊕ n) S) =
      (Matrix.fromBlocks A B (0 : Matrix n m K) 0).map (algebraMap K S)*
        (affineUnit Y U : Matrix (m ⊕ n) (m ⊕ n) S) := by
  have hd : derivative (affineUnit Y U : Matrix (m ⊕ n) (m ⊕ n) S) =
      Matrix.fromBlocks (derivative (Y : Matrix m m S)) (fun i j ↦ (U i j)′)
        (0 : Matrix n m S) 0 := by
    ext i j
    cases i <;> cases j <;> simp [affineUnit,derivative,Matrix.fromBlocks,Matrix.one_apply]
    split_ifs <;> simp
  rw [hd,hY,hU]
  simp only [affineUnit,Matrix.fromBlocks_map,Matrix.map_zero,map_zero,
    Matrix.fromBlocks_multiply,Matrix.mul_zero,Matrix.zero_mul,
    Matrix.mul_one,add_zero]

end
end BinomialPowerSums.DifferentialMatrix
