import BinomialPowerSums.DifferentialMatrixField
import Mathlib.Data.Matrix.Block

/-!
# Direct sums of generated fundamental fields

The block diagonal of two fundamental matrices is an actual invertible
fundamental matrix. Its coordinate field is exactly the compositum of
the two coordinate fields.
-/

namespace BinomialPowerSums.DifferentialMatrix

open scoped Differential
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra

variable {K S m n : Type*} [Field K] [Field S] [Algebra K S]
  [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- The direct sum of two invertible fundamental matrices. -/
def blockUnit (Y : (Matrix m m S)ˣ) (Z : (Matrix n n S)ˣ) :
    (Matrix (m ⊕ n) (m ⊕ n) S)ˣ where
  val := Matrix.fromBlocks Y 0 0 Z
  inv := Matrix.fromBlocks (↑Y⁻¹) 0 0 (↑Z⁻¹)
  val_inv := by
    simp only [Matrix.fromBlocks_multiply,Matrix.mul_zero,Matrix.zero_mul,add_zero,zero_add,
      Units.mul_inv,Matrix.fromBlocks_one]
  inv_val := by
    simp only [Matrix.fromBlocks_multiply,Matrix.mul_zero,Matrix.zero_mul,add_zero,zero_add,
      Units.inv_mul,Matrix.fromBlocks_one]

theorem fundamentalField_blockUnit (Y : (Matrix m m S)ˣ) (Z : (Matrix n n S)ˣ) :
    fundamentalField (K := K) (blockUnit Y Z) =
      fundamentalField (K := K) Y ⊔ fundamentalField (K := K) Z := by
  have hl : fundamentalField (K := K) Y ≤ fundamentalField (K := K) Y ⊔ fundamentalField (K := K) Z := le_sup_left
  have hr : fundamentalField (K := K) Z ≤ fundamentalField (K := K) Y ⊔ fundamentalField (K := K) Z := le_sup_right
  apply le_antisymm
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨p,rfl⟩
    rcases p with ⟨i,j⟩ | ⟨i,j⟩ <;> cases i <;> cases j
    · exact hl (coordinate_mem_fundamentalField Y (.inl (_,_)))
    · exact IntermediateField.zero_mem _
    · exact IntermediateField.zero_mem _
    · exact hr (coordinate_mem_fundamentalField Z (.inl (_,_)))
    · exact hl (coordinate_mem_fundamentalField Y (.inr (_,_)))
    · exact IntermediateField.zero_mem _
    · exact IntermediateField.zero_mem _
    · exact hr (coordinate_mem_fundamentalField Z (.inr (_,_)))
  · apply sup_le
    · apply IntermediateField.adjoin_le_iff.mpr
      rintro _ ⟨p,rfl⟩
      rcases p with ⟨i,j⟩ | ⟨i,j⟩
      · exact coordinate_mem_fundamentalField (blockUnit Y Z) (.inl (.inl i,.inl j))
      · exact coordinate_mem_fundamentalField (blockUnit Y Z) (.inr (.inl i,.inl j))
    · apply IntermediateField.adjoin_le_iff.mpr
      rintro _ ⟨p,rfl⟩
      rcases p with ⟨i,j⟩ | ⟨i,j⟩
      · exact coordinate_mem_fundamentalField (blockUnit Y Z) (.inl (.inr i,.inr j))
      · exact coordinate_mem_fundamentalField (blockUnit Y Z) (.inr (.inr i,.inr j))

/-- A tower of two generated fundamental fields is generated over the
bottom field by the direct sum of its two matrices. -/
theorem block_generates_tower {E : Type*} [Field E] [Algebra K E] [Algebra E S]
    [IsScalarTower K E S] (Y : (Matrix m m E)ˣ) (Z : (Matrix n n S)ˣ)
    (hY : IntermediateField.adjoin K (Set.range (coordinates Y)) = ⊤)
    (hZ : IntermediateField.adjoin E (Set.range (coordinates Z)) = ⊤) :
    fundamentalField (K := K) (blockUnit (mapUnit (algebraMap E S) Y) Z) = ⊤ := by
  let P := fundamentalField (K := K) (blockUnit (mapUnit (algebraMap E S) Y) Z)
  have hleft : fundamentalField (K := K) (mapUnit (algebraMap E S) Y) ≤ P := by
    dsimp only [P]
    rw [fundamentalField_blockUnit]
    exact le_sup_left
  have hright : fundamentalField (K := K) Z ≤ P := by
    dsimp only [P]
    rw [fundamentalField_blockUnit]
    exact le_sup_right
  have hbase (a : E) : algebraMap E S a ∈ P := by
    have ha : a ∈ IntermediateField.adjoin K (Set.range (coordinates Y)) := by
      rw [hY]
      trivial
    induction ha using IntermediateField.adjoin_induction with
    | mem a ha =>
      obtain ⟨i,rfl⟩ := ha
      rw [← coordinates_mapUnit]
      exact hleft (coordinate_mem_fundamentalField _ i)
    | algebraMap a =>
      rw [← IsScalarTower.algebraMap_apply K E S]
      exact P.algebraMap_mem a
    | add x y _ _ hx hy => rw [map_add]; exact P.add_mem hx hy
    | mul x y _ _ hx hy => rw [map_mul]; exact P.mul_mem hx hy
    | inv x _ hx => rw [map_inv₀]; exact P.inv_mem hx
  apply top_unique
  intro x hxTop
  clear hxTop
  change x ∈ P
  have hx : x ∈ IntermediateField.adjoin E (Set.range (coordinates Z)) := by
    rw [hZ]
    trivial
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx =>
    obtain ⟨i,rfl⟩ := hx
    exact hright (coordinate_mem_fundamentalField _ i)
  | algebraMap a => exact hbase a
  | add x y _ _ hx hy => exact P.add_mem hx hy
  | mul x y _ _ hx hy => exact P.mul_mem hx hy
  | inv x _ hx => exact P.inv_mem hx

/-- The direct-sum solution ring has the whole tower as its fraction field. -/
theorem block_fractionRing_tower {E : Type*} [Field E] [Algebra K E] [Algebra E S]
    [IsScalarTower K E S] (Y : (Matrix m m E)ˣ) (Z : (Matrix n n S)ˣ)
    (hY : IntermediateField.adjoin K (Set.range (coordinates Y)) = ⊤)
    (hZ : IntermediateField.adjoin E (Set.range (coordinates Z)) = ⊤) :
    IsFractionRing (solutionRing (K := K) (blockUnit (mapUnit (algebraMap E S) Y) Z)) S := by
  apply IsFractionRing.of_field
  intro x
  have hx : x ∈ fundamentalField (K := K)
      (blockUnit (mapUnit (algebraMap E S) Y) Z) := by
    rw [block_generates_tower Y Z hY hZ]
    trivial
  obtain ⟨a,ha,b,hb,he⟩ := IntermediateField.mem_adjoin_iff_div.mp hx
  exact ⟨⟨a,ha⟩,⟨b,hb⟩,he⟩

variable [Differential S]

theorem blockUnit_equation (A : Matrix m m K) (B : Matrix n n K)
    (Y : (Matrix m m S)ˣ) (Z : (Matrix n n S)ˣ)
    (hY : derivative (Y : Matrix m m S) = A.map (algebraMap K S)*Y)
    (hZ : derivative (Z : Matrix n n S) = B.map (algebraMap K S)*Z) :
    derivative (blockUnit Y Z : Matrix (m ⊕ n) (m ⊕ n) S) =
      (Matrix.fromBlocks A 0 0 B).map (algebraMap K S)*blockUnit Y Z := by
  have hd : derivative (blockUnit Y Z : Matrix (m ⊕ n) (m ⊕ n) S) =
      Matrix.fromBlocks (derivative (Y : Matrix m m S)) 0 0
        (derivative (Z : Matrix n n S)) := by
    ext i j
    cases i <;> cases j <;> simp [blockUnit,derivative]
  rw [hd,hY,hZ]
  simp only [blockUnit,Matrix.fromBlocks_map,Matrix.map_zero,map_zero,
    Matrix.fromBlocks_multiply,Matrix.mul_zero,Matrix.zero_mul,add_zero,zero_add]

end
end BinomialPowerSums.DifferentialMatrix
