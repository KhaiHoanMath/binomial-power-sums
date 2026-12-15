import BinomialPowerSums.SeedGaloisOrigin
import BinomialPowerSums.SeedJordanKernel
import BinomialPowerSums.SeedJordanRepresentation

/-!
# Determinants of the local Galois elements

In the alternating family the formal turn already has determinant
`-1` for exponents congruent to four or six modulo eight. In particular
the full representation in those cases cannot take values in the
special orthogonal group.
-/

namespace BinomialPowerSums.SeedGalois

open Module Finset TensorChains SeedJordan
noncomputable section
set_option maxHeartbeats 650000

variable {n r : ℕ} {h : Fin r → ℕ} {χ : Fin r → ℂ}
  {A : Matrix (Fin n) (Fin n) ℂ}

/-- A permutation supported on the diagonal and strictly decreasing
steps in a height function must be the identity. -/
private theorem det_by_height {ι : Type} [Fintype ι] [DecidableEq ι]
    (H : ι → ℕ) (M : Matrix ι ι ℂ)
    (hM : ∀ i j, M i j ≠ 0 → i = j ∨ H i < H j) :
    M.det = ∏ i, M i i := by
  classical
  rw [Matrix.det_apply]
  refine (Finset.sum_eq_single 1 ?_ ?_).trans ?_
  · intro σ _ hσ
    have hz : ∃ i, M (σ i) i = 0 := by
      by_contra! h
      have hle (i : ι) (_ : i ∈ univ) : H (σ i) ≤ H i := by
        rcases hM _ _ (h i) with he | hl
        · rw [he]
        · exact hl.le
      have hsame := (sum_eq_sum_iff_of_le hle).mp (Equiv.sum_comp σ H)
      apply hσ
      apply Equiv.ext
      intro i
      exact (hM _ _ (h i)).resolve_right (not_lt.mpr (hsame i (mem_univ _)).ge)
    obtain ⟨i,hi⟩ := hz
    have hp : ∏ j, M (σ j) j = 0 := by
      apply Finset.prod_eq_zero (mem_univ i)
      exact hi
    rw [hp, smul_zero]
  · simp
  · simp

theorem MatrixBlocks.determinant (hA : MatrixBlocks A h χ) :
    A.det = ∏ j, χ j ^ h j := by
  classical
  obtain ⟨w,hw⟩ := hA
  let M := LinearMap.toMatrix w w A.mulVecLin
  have hm (i : Index h) (j : Fin r) (k : Fin (h j)) :
      M i ⟨j,k⟩ = χ j * (if ⟨j,k⟩ = i then 1 else 0) +
        if hp : 0 < k.val then
          if (⟨j,⟨k.val-1,by omega⟩⟩ : Index h) = i then 1 else 0 else 0 := by
    dsimp only [M]
    rw [LinearMap.toMatrix_apply]
    change w.repr (A.mulVec (w ⟨j,k⟩)) i = _
    rw [hw, map_add, map_smul, Basis.repr_self, Finsupp.add_apply, Finsupp.smul_apply,
      Finsupp.single_apply, smul_eq_mul]
    split_ifs <;> simp [*]
  have hdiag (i : Index h) : M i i = χ i.1 := by
    obtain ⟨j,k⟩ := i
    rw [hm, if_pos rfl, mul_one]
    split
    · next hp =>
      rw [if_neg (by
        intro he
        have hh := congrArg (fun i : Index h => i.2.val) he
        dsimp only at hh
        omega), add_zero]
    · rw [add_zero]
  have hstep (i k : Index h) (hne : M i k ≠ 0) : i = k ∨ i.2.val < k.2.val := by
    obtain ⟨j,k⟩ := k
    rw [hm] at hne
    by_cases hsame : (⟨j,k⟩ : Index h) = i
    · exact Or.inl hsame.symm
    rw [if_neg hsame, mul_zero, zero_add] at hne
    split at hne
    · next hp =>
      split at hne
      · next he =>
        subst i
        right
        dsimp
        omega
      · contradiction
    · contradiction
  have he : A.det = M.det := by
    rw [show M = _ from rfl, LinearMap.det_toMatrix]
    exact (LinearMap.det_toLin' A).symm
  rw [he,det_by_height (fun i : Index h => i.2.val) M hstep]
  simp only [hdiag, Fintype.prod_sigma, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem MatrixBlocks.ordinary_det
    (hA : MatrixBlocks A (@ordinaryHeight r) (fun _ => 1)) : A.det = 1 := by
  simp [hA.determinant]

private def signs (r : ℕ) : ℂ := ∏ j ∈ range (r/2), ((-1 : ℂ)^j)^(r-1-2*j)

private theorem signs_step (r : ℕ) :
    signs (r+2) = signs r * ((-1 : ℂ)^(r/2))^((r+2)-1-2*(r/2)) := by
  rw [signs, show (r+2)/2=r/2+1 by omega, prod_range_succ, signs]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  have := mem_range.mp hj
  rw [show r+2-1-2*j = r-1-2*j+2 by omega, pow_add, ← pow_mul _ j 2, mul_comm j 2,
    pow_mul _ 2 j, neg_one_sq, one_pow, mul_one]

private theorem signs_four (r : ℕ) :
    signs (r+4) = signs r * (if r % 2 = 0 then -1 else 1) := by
  rw [show r+4 = r+2+2 from rfl, signs_step, signs_step,
    show (r+2)/2=r/2+1 by omega, pow_succ]
  by_cases hr : r % 2 = 0
  · rw [if_pos hr, show r+2-1-2*(r/2)=1 by omega,
      show r+2+2-1-2*(r/2+1)=1 by omega, pow_one, pow_one]
    rcases neg_one_pow_eq_or ℂ (r/2) with he|he <;> rw [he] <;> ring
  · rw [if_neg hr, show r+2-1-2*(r/2)=2 by omega,
      show r+2+2-1-2*(r/2+1)=2 by omega]
    rcases neg_one_pow_eq_or ℂ (r/2) with he|he <;> rw [he] <;> ring

private theorem signs_eight (r : ℕ) : signs (r+8) = signs r := by
  rw [show r+8 = r+4+4 from rfl, signs_four, signs_four, show (r+4)%2 = r%2 by omega]
  split <;> ring

private theorem signs_eq (r : ℕ) : signs r = if r%8 = 4 ∨ r%8 = 6 then -1 else 1 := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
    by_cases hr : r < 8
    · interval_cases r <;> norm_num [signs, prod_range_succ]
    have he := signs_eight (r-8)
    rw [Nat.sub_add_cancel (by omega)] at he
    rw [he, ih (r-8) (by omega), show (r-8)%8 = r%8 by omega]

/-- The exact determinant in the original alternating parameter. -/
theorem MatrixBlocks.alternating_det
    (hA : MatrixBlocks A (@alternatingHeight r) (fun j => (-1 : ℂ)^j.val)) :
    A.det = if r%8 = 4 ∨ r%8 = 6 then -1 else 1 := by
  rw [hA.determinant, ← signs_eq, signs]
  unfold alternatingHeight
  rw [Fin.prod_univ_eq_prod_range (fun j => ((-1 : ℂ)^j)^(r-1-2*j)) r]
  symm
  apply Finset.prod_subset (range_mono (by omega))
  intro j _ hj
  rw [mem_range] at hj
  rw [show r-1-2*j = 0 by omega, pow_zero]

end
end BinomialPowerSums.SeedGalois

namespace BinomialPowerSums.SeedGalois

open FifthComplex SeedJordan
open scoped Differential RatFunc
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] parameter signedAlgebra signedDifferential
  signedDifferentialAlgebra signedTower
attribute [local instance 2300] signedModule
attribute [local instance 2301] signedSMul
attribute [local instance] Frame.baseAlgebra Frame.inclusionAlgebra Frame.baseTower
  Frame.differential Frame.differentialAlgebra Frame.constantAlgebra Frame.constantTower
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- For exponents four and six modulo eight the actual alternating
differential Galois image contains a matrix of determinant minus one.
In particular its determinant character is nontrivial. -/
theorem alternating_negative_determinant (r : ℕ) (hr : 2 ≤ r)
    (hmod : r%8 = 4 ∨ r%8 = 6) :
    ∃ σ, ((alternatingFrame r hr).closed.actionMatrix σ).det = -1 := by
  obtain ⟨σ,hσ⟩ := (alternating_galois r hr).local_element
  exact ⟨σ,hσ.alternating_det.trans (if_pos hmod)⟩

end
end BinomialPowerSums.SeedGalois
