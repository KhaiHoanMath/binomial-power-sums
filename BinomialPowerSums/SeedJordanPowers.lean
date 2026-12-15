import BinomialPowerSums.SeedJordanKernel
import BinomialPowerSums.SeedJordanRepresentation

/-!
# The square of the turn and its unipotent index

For a Jordan block with eigenvalue ε of square one, the square of the
turn has the same length. In particular the pullback of the alternating
turn is a nonidentity unipotent whenever the exponent is at least three.
-/

namespace BinomialPowerSums.SeedGalois

open Module TensorChains SeedJordan
noncomputable section
set_option maxHeartbeats 600000

variable {n r : ℕ} {h : Fin r → ℕ} {χ : Fin r → ℂ}
  {A : Matrix (Fin n) (Fin n) ℂ}

private theorem commute_square (k : ℕ) :
    (A^2-1)^k * A = A * (A^2-1)^k := by
  have hc : Commute (A^2-1) A := (Commute.refl A).pow_left 2 |>.sub_left (Commute.one_left _)
  exact (hc.pow_left k).eq

/-- Squaring the turn removes both eigenvalue signs.
The nilpotency index of the variation is the largest chain length. -/
theorem MatrixBlocks.square_index (hA : MatrixBlocks A h χ)
    (hχ : ∀ j, χ j ^ 2 = 1) (s : Fin r) (hs : 0 < h s)
    (hmax : ∀ j, h j ≤ h s) :
    (A^2-1)^(h s) = 0 ∧ (A^2-1)^(h s-1) ≠ 0 := by
  obtain ⟨w,hw⟩ := hA
  let D := A^2-1
  have hzero (j : Fin r) (hj : 0 < h j) :
      A.mulVec (w ⟨j,⟨0,hj⟩⟩) = χ j • w ⟨j,⟨0,hj⟩⟩ := by
    simpa using hw j ⟨0,hj⟩
  have hstep (j : Fin r) (k : ℕ) (hk : k+1 < h j) :
      D.mulVec (w ⟨j,⟨k+1,hk⟩⟩) =
        χ j • w ⟨j,⟨k,by omega⟩⟩ + A.mulVec (w ⟨j,⟨k,by omega⟩⟩) := by
    have hsucc : A.mulVec (w ⟨j,⟨k+1,hk⟩⟩) =
        χ j • w ⟨j,⟨k+1,hk⟩⟩ + w ⟨j,⟨k,by omega⟩⟩ := by
      simpa using hw j ⟨k+1,hk⟩
    dsimp only [D]
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, pow_two,
      ← Matrix.mulVec_mulVec, hsucc, Matrix.mulVec_add, Matrix.mulVec_smul, hsucc,
      smul_add, smul_smul, ← pow_two, hχ, one_smul]
    abel
  have htop (j : Fin r) (k : ℕ) (hk : k < h j) :
      (D ^ k).mulVec (w ⟨j,⟨k,hk⟩⟩) =
        (2 * χ j)^k • w ⟨j,⟨0,by omega⟩⟩ := by
    induction k with
    | zero => rw [pow_zero, Matrix.one_mulVec, pow_zero, one_smul]
    | succ k ih =>
      have hc : D^k * A = A * D^k := commute_square k
      rw [pow_succ, ← Matrix.mulVec_mulVec, hstep, Matrix.mulVec_add, Matrix.mulVec_smul,
        Matrix.mulVec_mulVec, hc, ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hzero,
        smul_smul, smul_smul, ← add_smul]
      congr 1
      ring
  constructor
  · have hz : (D^(h s)).mulVecLin = 0 := by
      apply w.ext
      rintro ⟨j,k,hk⟩
      have hj := hmax j
      change (D^(h s)).mulVec (w ⟨j,⟨k,hk⟩⟩) = 0
      rw [show h s = (h s - (k+1)) + (1+k) by omega, pow_add, ← Matrix.mulVec_mulVec,
        pow_add, pow_one, ← Matrix.mulVec_mulVec, htop, Matrix.mulVec_smul]
      have hb : D.mulVec (w ⟨j,⟨0,by omega⟩⟩) = 0 := by
        dsimp only [D]
        rw [Matrix.sub_mulVec, Matrix.one_mulVec, pow_two, ← Matrix.mulVec_mulVec, hzero,
          Matrix.mulVec_smul, hzero, smul_smul, ← pow_two, hχ, one_smul, sub_self]
      rw [hb, smul_zero, Matrix.mulVec_zero]
    apply Matrix.ext_of_mulVec_single
    intro i
    rw [Matrix.zero_mulVec]
    exact congrArg (fun T : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ) => T (Pi.single i 1)) hz
  · intro he
    have ht := htop s (h s-1) (by omega)
    have he' : D^(h s-1) = 0 := he
    rw [he', Matrix.zero_mulVec] at ht
    have hc : χ s ≠ 0 := fun h => by have hh := hχ s; simp [h] at hh
    exact smul_ne_zero (pow_ne_zero _ (mul_ne_zero (by norm_num) hc))
      (w.ne_zero _) ht.symm

theorem MatrixBlocks.square_ne (hA : MatrixBlocks A h χ)
    (hχ : ∀ j, χ j ^ 2 = 1) (s : Fin r) (hs : 2 ≤ h s)
    (hmax : ∀ j, h j ≤ h s) : A^2 ≠ 1 := by
  intro he
  apply (hA.square_index hχ s (by omega) hmax).2
  rw [he,sub_self,zero_pow (by omega : h s-1 ≠ 0)]

theorem MatrixBlocks.ordinary_square_index (hr : 2 ≤ r)
    (hA : MatrixBlocks A (@ordinaryHeight r) (fun _ => 1)) :
    (A^2-1)^(r-1) = 0 ∧ (A^2-1)^(r-2) ≠ 0 := by
  let s : Fin r := ⟨0,by omega⟩
  have he : ordinaryHeight s = r-1 := by simp [ordinaryHeight,s]
  have hx := hA.square_index (fun _ => one_pow _) s (by rw [he]; omega) (by
    intro j
    rw [he, ordinaryHeight]
    split <;> omega)
  rw [he,show r-1-1=r-2 by omega] at hx
  exact hx

theorem MatrixBlocks.alternating_square_index (hr : 2 ≤ r)
    (hA : MatrixBlocks A (@alternatingHeight r) (fun j => (-1 : ℂ)^j.val)) :
    (A^2-1)^(r-1) = 0 ∧ (A^2-1)^(r-2) ≠ 0 := by
  let s : Fin r := ⟨0,by omega⟩
  have he : alternatingHeight s = r-1 := by simp [alternatingHeight,s]
  have hx := hA.square_index (fun j => by rw [← pow_mul, mul_comm j.val, pow_mul, neg_one_sq,
    one_pow]) s (by rw [he]; omega) (by
      intro j
      rw [he, alternatingHeight]
      omega)
  rw [he,show r-1-1=r-2 by omega] at hx
  exact hx

end
end BinomialPowerSums.SeedGalois
