import BinomialPowerSums.SeedBlocksOrbit
import BinomialPowerSums.SeedJordanPowers
import BinomialPowerSums.SeedGaloisSubgroup

/-!
# The one-dimensional image of the last nonzero variation

The powers of the squared turn give an explicit filtration by chain
height. In particular the top power has rank one for either family.
-/

namespace BinomialPowerSums.SeedGalois
open Module TensorChains SeedJordan UnipotentOrbit
open FifthComplex (K)
open scoped Differential RatFunc
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] FifthComplex.parameter
attribute [local instance] Frame.baseAlgebra Frame.inclusionAlgebra Frame.baseTower
  Frame.differential Frame.differentialAlgebra Frame.constantAlgebra Frame.constantTower
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {n r : ℕ} {h : Fin r → ℕ} {χ : Fin r → ℂ}
  {A : Matrix (Fin n) (Fin n) ℂ}

def squareDelta (A : Matrix (Fin n) (Fin n) ℂ) : End ℂ (Fin n → ℂ) :=
  Matrix.toLinAlgEquiv' (A^2-1)

/-- Keep the chain-end coefficients in the square-index calculation. -/
theorem MatrixBlocks.square_basis (hA : MatrixBlocks A h χ) (hχ : ∀ j, χ j ^ 2 = 1) :
    ∃ w : Basis (Index h) ℂ (Fin n → ℂ),
      (∀ i, ∃ c : ℂ, c ≠ 0 ∧ (squareDelta A ^ i.2.val) (w i) =
        c • w ⟨i.1,⟨0, Nat.zero_lt_of_lt i.2.isLt⟩⟩) ∧
      (∀ j (hj : 0 < h j), A.mulVec (w ⟨j,⟨0,hj⟩⟩) = χ j • w ⟨j,⟨0,hj⟩⟩) ∧
      (∀ i, ∀ m, i.2.val < m → (squareDelta A ^ m) (w i) = 0) := by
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
      have hc : D^k * A = A * D^k :=
        ((show Commute D A from ((Commute.refl A).pow_left 2).sub_left
          (Commute.one_left A)).pow_left k).eq
      rw [pow_succ, ← Matrix.mulVec_mulVec, hstep, Matrix.mulVec_add, Matrix.mulVec_smul,
        Matrix.mulVec_mulVec, hc, ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hzero,
        smul_smul, smul_smul, ← add_smul]
      congr 1
      ring
  have hp (m : ℕ) (x) : (squareDelta A ^ m) x = (D^m).mulVec x := by
    rw [squareDelta,← map_pow]
    rfl
  refine ⟨w,?_,hzero,?_⟩
  · rintro ⟨j,k,hk⟩
    have hne : χ j ≠ 0 := fun hz => by have hh := hχ j; simp [hz] at hh
    exact ⟨_,pow_ne_zero k (mul_ne_zero (by norm_num : (2:ℂ) ≠ 0) hne),
      (hp k _).trans (htop j k hk)⟩
  · rintro ⟨j,k,hk⟩ m hm
    change k < m at hm
    have hbot : D.mulVec (w ⟨j,⟨0,by omega⟩⟩) = 0 := by
      dsimp only [D]
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, pow_two, ← Matrix.mulVec_mulVec, hzero,
        Matrix.mulVec_smul, hzero, smul_smul, ← pow_two, hχ, one_smul, sub_self]
    rw [hp,show m = (m-(k+1)) + (1+k) by omega,pow_add,← Matrix.mulVec_mulVec,
      pow_add,pow_one,← Matrix.mulVec_mulVec,htop,Matrix.mulVec_smul,hbot,smul_zero,
      Matrix.mulVec_zero]

theorem MatrixBlocks.square_line (hA : MatrixBlocks A h χ) (hχ : ∀ j, χ j ^ 2 = 1)
    (s : Fin r) (hs : 0 < h s) (hm : ∀ j, j ≠ s → h j < h s) :
    ∃ v : Fin n → ℂ, v ≠ 0 ∧ ∀ x, ∃ c : ℂ, (squareDelta A ^ (h s - 1)) x = c • v := by
  obtain ⟨w,hw,_,hz⟩ := hA.square_basis hχ
  let v := w ⟨s,⟨0,hs⟩⟩
  refine ⟨v,w.ne_zero _,fun x => ?_⟩
  have hi (i : Index h) : (squareDelta A ^ (h s - 1)) (w i) ∈ ℂ ∙ v := by
    obtain ⟨j,k,hk⟩ := i
    by_cases hj : j = s
    · subst j
      rcases show k = h s - 1 ∨ k < h s - 1 by omega with he|hl
      · obtain ⟨c,_,hc⟩ := hw ⟨s,⟨k,hk⟩⟩
        rw [← he]
        exact Submodule.mem_span_singleton.mpr ⟨c,hc.symm⟩
      rw [hz _ _ hl]
      exact Submodule.zero_mem _
    have hlt := hm j hj
    rw [hz _ _ (show k < h s - 1 by omega)]
    exact Submodule.zero_mem _
  rw [← w.sum_repr x,map_sum]
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp
    (Submodule.sum_mem (ℂ ∙ v) (t := Finset.univ) (fun i _ =>
      Submodule.smul_mem _ (w.repr x i) (hi i)))
  simp only [map_smul]
  exact ⟨c,hc.symm⟩

variable {E : Type} [Field E] [Algebra K E] [Algebra ℂ E] [Differential E]
  [IsScalarTower ℂ K E] [DifferentialAlgebra K E] {B : Frame n E}

theorem GaloisProperties.topPower (hb : GaloisProperties B h χ) (hχ : ∀ j, χ j ^ 2 = 1)
    (s : Fin r) (hs : 0 < h s) (hm : ∀ j, j ≠ s → h j < h s) :
    TopPower B.image (h s-1) := by
  obtain ⟨σ,hσ⟩ := hb.local_element
  obtain ⟨hz,hne⟩ := hσ.square_index hχ s hs
    (fun j => if he : j = s then by rw [he] else (hm j he).le)
  obtain ⟨v,hv,hline⟩ := hσ.square_line hχ s hs hm
  let u := B.closed.linearAction (σ^2)
  have he : (u.toLinearMap - 1 : End ℂ (Fin n → ℂ)) =
      squareDelta (B.closed.actionMatrix σ) := by
    rw [squareDelta,map_sub,map_one]
    congr 1
    change Matrix.toLinAlgEquiv' (B.closed.actionMatrix (σ^2)) = _
    rw [pow_two,B.closed.actionMatrix_mul,pow_two]
  refine ⟨u,⟨σ^2,rfl⟩,⟨h s,?_⟩,v,hv,?_,?_⟩
  · rw [he,squareDelta,← map_pow,hz,map_zero]
  · rw [he,squareDelta,← map_pow]
    exact fun hh => hne (Matrix.toLinAlgEquiv'.injective (hh.trans (map_zero _).symm))
  · rw [he]
    exact hline

end
end BinomialPowerSums.SeedGalois
