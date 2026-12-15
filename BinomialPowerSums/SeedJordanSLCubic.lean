import BinomialPowerSums.SeedJordanSL
import BinomialPowerSums.SeedJordanKernel
import BinomialPowerSums.SeedGaloisProperties
import BinomialPowerSums.SeedGaloisUnipotent

/-!
# The two rank-two seed representations

In the cubic cases the displayed Jordan shape gives a nonzero
square-zero variation. The subgroup generation theorem can be applied
directly to the representation on the generated solution field.
-/

namespace BinomialPowerSums.SeedGalois

open TensorChains SeedJordan
open FifthComplex (K)
open scoped Differential RatFunc
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] FifthComplex.parameter
attribute [local instance] Frame.baseAlgebra Frame.inclusionAlgebra Frame.baseTower
  Frame.differential Frame.differentialAlgebra Frame.constantAlgebra Frame.constantTower
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {n r : ℕ} {h : Fin r → ℕ} {χ : Fin r → ℂ}
  {A : Matrix (Fin n) (Fin n) ℂ}

/-- One block of size two and no other blocks. -/
theorem MatrixBlocks.square_zero (hA : MatrixBlocks A h χ) (s : Fin r)
    (hs : h s = 2) (hχ : χ s = 1) (hoff : ∀ i, i ≠ s → h i = 0) :
    A - 1 ≠ 0 ∧ (A - 1)^2 = 0 := by
  obtain ⟨w,hw⟩ := hA
  let j : Index h := ⟨s,⟨0,by omega⟩⟩
  let k : Index h := ⟨s,⟨1,by omega⟩⟩
  have hj : (A-1).mulVec (w j) = 0 := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, hw, hχ, one_smul]
    simp [j]
  have hk : (A-1).mulVec (w k) = w j := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, hw, hχ, one_smul]
    simp [j,k]
  constructor
  · intro he
    rw [he,Matrix.zero_mulVec] at hk
    exact w.ne_zero j hk.symm
  · have hz : ((A-1)^2).mulVecLin = 0 := by
      apply w.ext
      rintro ⟨i,t,ht⟩
      have his : i = s := by
        by_contra hne
        rw [hoff _ hne] at ht
        omega
      subst i
      change ((A-1)^2).mulVec (w ⟨s,⟨t,ht⟩⟩) = 0
      rw [pow_two, ← Matrix.mulVec_mulVec]
      rcases show t = 0 ∨ t = 1 by omega with rfl|rfl
      · rw [hj, Matrix.mulVec_zero]
      · rw [hk, hj]
    apply Matrix.ext_of_mulVec_single
    intro i
    rw [Matrix.zero_mulVec]
    exact congrArg (fun T : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ) => T (Pi.single i 1)) hz

theorem MatrixBlocks.ordinary_cubic (hA : MatrixBlocks A (@ordinaryHeight 3) (fun _ => 1)) :
    A - 1 ≠ 0 ∧ (A - 1)^2 = 0 :=
  hA.square_zero 0 (by decide) rfl (by decide)

theorem MatrixBlocks.alternating_cubic
    (hA : MatrixBlocks A (@alternatingHeight 3) (fun j => (-1 : ℂ)^j.val)) :
    A - 1 ≠ 0 ∧ (A - 1)^2 = 0 :=
  hA.square_zero 0 (by decide) (pow_zero _) (by decide)

variable {E : Type} [Field E] [Algebra K E] [Algebra ℂ E]
  [Differential E] [IsScalarTower ℂ K E] [DifferentialAlgebra K E] {B : Frame 2 E}

/-- The full SL₂ image follows from a determinant calculation and a
one-parameter unipotent subgroup in the solution field. -/
theorem GaloisProperties.full_sl_two (hb : GaloisProperties B h χ)
    (hd : ∀ σ, (B.closed.actionMatrix σ).det = 1)
    (N : Matrix (Fin 2) (Fin 2) ℂ) (hn : N ≠ 0) (hs : N^2 = 0)
    (hu : ∀ t : ℂ, ∃ σ, B.closed.actionMatrix σ = 1 + t • N)
    (P : Matrix (Fin 2) (Fin 2) ℂ) (hp : P.det = 1) :
    ∃ σ, B.closed.actionMatrix σ = P := by
  let G := B.closed.representation.range
  have hI : ∀ S : Submodule ℂ (Fin 2 → ℂ),
      (∀ g ∈ G, ∀ x ∈ S, g.val.mulVec x ∈ S) → S = ⊥ ∨ S = ⊤ := by
    intro S hS
    exact hb.irreducible S (fun σ => hS (B.closed.representation σ) ⟨σ,rfl⟩)
  have hD : ∀ g ∈ G, g.val.det = 1 := by
    rintro _ ⟨σ,rfl⟩
    exact hd σ
  have hU : ∀ t : ℂ, ∃ g ∈ G, g.val = 1 + t • N := by
    intro t
    obtain ⟨σ,hσ⟩ := hu t
    exact ⟨B.closed.representation σ, ⟨σ,rfl⟩, hσ⟩
  obtain ⟨_,⟨σ,rfl⟩,he⟩ := SeedJordanSL.full G hI hD N hn hs hU P hp
  exact ⟨σ,he⟩

/-- For either cubic Jordan pattern only the determinant condition
remains once the frame and its local element have been constructed. -/
theorem GaloisProperties.sl_two_of_det (hb : GaloisProperties B h χ)
    (hd : ∀ σ, (B.closed.actionMatrix σ).det = 1)
    (hshape : ∀ A : Matrix (Fin 2) (Fin 2) ℂ, MatrixBlocks A h χ →
      A - 1 ≠ 0 ∧ (A - 1)^2 = 0)
    (P : Matrix (Fin 2) (Fin 2) ℂ) (hp : P.det = 1) :
    ∃ σ, B.closed.actionMatrix σ = P := by
  obtain ⟨σ,hσ⟩ := hb.local_element
  obtain ⟨hne,hsq⟩ := hshape _ hσ
  exact hb.full_sl_two hd _ hne hsq
    (B.closed.unipotent_line B.closed_generates σ hsq) P hp

theorem GaloisProperties.ordinary_cubic_sl_two
    (hb : GaloisProperties B (@ordinaryHeight 3) (fun _ => 1))
    (hd : ∀ σ, (B.closed.actionMatrix σ).det = 1)
    (P : Matrix (Fin 2) (Fin 2) ℂ) (hp : P.det = 1) :
    ∃ σ, B.closed.actionMatrix σ = P :=
  hb.sl_two_of_det hd (fun _ h => h.ordinary_cubic) P hp

theorem GaloisProperties.alternating_cubic_sl_two
    (hb : GaloisProperties B (@alternatingHeight 3) (fun j => (-1 : ℂ)^j.val))
    (hd : ∀ σ, (B.closed.actionMatrix σ).det = 1)
    (P : Matrix (Fin 2) (Fin 2) ℂ) (hp : P.det = 1) :
    ∃ σ, B.closed.actionMatrix σ = P :=
  hb.sl_two_of_det hd (fun _ h => h.alternating_cubic) P hp

end
end BinomialPowerSums.SeedGalois
