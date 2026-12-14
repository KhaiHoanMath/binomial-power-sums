import BinomialPowerSums.QuarticOrthogonalCoordinates
import BinomialPowerSums.QuarticOriginTranslationMatrices
import BinomialPowerSums.QuarticGaloisFixedField
import BinomialPowerSums.SeedOrthogonalThreeContinuation

/-!
# The actual quartic action in split orthogonal coordinates

The normalized action remains faithful and irreducible, has the same
determinant character, and contains the entire upper root group.
-/

namespace BinomialPowerSums.QuarticSolutionField

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

theorem normalizedMatrix_originTranslation (t : ℂ) :
    normalizedMatrix (originTranslation t) = SeedOrthogonalThreeContinuation.upper t := by
  rw [normalizedMatrix,actionMatrix_originTranslation]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [coordinateFrame,coordinateFrameInverse,originTranslationMatrix,
      SeedOrthogonalThreeContinuation.upper,Matrix.mul_apply,Fin.sum_univ_succ]
  all_goals ring

theorem normalizedMatrix_determinant (σ : Automorphism) :
    (normalizedMatrix σ).det = (actionMatrix σ).det := by
  rw [normalizedMatrix,Matrix.det_mul,Matrix.det_mul]
  calc
    _ = (actionMatrix σ).det * (coordinateFrame.det*coordinateFrameInverse.det) := by ring
    _ = _ := by rw [← Matrix.det_mul,coordinateFrame_mul_inverse,Matrix.det_one,mul_one]

theorem coordinateFrame_intertwines (σ : Automorphism) :
    coordinateFrame * normalizedMatrix σ = actionMatrix σ * coordinateFrame := by
  rw [normalizedMatrix]
  calc
    _ = (coordinateFrame*coordinateFrameInverse)*actionMatrix σ*coordinateFrame := by
      noncomm_ring
    _ = _ := by rw [coordinateFrame_mul_inverse,one_mul]

/-- Irreducibility is transported along the explicit constant change of basis. -/
theorem normalizedRepresentation_irreducible (S : Submodule ℂ QuarticVector)
    (hS : ∀ σ : Automorphism, ∀ c ∈ S, (normalizedMatrix σ).mulVec c ∈ S) :
    S = ⊥ ∨ S = ⊤ := by
  let T : QuarticVector →ₗ[ℂ] QuarticVector := Matrix.toLin' coordinateFrame
  have hT : Function.Injective T := by
    intro x y h
    have he := congrArg (fun v => coordinateFrameInverse.mulVec v) h
    change coordinateFrameInverse.mulVec (coordinateFrame.mulVec x) =
      coordinateFrameInverse.mulVec (coordinateFrame.mulVec y) at he
    simpa only [Matrix.mulVec_mulVec,coordinateFrame_inverse_mul,Matrix.one_mulVec] using he
  let W := S.map T
  have hW : ∀ σ : Automorphism, ∀ c ∈ W, (actionMatrix σ).mulVec c ∈ W := by
    intro σ c hc
    obtain ⟨d,hd,rfl⟩ := Submodule.mem_map.mp hc
    apply Submodule.mem_map.mpr
    refine ⟨(normalizedMatrix σ).mulVec d,hS σ d hd,?_⟩
    change coordinateFrame.mulVec ((normalizedMatrix σ).mulVec d) =
      (actionMatrix σ).mulVec (coordinateFrame.mulVec d)
    rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,coordinateFrame_intertwines]
  rcases representation_irreducible W hW with hb | ht
  · left
    apply le_bot_iff.mp
    intro c hc
    rw [Submodule.mem_bot]
    apply hT
    have hm : T c ∈ W := Submodule.mem_map.mpr ⟨c,hc,rfl⟩
    rw [hb,Submodule.mem_bot] at hm
    simpa only [map_zero] using hm
  · right
    apply top_unique
    intro c _
    have hm : T c ∈ W := by rw [ht]; exact Submodule.mem_top
    obtain ⟨d,hd,he⟩ := Submodule.mem_map.mp hm
    exact (hT he) ▸ hd

end
end BinomialPowerSums.QuarticSolutionField
