import BinomialPowerSums.QuarticOrthogonalAutomorphisms
import BinomialPowerSums.QuarticOriginTranslations
import Mathlib.Tactic.NoncommRing

/-!
# Split orthogonal coordinates for the actual quartic Galois action

The regular origin unipotent forces the shape of the symmetric Gram
matrix. An explicit constant change of basis identifies its isometry
group with the split three-dimensional orthogonal group.
-/

namespace BinomialPowerSums.QuarticSolutionField

noncomputable section
set_option backward.isDefEq.respectTransparency false

abbrev QuarticVector := Fin 3 → ℂ
abbrev QuarticMatrix := Matrix (Fin 3) (Fin 3) ℂ

def splitGram : QuarticMatrix := !![0,0,1;0,-1,0;1,0,0]
def gramHead : ℂ := QuarticOrthogonal.Solutions.complexGram 0 0
def gramCross : ℂ := QuarticOrthogonal.Solutions.complexGram 0 2

theorem gram_normal_form : QuarticOrthogonal.Solutions.complexGram =
    !![gramHead,gramCross/2,gramCross;gramCross/2,-gramCross,0;gramCross,0,0] := by
  let B := QuarticOrthogonal.Solutions.complexGram
  have h := actionMatrix_orthogonal originTurn
  rw [actionMatrix_originTurn] at h
  have h00 := congrArg (fun M : QuarticMatrix => M 0 0) h
  have h01 := congrArg (fun M : QuarticMatrix => M 0 1) h
  have h02 := congrArg (fun M : QuarticMatrix => M 0 2) h
  have h12 := congrArg (fun M : QuarticMatrix => M 1 2) h
  have hs (i j : Fin 3) : B i j = B j i :=
    QuarticOrthogonal.Solutions.complexGram_symmetric i j
  norm_num [originMatrix,Matrix.mul_apply,Matrix.transpose_apply,Fin.sum_univ_succ,
    Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail,Matrix.of_apply]
    at h00 h01 h02 h12
  change B 0 0 + B 1 0 + (B 0 1 + B 1 1) = B 0 0 at h00
  have b12 : B 1 2 = 0 := by linear_combination h02
  have b22 : B 2 2 = 0 := by linear_combination h12
  have b11 : B 1 1 = -B 0 2 := by
    linear_combination h01-b12
  have b01 : B 0 1 = B 0 2/2 := by
    rw [hs 1 0] at h00
    linear_combination (h00-b11)/2
  ext i j
  fin_cases i <;> fin_cases j
  all_goals first | rfl | exact b01 | exact b11 | exact b12 | exact b22 |
    exact (hs _ _).trans b01 | exact (hs _ _).trans b12 | exact hs _ _

theorem gram_determinant : QuarticOrthogonal.Solutions.complexGram.det = gramCross^3 := by
  rw [gram_normal_form,Matrix.det_fin_three]
  simp
  ring

theorem gramCross_ne_zero : gramCross ≠ 0 := by
  intro h
  have hn := QuarticOrthogonal.Solutions.complexGram_determinant_ne_zero
  rw [gram_determinant,h,zero_pow (by decide : 3 ≠ 0)] at hn
  exact hn rfl

def coordinateFrame : QuarticMatrix :=
  !![0,0,1;0,1,0;1,-1/2,-gramHead/(2*gramCross)]

def coordinateFrameInverse : QuarticMatrix :=
  !![gramHead/(2*gramCross),1/2,1;0,1,0;1,0,0]

theorem coordinateFrame_mul_inverse : coordinateFrame*coordinateFrameInverse = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [coordinateFrame,coordinateFrameInverse,Matrix.mul_apply,Fin.sum_univ_succ]
  all_goals ring

theorem coordinateFrame_inverse_mul : coordinateFrameInverse*coordinateFrame = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [coordinateFrame,coordinateFrameInverse,Matrix.mul_apply,Fin.sum_univ_succ]
  all_goals ring

def coordinateFrameUnit : QuarticMatrixˣ :=
  ⟨coordinateFrame,coordinateFrameInverse,
    coordinateFrame_mul_inverse,coordinateFrame_inverse_mul⟩

theorem coordinateFrame_gram :
    coordinateFrame.transpose * QuarticOrthogonal.Solutions.complexGram * coordinateFrame =
      gramCross • splitGram := by
  rw [gram_normal_form]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [coordinateFrame,splitGram,Matrix.mul_apply,Matrix.transpose_apply,Fin.sum_univ_succ]
  all_goals field_simp [gramCross_ne_zero]
  all_goals ring

def normalizedRepresentation : Automorphism →* QuarticMatrixˣ where
  toFun σ := coordinateFrameUnit⁻¹ * representation σ * coordinateFrameUnit
  map_one' := by simp
  map_mul' σ τ := by simp [map_mul,mul_assoc]

def normalizedMatrix (σ : Automorphism) : QuarticMatrix :=
  coordinateFrameInverse * actionMatrix σ * coordinateFrame

theorem normalizedRepresentation_coe (σ : Automorphism) :
    (normalizedRepresentation σ : QuarticMatrix) = normalizedMatrix σ := rfl

theorem normalizedRepresentation_injective : Function.Injective normalizedRepresentation := by
  intro σ τ h
  apply representation_injective
  exact mul_left_cancel (mul_right_cancel h)

theorem normalizedMatrix_orthogonal (σ : Automorphism) :
    (normalizedMatrix σ).transpose * splitGram * normalizedMatrix σ = splitGram := by
  have he : (normalizedMatrix σ).transpose *
      (coordinateFrame.transpose * QuarticOrthogonal.Solutions.complexGram * coordinateFrame) *
        normalizedMatrix σ =
      coordinateFrame.transpose * QuarticOrthogonal.Solutions.complexGram * coordinateFrame := by
    rw [normalizedMatrix,Matrix.transpose_mul,Matrix.transpose_mul]
    calc
      _ = coordinateFrame.transpose * (actionMatrix σ).transpose *
          (coordinateFrameInverse.transpose*coordinateFrame.transpose) *
          QuarticOrthogonal.Solutions.complexGram *
          (coordinateFrame*coordinateFrameInverse) * actionMatrix σ * coordinateFrame := by
            noncomm_ring
      _ = coordinateFrame.transpose *
          ((actionMatrix σ).transpose * QuarticOrthogonal.Solutions.complexGram *
            actionMatrix σ) * coordinateFrame := by
          have ht : coordinateFrameInverse.transpose * coordinateFrame.transpose = 1 := by
            rw [← Matrix.transpose_mul,coordinateFrame_mul_inverse,Matrix.transpose_one]
          rw [ht,coordinateFrame_mul_inverse]
          noncomm_ring
      _ = _ := by rw [actionMatrix_orthogonal]
  rw [coordinateFrame_gram] at he
  simp only [Matrix.mul_smul,Matrix.smul_mul] at he
  apply Matrix.ext
  intro i j
  exact mul_left_cancel₀ gramCross_ne_zero (congrArg (fun M : QuarticMatrix => M i j) he)

end
end BinomialPowerSums.QuarticSolutionField
