import BinomialPowerSums.FifthSymplecticSolutions

/-!
# A nondegenerate complex alternating form on the full origin basis

The Gram entries are proved to be complex constants. Nondegeneracy
uses the certified nonzero ordinary Wronskian of the four constructed
solutions, together with the nondegenerate rational concomitant.
-/

namespace BinomialPowerSums.FifthSymplectic.Solutions

open FourthConcomitant
open scoped RatFunc
noncomputable section
attribute [local instance] QuarticJet.Frobenius.baseAlgebra QuarticJet.Frobenius.logBaseAlgebra
set_option backward.isDefEq.respectTransparency false

local instance : Differential E := ⟨QuarticJet.Frobenius.logDerivative⟩

def fieldGram : Matrix (Fin 4) (Fin 4) E :=
  fun i j => pair (originSolution i) (originSolution j)

def complexGram : Matrix (Fin 4) (Fin 4) ℂ :=
  fun i j => Classical.choose (origin_pair_constant i j)

@[simp] theorem complexGram_entry (i j : Fin 4) :
    algebraMap ℂ E (complexGram i j) = fieldGram i j :=
  (Classical.choose_spec (origin_pair_constant i j)).symm

theorem complexGram_map : complexGram.map (algebraMap ℂ E) = fieldGram := by
  ext i j
  exact complexGram_entry i j

theorem ordinary_column_jet (i : Fin 4) :
    FifthFrobenius.Fundamental.ordinaryMatrix.col i = jet (originSolution i) := by
  funext j
  fin_cases j <;> rfl

theorem fieldGram_factor : fieldGram =
    FifthFrobenius.Fundamental.ordinaryMatrix.transpose *
      (extendedPairing E).toMatrix' * FifthFrobenius.Fundamental.ordinaryMatrix := by
  ext i j
  rw [← Matrix.toBilin'_single
    (FifthFrobenius.Fundamental.ordinaryMatrix.transpose *
      (extendedPairing E).toMatrix' * FifthFrobenius.Fundamental.ordinaryMatrix) i j,
    ← Matrix.toBilin'_comp,Matrix.toBilin'_toMatrix']
  change extendedPairing E (jet (originSolution i)) (jet (originSolution j)) =
    extendedPairing E
      (FifthFrobenius.Fundamental.ordinaryMatrix.toLin' (Pi.single i 1))
      (FifthFrobenius.Fundamental.ordinaryMatrix.toLin' (Pi.single j 1))
  rw [Matrix.toLin'_apply,Matrix.toLin'_apply,Matrix.mulVec_single_one,
    Matrix.mulVec_single_one,ordinary_column_jet,ordinary_column_jet]

theorem fieldGram_nondegenerate : fieldGram.det ≠ 0 := by
  have hA := FifthFrobenius.Fundamental.ordinary_determinant_ne_zero
  have hB : (extendedPairing E).toMatrix'.det ≠ 0 :=
    Matrix.nondegenerate_iff_det_ne_zero.mp (extendedPairing_nondegenerate E).toMatrix'
  rw [fieldGram_factor,Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose]
  exact mul_ne_zero (mul_ne_zero hA hB) hA

theorem complexGram_determinant_ne_zero : complexGram.det ≠ 0 := by
  intro hz
  apply fieldGram_nondegenerate
  rw [← complexGram_map]
  change ((algebraMap ℂ E).mapMatrix complexGram).det = 0
  rw [← RingHom.map_det,hz,map_zero]

theorem complexGram_nondegenerate : complexGram.toBilin'.Nondegenerate :=
  LinearMap.BilinForm.nondegenerate_toBilin'_iff_det_ne_zero.mpr
    complexGram_determinant_ne_zero

theorem fieldGram_alternating : fieldGram.toBilin'.IsAlt := by
  intro a
  rw [fieldGram_factor,← Matrix.toBilin'_comp,Matrix.toBilin'_toMatrix']
  exact extendedPairing_alternating E _

theorem complexGram_pair_map (a b : Fin 4 → ℂ) :
    algebraMap ℂ E (complexGram.toBilin' a b) =
      fieldGram.toBilin' (fun i => algebraMap ℂ E (a i))
        (fun i => algebraMap ℂ E (b i)) := by
  simp only [Matrix.toBilin'_apply,map_sum,map_mul,complexGram_entry]

theorem complexGram_alternating : complexGram.toBilin'.IsAlt := by
  intro a
  apply (algebraMap ℂ E).injective
  rw [complexGram_pair_map,fieldGram_alternating,map_zero]

end
end BinomialPowerSums.FifthSymplectic.Solutions
