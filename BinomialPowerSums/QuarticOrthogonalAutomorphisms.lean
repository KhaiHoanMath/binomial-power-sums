import BinomialPowerSums.QuarticSolutionAutomorphisms
import BinomialPowerSums.QuarticOrthogonalSolutions

/-!
# The faithful orthogonal action of the actual quartic Galois group

Every differential automorphism of the generated solution field preserves
its certified nondegenerate complex symmetric form. This is a statement
about the actual field automorphisms and the actual fundamental system.
-/

namespace BinomialPowerSums.QuarticSolutionField

open PeriodSubquotient DifferentialBound RelativePeriodAlgebra FifthComplex QuarticComplex
open scoped Differential PowerSeries LaurentSeries RatFunc
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] rationalParameter rationalAlgebra parameter rationalDifferentialAlgebra
attribute [local instance] logarithmAlgebra rationalLogarithmTower laurentLogarithmTower
attribute [local instance] logarithmDifferentialAlgebra
attribute [local instance] QuarticJet.Frobenius.baseAlgebra QuarticJet.Frobenius.logBaseAlgebra
attribute [local instance] baseAlgebra inclusionAlgebra baseInclusionTower
attribute [local instance] differential differentialAlgebra inclusionDifferentialAlgebra
attribute [local instance] constantAlgebra constantTower constantInclusionTower
set_option backward.isDefEq.respectTransparency false

local instance quarticOrthogonalLaurentDifferential : Differential L := ⟨CompanionJets.laurentD⟩
local instance quarticOrthogonalLogDifferential : Differential E := ⟨QuarticJet.Frobenius.logDerivative⟩
local instance quarticOrthogonalLaurentCharZero : CharZero L :=
  charZero_of_injective_algebraMap (algebraMap ℂ L).injective

/-- The rational concomitant evaluated inside the generated field. -/
def scalarPairing : LinearMap.BilinForm Extension (Fin 3 → Extension) :=
  ThirdConcomitant.pairing
    (algebraMap K Extension (algebraMap QK K (QuarticOrthogonal.h RatFunc.X)))
    (algebraMap K Extension (algebraMap QK K (QuarticOrthogonal.k RatFunc.X)))
    (algebraMap K Extension (algebraMap QK K (QuarticOrthogonal.l RatFunc.X)))

def solutionRow (i : Fin 3) : Fin 3 → Extension :=
  fun j => basisFunctional i (Pi.single j 1)

theorem scalarPairing_inclusion (a b : Fin 3 → Extension) :
    (scalarPairing a b : E) =
      QuarticOrthogonal.extendedPairing E (fun i => (a i : E)) (fun i => (b i : E)) := by
  change field.val (scalarPairing a b) = _
  simp only [scalarPairing,QuarticOrthogonal.extendedPairing,ThirdConcomitant.pairing_apply,
    map_add,map_sub,map_mul,AlgHom.commutes,
    ← IsScalarTower.algebraMap_apply QK K E]
  rfl

theorem solutionRow_inclusion (i : Fin 3) :
    (fun j => (solutionRow i j : E)) = QuarticSolutionField.ambientMatrix.col i := by
  funext j
  exact functional_single i j

theorem constant_inclusion (c : ℂ) :
    ((algebraMap ℂ Extension c : Extension) : E) = algebraMap ℂ E c :=
  (complex_constant_tower c).symm

/-- On the certified solution basis the concomitant is the same
nondegenerate complex symmetric Gram matrix as in the ambient field. -/
theorem scalarPairing_basis (i j : Fin 3) :
    scalarPairing (solutionRow i) (solutionRow j) =
      algebraMap ℂ Extension (QuarticOrthogonal.Solutions.complexGram i j) := by
  apply Subtype.ext
  rw [scalarPairing_inclusion,solutionRow_inclusion,solutionRow_inclusion,
    QuarticOrthogonal.Solutions.ordinary_column_jet,
    QuarticOrthogonal.Solutions.ordinary_column_jet,constant_inclusion]
  exact (QuarticOrthogonal.Solutions.complexGram_entry i j).symm

theorem scalarPairing_automorphism (σ : Automorphism) (a b : Fin 3 → Extension) :
    scalarPairing (fun i => σ.val (a i)) (fun i => σ.val (b i)) =
      σ.val (scalarPairing a b) := by
  simp only [scalarPairing,ThirdConcomitant.pairing_apply,map_add,map_sub,map_mul,
    σ.val.commutes]

def solutionCombination (a : Fin 3 → ℂ) : Fin 3 → Extension :=
  Fintype.linearCombination Extension solutionRow (fun i => algebraMap ℂ Extension (a i))

theorem scalarPairing_combination (a b : Fin 3 → ℂ) :
    scalarPairing (solutionCombination a) (solutionCombination b) =
      algebraMap ℂ Extension (QuarticOrthogonal.Solutions.complexGram.toBilin' a b) := by
  simp only [solutionCombination,Fintype.linearCombination_apply,map_sum,LinearMap.sum_apply,map_smul,
    LinearMap.smul_apply,smul_eq_mul,scalarPairing_basis,
    Matrix.toBilin'_apply,Finset.mul_sum,map_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem action_solutionRow (σ : Automorphism) (j : Fin 3) :
    (fun i => σ.val (solutionRow j i)) =
      solutionCombination (fun i => actionMatrix σ i j) := by
  funext i
  simpa only [solutionCombination,solutionRow,Fintype.linearCombination_apply,Finset.sum_apply,
    Pi.smul_apply,smul_eq_mul] using
    action_formula σ j (Pi.single i 1)

theorem actionMatrix_pair_columns (σ : Automorphism) (i j : Fin 3) :
    QuarticOrthogonal.Solutions.complexGram.toBilin'
      (fun a => actionMatrix σ a i) (fun a => actionMatrix σ a j) =
        QuarticOrthogonal.Solutions.complexGram i j := by
  apply (algebraMap ℂ Extension).injective
  rw [← scalarPairing_combination,← action_solutionRow,← action_solutionRow,
    scalarPairing_automorphism,scalarPairing_basis,automorphism_constant]

/-- Every differential automorphism of the actual generated solution field
preserves the complex symmetric Gram matrix in the certified full origin basis. -/
theorem actionMatrix_orthogonal (σ : Automorphism) :
    (actionMatrix σ).transpose * QuarticOrthogonal.Solutions.complexGram * actionMatrix σ =
      QuarticOrthogonal.Solutions.complexGram := by
  ext i j
  have h := actionMatrix_pair_columns σ i j
  simp only [Matrix.toBilin'_apply] at h
  simp only [Matrix.mul_apply,Matrix.transpose_apply,Finset.sum_mul]
  rw [Finset.sum_comm]
  exact h

/-- The determinant character of every actual quartic differential
Galois automorphism takes values in the two square roots of one. -/
theorem actionMatrix_determinant_square (σ : Automorphism) :
    (actionMatrix σ).det^2 = 1 := by
  have h := congrArg Matrix.det (actionMatrix_orthogonal σ)
  rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose] at h
  apply mul_right_cancel₀ QuarticOrthogonal.Solutions.complexGram_determinant_ne_zero
  calc
    (actionMatrix σ).det^2 * QuarticOrthogonal.Solutions.complexGram.det =
        (actionMatrix σ).det * QuarticOrthogonal.Solutions.complexGram.det *
          (actionMatrix σ).det := by ring
    _ = QuarticOrthogonal.Solutions.complexGram.det := h
    _ = 1 * QuarticOrthogonal.Solutions.complexGram.det := (one_mul _).symm

end
end BinomialPowerSums.QuarticSolutionField
