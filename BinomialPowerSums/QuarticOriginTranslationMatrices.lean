import BinomialPowerSums.QuarticOriginTranslations

/-!
# Exact matrices of all quartic origin translations

The three actual scalar solutions are independent over the constants.
Their explicit logarithmic formulas determine every entry of the matrix
of translation by an arbitrary complex constant.
-/

namespace BinomialPowerSums.QuarticSolutionField

open PeriodSubquotient DifferentialBound RelativePeriodAlgebra FifthComplex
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
set_option maxHeartbeats 500000

local instance originMatrixLaurentDifferential : Differential L := ⟨CompanionJets.laurentD⟩
local instance originMatrixLogDifferential : Differential E := ⟨QuarticJet.Frobenius.logDerivative⟩
local instance originMatrixLaurentCharZero : CharZero L :=
  charZero_of_injective_algebraMap (algebraMap ℂ L).injective

theorem origin_scalar_independent :
    LinearIndependent ℂ (fun i : Fin 3 => functional i (Pi.single 0 1)) := by
  simpa only [functional_zero_column] using
    FrobeniusVariations.variation_independent 2 QuarticJet.Frobenius.logarithmicSolution
      QuarticJet.Frobenius.third_variation QuarticJet.Frobenius.second_variation_ne_zero

def originTranslationMatrix (t : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![1,0,0;t,1,0;(t^2-t)/2,t,1]

private theorem origin_initial_value : functional 0 (Pi.single 0 1) =
    QuarticJet.Frobenius.logarithmicSolution := by
  rw [functional_zero_column]
  rfl

private theorem origin_middle_value : functional 1 (Pi.single 0 1) =
    2 * QuarticJet.Frobenius.embed QuarticJet.f₀ * QuarticJet.Frobenius.logarithm +
      QuarticJet.Frobenius.embed QuarticJet.f₀ +
        QuarticJet.Frobenius.embed QuarticJet.Frobenius.logarithmicOne := by
  rw [functional_zero_column]
  simp only [show (1 : Fin 3).val = 1 from rfl,Function.iterate_one,
    variation,QuarticJet.Frobenius.logarithmicSolution,
    QuarticJet.Frobenius.embed,RingHom.comp_apply,map_add,map_mul,map_pow,
    QuarticJet.Frobenius.monodromy_coefficient,
    QuarticJet.Frobenius.monodromy_logarithm]
  ring

private theorem origin_final_value : functional 2 (Pi.single 0 1) =
    2 * QuarticJet.Frobenius.embed QuarticJet.f₀ := by
  rw [functional_zero_column]
  exact QuarticJet.Frobenius.second_variation

theorem origin_scalar_translation (t : ℂ) (j : Fin 3) :
    ambientTranslation t (functional j (Pi.single 0 1)) =
      ∑ i : Fin 3, algebraMap ℂ E (originTranslationMatrix t i j) *
        functional i (Pi.single 0 1) := by
  have h0 : ambientTranslation t (functional 0 (Pi.single 0 1)) =
      functional 0 (Pi.single 0 1) +
        algebraMap ℂ E t * functional 1 (Pi.single 0 1) +
          algebraMap ℂ E ((t^2-t)/2) * functional 2 (Pi.single 0 1) := by
    rw [origin_initial_value,origin_middle_value,origin_final_value]
    simp only [QuarticJet.Frobenius.logarithmicSolution,map_add,map_mul,map_pow,
      map_sub,map_div₀,map_ofNat,ambientTranslation_embed,ambientTranslation_logarithm]
    ring
  have h2 : ambientTranslation t (functional 2 (Pi.single 0 1)) =
      functional 2 (Pi.single 0 1) := by
    rw [origin_final_value]
    simp only [map_mul,map_ofNat,ambientTranslation_embed]
  fin_cases j
  · simpa [originTranslationMatrix,Fin.sum_univ_three,Matrix.of_apply] using h0
  · simpa [originTranslationMatrix,Fin.sum_univ_three,Matrix.of_apply] using
      ambientTranslation_penultimate t
  · simpa [originTranslationMatrix,Fin.sum_univ_three,Matrix.of_apply] using h2

/-- Every constant origin translation has the exact exponential matrix
in the actual basis of logarithmic variations. -/
theorem actionMatrix_originTranslation (t : ℂ) :
    actionMatrix (originTranslation t) = originTranslationMatrix t := by
  apply Matrix.ext
  intro i j
  have hc := action_formula (originTranslation t) j (Pi.single 0 1)
  have he := congrArg (algebraMap Extension E) hc
  simp only [map_sum,map_mul,← IsScalarTower.algebraMap_apply ℂ Extension E] at he
  change ambientTranslation t (functional j (Pi.single 0 1)) =
    ∑ k, algebraMap ℂ E (actionMatrix (originTranslation t) k j) *
      functional k (Pi.single 0 1) at he
  have hs : Fintype.linearCombination ℂ (fun k : Fin 3 => functional k (Pi.single 0 1))
      (fun k => actionMatrix (originTranslation t) k j) =
      Fintype.linearCombination ℂ (fun k : Fin 3 => functional k (Pi.single 0 1))
        (fun k => originTranslationMatrix t k j) := by
    simpa only [Fintype.linearCombination_apply,Algebra.smul_def] using
      he.symm.trans (origin_scalar_translation t j)
  exact congrFun (origin_scalar_independent.fintypeLinearCombination_injective hs) i

end
end BinomialPowerSums.QuarticSolutionField
