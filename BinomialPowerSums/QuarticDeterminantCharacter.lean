import BinomialPowerSums.QuarticOrthogonalAutomorphisms
import BinomialPowerSums.QuarticGaloisFixedField
import BinomialPowerSums.SeedQuarticDeterminantContinuation

/-!
# The nontrivial determinant character of the actual quartic Galois group

The Wronskian identity obtained from the nondegenerate symmetric form
forces an odd square class in the rational parameter field. The proved
fixed-field theorem therefore supplies an actual differential
automorphism with determinant minus one.
-/

namespace BinomialPowerSums.QuarticSolutionField

open PeriodSubquotient DifferentialBound RelativePeriodAlgebra FifthComplex QuarticComplex
open scoped Differential PowerSeries LaurentSeries RatFunc Polynomial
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

local instance quarticDeterminantLaurentDifferential : Differential L := ⟨CompanionJets.laurentD⟩
local instance quarticDeterminantLogDifferential : Differential E := ⟨QuarticJet.Frobenius.logDerivative⟩
local instance quarticDeterminantLaurentCharZero : CharZero L :=
  charZero_of_injective_algebraMap (algebraMap ℂ L).injective

private theorem parameter_factor :
    algebraMap QK K (QuarticOrthogonal.h RatFunc.X) =
      algebraMap ℂ[X] K SeedQuarticDeterminantContinuation.determinantFactor := by
  have h : QuarticOrthogonal.h (RatFunc.X : QK) =
      algebraMap ℚ[X] QK (Polynomial.X^2 *
        (1-12*Polynomial.X-64*Polynomial.X^2)) := by
    simp only [QuarticOrthogonal.h,map_mul,map_pow,map_sub,map_one,map_ofNat,
      RatFunc.algebraMap_X]
  change PrincipalAnnihilator.ofRational (QuarticOrthogonal.h RatFunc.X) = _
  rw [h,PrincipalAnnihilator.ofRational_poly]
  simp [SeedQuarticDeterminantContinuation.determinantFactor]

theorem scalarGram_factor :
    fundamentalMatrix.transpose * scalarPairing.toMatrix' * fundamentalMatrix =
      QuarticOrthogonal.Solutions.complexGram.map (algebraMap ℂ Extension) := by
  apply Matrix.ext
  intro i j
  rw [← Matrix.toBilin'_single
    (fundamentalMatrix.transpose * scalarPairing.toMatrix' * fundamentalMatrix) i j,
    ← Matrix.toBilin'_comp,Matrix.toBilin'_toMatrix',LinearMap.BilinForm.comp_apply,Matrix.toLin'_apply,
    Matrix.toLin'_apply,Matrix.mulVec_single_one,Matrix.mulVec_single_one]
  exact scalarPairing_basis i j

/-- The exact Wronskian square-class identity inside the actual solution field. -/
theorem wronskian_square_identity :
    fundamentalMatrix.det^2 *
      (algebraMap K Extension (algebraMap ℂ[X] K
        SeedQuarticDeterminantContinuation.determinantFactor))^3 =
      algebraMap ℂ Extension QuarticOrthogonal.Solutions.complexGram.det := by
  have he := congrArg Matrix.det scalarGram_factor
  have hdet : scalarPairing.toMatrix'.det =
      (algebraMap K Extension (algebraMap QK K (QuarticOrthogonal.h RatFunc.X)))^3 :=
    ThirdConcomitant.pairing_determinant _ _ _
  rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,hdet,parameter_factor] at he
  change _ = ((algebraMap ℂ Extension).mapMatrix
    QuarticOrthogonal.Solutions.complexGram).det at he
  rw [← RingHom.map_det] at he
  calc
    _ = fundamentalMatrix.det *
        (algebraMap K Extension (algebraMap ℂ[X] K
          SeedQuarticDeterminantContinuation.determinantFactor))^3 *
          fundamentalMatrix.det := by ring
    _ = _ := he

theorem fundamentalMatrix_action (σ : Automorphism) :
    fundamentalMatrix.map σ.val =
      fundamentalMatrix * (actionMatrix σ).map (algebraMap ℂ Extension) := by
  apply Matrix.ext
  intro i j
  change σ.val (basisFunctional j (Pi.single i 1)) = _
  rw [action_formula]
  change (∑ k, algebraMap ℂ Extension (actionMatrix σ k j)*fundamentalMatrix i k) =
    ∑ k, fundamentalMatrix i k*algebraMap ℂ Extension (actionMatrix σ k j)
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem wronskian_action (σ : Automorphism) :
    σ.val fundamentalMatrix.det =
      fundamentalMatrix.det * algebraMap ℂ Extension (actionMatrix σ).det := by
  have he := congrArg Matrix.det (fundamentalMatrix_action σ)
  rw [Matrix.det_mul] at he
  change (σ.val.toRingEquiv.toRingHom.mapMatrix fundamentalMatrix).det =
    fundamentalMatrix.det *
      ((algebraMap ℂ Extension).mapMatrix (actionMatrix σ)).det at he
  rw [← RingHom.map_det,← RingHom.map_det] at he
  exact he

/-- The actual quartic Galois group is not contained in the special
orthogonal subgroup of its certified symmetric form. -/
theorem exists_determinant_ne_one : ∃ σ : Automorphism, (actionMatrix σ).det ≠ 1 := by
  by_contra h
  push Not at h
  have hfixed : ∀ σ : Automorphism, σ.val fundamentalMatrix.det = fundamentalMatrix.det := by
    intro σ
    rw [wronskian_action,h σ,map_one,mul_one]
  obtain ⟨w,hw⟩ := fixed_element_mem_base fundamentalMatrix.det hfixed
  apply SeedQuarticDeterminantContinuation.determinant_not_rational_square
    QuarticOrthogonal.Solutions.complexGram.det
    QuarticOrthogonal.Solutions.complexGram_determinant_ne_zero
  refine ⟨w,?_⟩
  apply (algebraMap K Extension).injective
  simp only [map_mul,map_pow]
  rw [hw]
  change _ = algebraMap ℂ Extension QuarticOrthogonal.Solutions.complexGram.det
  exact wronskian_square_identity

/-- The determinant character of the actual differential Galois group
contains both signs. -/
theorem exists_determinant_neg_one : ∃ σ : Automorphism, (actionMatrix σ).det = -1 := by
  obtain ⟨σ,hσ⟩ := exists_determinant_ne_one
  refine ⟨σ,?_⟩
  have hs := actionMatrix_determinant_square σ
  have hz : ((actionMatrix σ).det-1)*((actionMatrix σ).det+1) = 0 := by
    linear_combination hs
  rcases mul_eq_zero.mp hz with hp | hm
  · exact False.elim (hσ (sub_eq_zero.mp hp))
  · exact eq_neg_of_add_eq_zero_left hm

end
end BinomialPowerSums.QuarticSolutionField
