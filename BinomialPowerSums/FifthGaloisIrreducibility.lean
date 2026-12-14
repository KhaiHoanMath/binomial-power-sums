import BinomialPowerSums.ConstantCoordinateAnnihilator
import BinomialPowerSums.FifthSolutionAutomorphisms

/-!
# Fixed-field descent and fifth-power representation irreducibility

An invariant complex subspace of the actual solution representation has
an annihilator over the generated solution field. Automorphism descent
makes this an actual subspace over ℂ(z). Horizontality makes the descended
subspace stable under the actual connection; its proved simplicity
excludes a nonzero proper annihilator.

The fixed-field theorem is the only premise of the final descent
criterion. All solution matrices and differential modules here are the
actual ones already constructed for the fifth-power series.
-/

namespace BinomialPowerSums.FifthSolutionField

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
set_option maxRecDepth 6000
set_option maxHeartbeats 800000

local instance : Differential L := ⟨CompanionJets.laurentD⟩
local instance : Differential E := ⟨QuarticJet.Frobenius.logDerivative⟩
local instance : CharZero L :=
  charZero_of_injective_algebraMap (algebraMap ℂ L).injective

private def extendedFunctional (i : Fin 4) : (Fin 4 → Extension) →ₗ[Extension] Extension :=
  ∑ j, basisFunctional i (Pi.single j 1) • LinearMap.proj j

private theorem extendedFunctional_apply (i : Fin 4) (v : Fin 4 → Extension) :
    extendedFunctional i v = ∑ j, basisFunctional i (Pi.single j 1)*v j := by
  simp only [extendedFunctional,LinearMap.sum_apply,LinearMap.smul_apply,
    LinearMap.proj_apply,smul_eq_mul]

private def extendedVector : (Fin 4 → Extension) →ₗ[Extension] (Fin 4 → Extension) :=
  LinearMap.pi extendedFunctional

private theorem extendedVector_apply (v : Fin 4 → Extension) (i : Fin 4) :
    extendedVector v i = extendedFunctional i v := rfl

private theorem extendedVector_matrix (v : Fin 4 → Extension) :
    extendedVector v = fundamentalMatrix.transpose.mulVec v := by
  ext i
  exact extendedFunctional_apply i v

private theorem extendedVector_bijective : Function.Bijective extendedVector := by
  have hd : fundamentalMatrix.transpose.det ≠ 0 := by
    simpa only [Matrix.det_transpose] using fundamentalMatrix_determinant_ne_zero
  have hu : IsUnit fundamentalMatrix.transpose :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hd)
  constructor
  · intro x y h
    apply Matrix.mulVec_injective_iff_isUnit.mpr hu
    simpa only [← extendedVector_matrix] using h
  · intro y
    obtain ⟨x,hx⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr hu y
    exact ⟨x,(extendedVector_matrix x).trans hx⟩

private theorem extendedFunctional_base (i : Fin 4) (v : FifthComplex.Module) :
    extendedFunctional i (AutomorphismConstants.coordinateInclusion v) =
      basisFunctional i v := by
  rw [extendedFunctional_apply]
  conv_rhs => rw [← Finset.univ_sum_single v]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  have he : Pi.single j (v j) = (v j) • Pi.single j (1 : K) := by
    rw [← Pi.single_smul']
    simp only [smul_eq_mul,mul_one]
  rw [he,map_smul,Algebra.smul_def]
  exact mul_comm _ _

private theorem extendedFunctional_action (σ : Automorphism) (i : Fin 4)
    (v : Fin 4 → Extension) :
    σ.val (extendedFunctional i v) =
      ∑ k, algebraMap ℂ Extension (actionMatrix σ k i)*
        extendedFunctional k (fun j => σ.val (v j)) := by
  simp only [extendedFunctional_apply,map_sum,map_mul,action_formula,
    Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem pair_action (σ : Automorphism) (c : Fin 4 → ℂ)
    (v : Fin 4 → Extension) :
    σ.val (ConstantCoordinates.pair c (extendedVector v)) =
      ConstantCoordinates.pair ((actionMatrix σ).mulVec c)
        (extendedVector (fun j => σ.val (v j))) := by
  simp only [ConstantCoordinates.pair_apply,extendedVector_apply,map_sum,map_mul,
    automorphism_constant,extendedFunctional_action,Matrix.mulVec,dotProduct,
    Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

private def moduleAnnihilator (S : Submodule ℂ (Fin 4 → ℂ)) :
    Submodule Extension (Fin 4 → Extension) :=
  (ConstantCoordinates.annihilator S).comap extendedVector

private theorem mem_moduleAnnihilator (S : Submodule ℂ (Fin 4 → ℂ))
    (v : Fin 4 → Extension) :
    v ∈ moduleAnnihilator S ↔
      ∀ c ∈ S, ConstantCoordinates.pair c (extendedVector v) = 0 := by
  exact ConstantCoordinates.mem_annihilator S (extendedVector v)

private theorem moduleAnnihilator_invariant (S : Submodule ℂ (Fin 4 → ℂ))
    (hS : ∀ σ : Automorphism, ∀ c ∈ S, (actionMatrix σ).mulVec c ∈ S)
    (σ : Automorphism) (v : Fin 4 → Extension) (hv : v ∈ moduleAnnihilator S) :
    (fun j => σ.val (v j)) ∈ moduleAnnihilator S := by
  rw [mem_moduleAnnihilator] at hv ⊢
  intro c hc
  have h := congrArg σ.val (hv ((actionMatrix σ⁻¹).mulVec c) (hS σ⁻¹ c hc))
  rw [pair_action,Matrix.mulVec_mulVec,actionMatrix_mul_inverse,Matrix.one_mulVec,
    map_zero] at h
  exact h

private theorem moduleAnnihilator_ne_bot (S : Submodule ℂ (Fin 4 → ℂ))
    (hS : S ≠ ⊤) : moduleAnnihilator S ≠ ⊥ := by
  have he : (moduleAnnihilator S).map extendedVector =
      ConstantCoordinates.annihilator S :=
    Submodule.map_comap_eq_of_surjective extendedVector_bijective.2 _
  intro h
  rw [h,Submodule.map_bot] at he
  exact ConstantCoordinates.annihilator_ne_bot S hS he.symm

private theorem moduleAnnihilator_ne_top (S : Submodule ℂ (Fin 4 → ℂ))
    (hS : S ≠ ⊥) : moduleAnnihilator S ≠ ⊤ := by
  intro h
  apply ConstantCoordinates.annihilator_ne_top (E := Extension) S hS
  apply eq_top_iff.mpr
  intro x _
  obtain ⟨v,rfl⟩ := extendedVector_bijective.2 x
  have hv : v ∈ moduleAnnihilator S := by rw [h]; exact Submodule.mem_top
  exact hv

private theorem pair_base_derivative (c : Fin 4 → ℂ) (v : FifthComplex.Module) :
    (ConstantCoordinates.pair c
      (extendedVector (AutomorphismConstants.coordinateInclusion v)))′ =
    ConstantCoordinates.pair c
      (extendedVector (AutomorphismConstants.coordinateInclusion (connection.deriv v))) := by
  simp only [ConstantCoordinates.pair_apply,extendedVector_apply,extendedFunctional_base]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hc : (algebraMap ℂ Extension (c i))′ = 0 := (constants _).mpr ⟨c i,rfl⟩
  rw [Derivation.leibniz,hc,smul_zero,add_zero,basisFunctional_solution,smul_eq_mul]

private theorem descendedAnnihilator_stable (S : Submodule ℂ (Fin 4 → ℂ))
    (v : FifthComplex.Module)
    (hv : v ∈ AutomorphismConstants.descendedSpace (K := K) (moduleAnnihilator S)) :
    connection.deriv v ∈
      AutomorphismConstants.descendedSpace (K := K) (moduleAnnihilator S) := by
  change AutomorphismConstants.coordinateInclusion v ∈ moduleAnnihilator S at hv
  change AutomorphismConstants.coordinateInclusion (connection.deriv v) ∈ moduleAnnihilator S
  rw [mem_moduleAnnihilator] at hv ⊢
  intro c hc
  rw [← pair_base_derivative,hv c hc,map_zero]

/-- The common fixed-field statement implies irreducibility of the
actual constant-matrix representation. The proof uses the unconditional
simplicity of the actual fifth-power module over ℂ(z). -/
theorem irreducible_of_fixed_field
    (hfixed : ∀ x : Extension, (∀ σ : Automorphism, σ.val x = x) →
      ∃ a : K, algebraMap K Extension a = x)
    (S : Submodule ℂ (Fin 4 → ℂ))
    (hS : ∀ σ : Automorphism, ∀ c ∈ S, (actionMatrix σ).mulVec c ∈ S) :
    S = ⊥ ∨ S = ⊤ := by
  by_cases hbot : S = ⊥
  · exact Or.inl hbot
  right
  by_contra htop
  let W := moduleAnnihilator S
  have hf : ∀ x : Extension, (∀ σ : Automorphism, σ.val x = x) →
      ∃ a : K, x = algebraMap K Extension a := by
    intro x hx
    obtain ⟨a,ha⟩ := hfixed x hx
    exact ⟨a,ha.symm⟩
  have hproper := AutomorphismConstants.descendedSpace_nonzero_proper
    (fun σ : Automorphism => σ.val) hf W
    (moduleAnnihilator_invariant S hS)
    (moduleAnnihilator_ne_bot S htop) (moduleAnnihilator_ne_top S hbot)
  rcases FifthComplex.simple.2 (AutomorphismConstants.descendedSpace (K := K) W)
      (descendedAnnihilator_stable S) with hz | ht
  · exact hproper.1 hz
  · exact hproper.2 ht

end
end BinomialPowerSums.FifthSolutionField
