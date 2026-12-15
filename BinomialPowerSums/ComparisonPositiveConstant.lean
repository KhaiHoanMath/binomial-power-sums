import BinomialPowerSums.ComparisonPositiveExclusion
import BinomialPowerSums.DifferentialTensorProduct

/-! # Constant smooth affine families

For every smooth ℚ-algebra B, the smooth scheme Spec(ℚ(z) ⊗ B)
has no constituent isomorphic to either minimal seed module at
exponent at least three. The proof works directly with its structure
morphism and in every nonnegative cohomological degree.
-/

namespace BinomialPowerSums.AffineComparison
open CategoryTheory AlgebraicGeometry RelativePeriodAlgebra ParameterCotangent
open PeriodSubquotient HarmonicPeriods DifferentialEquation DifferentialBound
open scoped Differential TensorProduct
noncomputable section
local notation "K" => RatFunc ℚ
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] HasDerivedCategory.standard rationalParameter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable (B : Type) [CommRing B] [Algebra ℚ B]

theorem constant_triangular : TriangularLift (K ⊗[ℚ] B) := by
  let : Differential ℚ := ⟨0⟩
  let : Differential B := ⟨0⟩
  let : DifferentialAlgebra ℚ K := by
    constructor
    intro x
    change rationalParameter.deriv (algebraMap ℚ K x) = algebraMap ℚ K 0
    rw [show algebraMap ℚ K x = algebraMap (Polynomial ℚ) K (Polynomial.C x) from
      IsScalarTower.algebraMap_apply ℚ (Polynomial ℚ) K x,
      rationalParameter_algebraMap,Polynomial.derivative_C,map_zero,map_zero]
  let : DifferentialAlgebra ℚ B := by
    constructor
    intro x
    exact (map_zero (algebraMap ℚ B)).symm
  let : Differential (K ⊗[ℚ] B) := DifferentialTensorProduct.differential
  let : DifferentialAlgebra K (K ⊗[ℚ] B) := DifferentialTensorProduct.left_differentialAlgebra
  let g : B → K ⊗[ℚ] B := fun b => (1 : K) ⊗ₜ[ℚ] b
  apply triangular_of_eigenvectors Differential.deriv (fun r => deriv_algebraMap r) (Set.range g)
  · apply top_unique
    intro x hx₀
    clear hx₀
    induction x using TensorProduct.induction_on with
    | zero => exact zero_mem _
    | add x y hx hy => exact add_mem hx hy
    | tmul a b =>
      have h : g b ∈ Algebra.adjoin K (Set.range g) :=
        Algebra.subset_adjoin (Set.mem_range_self b)
      have he : a ⊗ₜ[ℚ] b = a • (g b) := by
        rw [show g b = 1 ⊗ₜ[ℚ] b from rfl,TensorProduct.smul_tmul',smul_eq_mul,mul_one]
      rw [he]
      exact Subalgebra.smul_mem _ h _
  · rintro _ ⟨b,rfl⟩
    refine ⟨0,?_⟩
    rw [zero_smul]
    change (((1 : K) ⊗ₜ[ℚ] b)′ : K ⊗[ℚ] B) = 0
    rw [DifferentialTensorProduct.derivative_tmul,Derivation.map_one_eq_zero,
      show b′ = 0 from rfl,TensorProduct.zero_tmul,TensorProduct.tmul_zero,zero_add]

variable [Algebra.Smooth ℚ B]

theorem constant_smooth : Smooth (structureMap (K ⊗[ℚ] B)) :=
  (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr
    (RingHom.smooth_algebraMap.mpr inferInstance)

attribute [local instance] constant_smooth

theorem constant_excludes {r μ j : ℕ} {u : ℕ → ℚ} {M : Fin (μ+1) → K}
    (hr : 3 ≤ r)
    (hu : u ∈ ({fun k => (ordinary r k : ℚ), fun k => (alternating r k : ℚ)} :
      Set (ℕ → ℚ)))
    (hμ : IsLeast {i | HasRationalOrderAtMost i (PowerSeries.mk u)} μ)
    (hM : RationalOperatorAnnihilates M (PowerSeries.mk u)) (hl : M (Fin.last μ) ≠ 0) :
    ¬ (scalarOperatorConnection (differentialCoefficients M)).IsSubquotientOf
      (gaussManinConnection (structureMap (K ⊗[ℚ] B)) (j : ℤ)) :=
  (constant_triangular B).excludes hr hu hμ hM hl

end
end BinomialPowerSums.AffineComparison
