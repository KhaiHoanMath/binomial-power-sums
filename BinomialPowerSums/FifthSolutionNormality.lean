import BinomialPowerSums.FifthSolutionAutomorphisms
import BinomialPowerSums.DifferentialConstantIndependence

/-!
# Differential embeddings of the actual fifth-power solution field

Every differential ℂ(z)-embedding of the generated solution field into
the origin logarithm field has exactly the original generated field as
its image. Thus it induces one of the differential automorphisms whose
faithful symplectic representation was constructed above.

This is a relative normality theorem in the specified ambient field. It
does not assert the existence of a common differential overfield for
the separately constructed origin and conifold systems.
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

local instance : Differential L := ⟨CompanionJets.laurentD⟩
local instance : Differential E := ⟨QuarticJet.Frobenius.logDerivative⟩
local instance : CharZero L :=
  charZero_of_injective_algebraMap (algebraMap ℂ L).injective

/-- The rational connection matrix of the actual rank-four module. -/
def systemMatrix : Matrix (Fin 4) (Fin 4) K :=
  fun i j => connection.deriv (Pi.single i 1) j

/-- The actual invertible matrix satisfies a linear differential system
whose coefficients belong to ℂ(z). -/
theorem fundamentalMatrix_equation :
    (fun i j => (fundamentalMatrix i j)′) =
      systemMatrix.map (algebraMap K Extension)*fundamentalMatrix := by
  funext i j
  change (basisFunctional j (Pi.single i 1))′ = _
  rw [basisFunctional_solution j]
  have he (v : FifthComplex.Module) : basisFunctional j v =
      ∑ k, algebraMap K Extension (v k)*basisFunctional j (Pi.single k 1) := by
    conv_lhs => rw [← (Pi.basisFun K (Fin 4)).sum_repr v]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [map_smul]
    simp only [Pi.basisFun_apply,Pi.basisFun_repr,Algebra.smul_def]
  exact he (connection.deriv (Pi.single i 1))

/-- The complete horizontal system after a differential embedding. -/
def embeddedFunctional (φ : Extension →ₐ[K] E) (i : Fin 4) :
    FifthComplex.Module →ₗ[K] E :=
  φ.toLinearMap.comp (basisFunctional i)

theorem embeddedFunctional_solution (φ : Extension →ₐ[K] E)
    (hφ : ∀ x : Extension, (φ x)′ = φ x′) (i : Fin 4) :
    connection.IsSolution (embeddedFunctional φ i) := by
  intro v
  change (φ (basisFunctional i v))′ = φ (basisFunctional i (connection.deriv v))
  rw [hφ,basisFunctional_solution i]

private def evaluateBasis :
    (FifthComplex.Module →ₗ[K] E) →ₗ[E] (Fin 4 → E) where
  toFun f i := f (Pi.single i 1)
  map_add' f g := by ext i; rfl
  map_smul' c f := by ext i; rfl

/-- Invertibility of the actual fundamental matrix survives every field embedding. -/
theorem embeddedFunctional_independent (φ : Extension →ₐ[K] E) :
    LinearIndependent E (embeddedFunctional φ) := by
  apply LinearIndependent.of_comp evaluateBasis
  change LinearIndependent E (fundamentalMatrix.map φ).col
  apply Matrix.linearIndependent_cols_of_det_ne_zero
  change (φ.mapMatrix fundamentalMatrix).det ≠ 0
  rw [← AlgHom.map_det]
  exact (map_ne_zero φ).mpr fundamentalMatrix_determinant_ne_zero

/-- All images under a differential embedding remain in the actual generated field. -/
theorem embedding_value_mem (φ : Extension →ₐ[K] E)
    (hφ : ∀ x : Extension, (φ x)′ = φ x′) (x : Extension) : φ x ∈ field := by
  rcases x with ⟨x,hx⟩
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx =>
    obtain ⟨⟨i,v⟩,rfl⟩ := hx
    exact every_solution_value (embeddedFunctional φ i)
      (embeddedFunctional_solution φ hφ i) v
  | algebraMap a =>
    change φ (algebraMap K Extension a) ∈ field
    rw [φ.commutes]
    exact field.algebraMap_mem a
  | add x y hx hy ihx ihy =>
    change φ ((⟨x,hx⟩ : Extension)+⟨y,hy⟩) ∈ field
    rw [map_add]
    exact field.add_mem ihx ihy
  | inv x hx ihx =>
    change φ ((⟨x,hx⟩ : Extension)⁻¹) ∈ field
    rw [map_inv₀]
    exact field.inv_mem ihx
  | mul x y hx hy ihx ihy =>
    change φ ((⟨x,hx⟩ : Extension)*⟨y,hy⟩) ∈ field
    rw [map_mul]
    exact field.mul_mem ihx ihy

/-- The generated field is normal relative to differential embeddings
into the specified origin logarithm field. -/
theorem differential_embedding_range (φ : Extension →ₐ[K] E)
    (hφ : ∀ x : Extension, (φ x)′ = φ x′) : φ.fieldRange = field := by
  apply le_antisymm
  · rintro y ⟨x,rfl⟩
    exact embedding_value_mem φ hφ x
  · apply minimal φ.fieldRange (embeddedFunctional φ)
      (embeddedFunctional_solution φ hφ) (embeddedFunctional_independent φ)
    intro i v
    exact ⟨basisFunctional i v,rfl⟩

/-- Every differential embedding into the origin field is induced by a
unique differential automorphism of the generated extension. -/
theorem differential_embedding_eq_automorphism (φ : Extension →ₐ[K] E)
    (hφ : ∀ x : Extension, (φ x)′ = φ x′) :
    ∃! σ : Automorphism, ∀ x : Extension, (σ.val x : E) = φ x := by
  let f : Extension →ₐ[K] Extension :=
    { toFun := fun x => ⟨φ x,embedding_value_mem φ hφ x⟩
      map_one' := Subtype.ext φ.map_one
      map_zero' := Subtype.ext φ.map_zero
      map_add' := fun x y => Subtype.ext (φ.map_add x y)
      map_mul' := fun x y => Subtype.ext (φ.map_mul x y)
      commutes' := fun a => Subtype.ext (φ.commutes a) }
  have hf : Function.Bijective f := by
    refine ⟨f.injective,?_⟩
    intro y
    have hy : (y : E) ∈ φ.fieldRange := by
      rw [differential_embedding_range φ hφ]
      exact y.property
    obtain ⟨x,hx⟩ := hy
    exact ⟨x,Subtype.ext hx⟩
  let σ : Automorphism := ⟨AlgEquiv.ofBijective f hf,fun x => Subtype.ext (hφ x)⟩
  refine ⟨σ,fun _ => rfl,?_⟩
  intro τ hτ
  apply Subtype.ext
  apply AlgEquiv.ext
  intro x
  apply Subtype.ext
  exact hτ x

/-- Constants remain independent over the actual solution field in
every differential overfield into which it embeds. -/
theorem independent_constants_in_extension
    {T : Type*} [Field T] [Differential T]
    [Algebra Extension T] [Algebra ℂ T] [IsScalarTower ℂ Extension T]
    [DifferentialAlgebra Extension T]
    {n : ℕ} (u : Fin n → T) (hu : ∀ i, (u i)′ = 0)
    (hi : LinearIndependent ℂ u) : LinearIndependent Extension u :=
  DifferentialConstants.independent_over_differential_field
    (fun a ha => (constants a).mp ha) u hu hi

end
end BinomialPowerSums.FifthSolutionField
