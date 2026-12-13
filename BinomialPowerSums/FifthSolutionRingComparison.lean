import BinomialPowerSums.FifthConifoldComplex
import BinomialPowerSums.DifferentialSolutionRingComparison
import BinomialPowerSums.DifferentialFractionComparison
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Actual origin–conifold comparison for the fifth-power solution rings

The two separately constructed formal systems now define isomorphic
differential `ℂ(z)`-algebras. This comparison is obtained from the actual
matrices, the proved constant-field computations, and the constructive
tensor-specialization theorem; no common field or comparison is assumed.
-/

namespace BinomialPowerSums.FifthSolutionRingComparison

open RelativePeriodAlgebra FifthComplex DifferentialMatrix
open scoped Differential RatFunc
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] rationalParameter rationalAlgebra parameter rationalDifferentialAlgebra
attribute [local instance] FifthSolutionField.baseAlgebra FifthSolutionField.differential
attribute [local instance] FifthSolutionField.differentialAlgebra FifthSolutionField.constantAlgebra
attribute [local instance] FifthSolutionField.constantTower
attribute [local instance] FifthConifoldComplex.complexAlgebra
attribute [local instance] FifthConifoldComplex.complexDifferentialAlgebra
attribute [local instance] FifthConifoldComplex.constantTower
set_option backward.isDefEq.respectTransparency false

local instance : Differential FifthLocal.ConifoldField.Field :=
  ⟨FifthLocal.ConifoldField.originalDerivative⟩

/-- The certified origin fundamental matrix as an invertible matrix. -/
def originUnit : (Matrix (Fin 4) (Fin 4) FifthSolutionField.Extension)ˣ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero FifthSolutionField.fundamentalMatrix
    FifthSolutionField.fundamentalMatrix_determinant_ne_zero

theorem origin_equation : derivative (originUnit : Matrix (Fin 4) (Fin 4)
    FifthSolutionField.Extension) =
    FifthSolutionField.systemMatrix.map (algebraMap K FifthSolutionField.Extension)*originUnit :=
  FifthSolutionField.fundamentalMatrix_equation

theorem conifold_equation : derivative (FifthConifoldComplex.fundamentalUnit :
    Matrix (Fin 4) (Fin 4) FifthLocal.ConifoldField.Field) =
    FifthSolutionField.systemMatrix.map (algebraMap K FifthLocal.ConifoldField.Field)*
      FifthConifoldComplex.fundamentalUnit := by
  rw [FifthConifoldComplex.fundamentalUnit_val]
  exact FifthConifoldComplex.fundamentalMatrix_equation

abbrev OriginRing := solutionRing (K := K) originUnit
abbrev ConifoldRing := solutionRing (K := K) FifthConifoldComplex.fundamentalUnit

@[instance_reducible] def originDifferential : Differential OriginRing :=
  ringDifferential FifthSolutionField.systemMatrix originUnit origin_equation

@[instance_reducible] def conifoldDifferential : Differential ConifoldRing :=
  ringDifferential FifthSolutionField.systemMatrix FifthConifoldComplex.fundamentalUnit
    conifold_equation

attribute [local instance] originDifferential conifoldDifferential

/-- The actual origin and conifold fundamental solution rings are
isomorphic over `ℂ(z)`, and the isomorphism commutes with differentiation. -/
theorem origin_conifold_differential_equivalence :
    ∃ e : OriginRing ≃ₐ[K] ConifoldRing, ∀ x, e x′ = (e x)′ := by
  exact exists_solutionRing_equiv
    (fun a ha => (FifthSolutionField.constants a).mp ha)
    (fun c => (FifthSolutionField.constants _).mpr ⟨c,rfl⟩)
    FifthConifoldComplex.constants FifthConifoldComplex.constant_derivative
    FifthSolutionField.systemMatrix originUnit FifthConifoldComplex.fundamentalUnit
    origin_equation conifold_equation

attribute [local instance] DifferentialFraction.differential

/-- The two actual solution-ring fraction fields are isomorphic over
`ℂ(z)`, with the parameter derivations intertwined. This supplies a
common differential field for the two formal fundamental systems. -/
theorem origin_conifold_fraction_equivalence :
    ∃ e : FractionRing OriginRing ≃ₐ[K] FractionRing ConifoldRing,
      ∀ x, e x′ = (e x)′ := by
  obtain ⟨e,he⟩ := origin_conifold_differential_equivalence
  exact ⟨DifferentialFraction.equivalence e,
    DifferentialFraction.equivalence_differential e he⟩

section OriginFraction

attribute [local instance] FifthComplex.logarithmAlgebra

local instance : Algebra OriginRing (FractionRing OriginRing) :=
  OreLocalization.instAlgebra
local instance : Algebra K (FractionRing OriginRing) :=
  OreLocalization.instAlgebra (R₀ := K) (R := OriginRing)
local instance : IsScalarTower K OriginRing (FractionRing OriginRing) :=
  IsScalarTower.of_algebraMap_eq (fun _ => rfl)

/-- Embed the origin solution-ring fraction field in the previously
constructed actual differential solution field. -/
def originFractionMap : FractionRing OriginRing →ₐ[K] FifthSolutionField.Extension :=
  IsFractionRing.liftAlgHom (R := K) (A := OriginRing)
    (K := FractionRing OriginRing) (L := FifthSolutionField.Extension)
    (g := (OriginRing.val : OriginRing →ₐ[K] FifthSolutionField.Extension))
    Subtype.val_injective

@[simp] theorem originFractionMap_algebraMap (a : OriginRing) :
    originFractionMap (algebraMap OriginRing (FractionRing OriginRing) a) =
      (a : FifthSolutionField.Extension) := by
  exact IsFractionRing.lift_algebraMap (K := FractionRing OriginRing)
    (g := OriginRing.val.toRingHom) Subtype.val_injective a

theorem originFractionMap_surjective : Function.Surjective originFractionMap := by
  let ψ : FractionRing OriginRing →ₐ[K] E := FifthSolutionField.field.val.comp originFractionMap
  have hcontain : FifthSolutionField.field ≤ ψ.fieldRange := by
    apply le_trans FifthSolutionField.generated_by_fundamental_matrix.le
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨⟨i,j⟩,rfl⟩
    let a : OriginRing := ⟨(originUnit : Matrix (Fin 4) (Fin 4)
      FifthSolutionField.Extension) j i,coordinate_mem_solutionRing originUnit (.inl (j,i))⟩
    refine ⟨algebraMap OriginRing (FractionRing OriginRing) a,?_⟩
    change (originFractionMap (algebraMap OriginRing (FractionRing OriginRing) a) : E) = _
    rw [originFractionMap_algebraMap]
    exact FifthSolutionField.functional_single i j
  intro x
  obtain ⟨a,ha⟩ := hcontain x.property
  exact ⟨a,Subtype.ext ha⟩

/-- The fraction-field model agrees with the actual origin solution
field already used by the faithful symplectic representation. -/
def originFractionEquiv : FractionRing OriginRing ≃ₐ[K] FifthSolutionField.Extension :=
  AlgEquiv.ofBijective originFractionMap
    ⟨originFractionMap.injective,originFractionMap_surjective⟩

theorem originFractionEquiv_differential (x : FractionRing OriginRing) :
    originFractionEquiv x′ = (originFractionEquiv x)′ := by
  change originFractionMap x′ = (originFractionMap x)′
  exact DifferentialFraction.lift_differential (K := K) (R := OriginRing)
    (L := FifthSolutionField.Extension)
    (OriginRing.val : OriginRing →ₐ[K] FifthSolutionField.Extension)
    Subtype.val_injective (fun _ => rfl) x

/-- The actual conifold fundamental field is identified with the
published origin solution field by a differential `ℂ(z)`-isomorphism. -/
theorem conifold_to_origin_differential_equivalence :
    ∃ e : FractionRing ConifoldRing ≃ₐ[K] FifthSolutionField.Extension,
      ∀ x, e x′ = (e x)′ := by
  obtain ⟨e,he⟩ := origin_conifold_fraction_equivalence
  refine ⟨e.symm.trans originFractionEquiv,fun x => ?_⟩
  have hs : e.symm x′ = (e.symm x)′ := by
    apply e.injective
    simpa only [e.apply_symm_apply] using (he (e.symm x)).symm
  change originFractionEquiv (e.symm x′) = (originFractionEquiv (e.symm x))′
  rw [hs,originFractionEquiv_differential]

end OriginFraction

end
end BinomialPowerSums.FifthSolutionRingComparison
