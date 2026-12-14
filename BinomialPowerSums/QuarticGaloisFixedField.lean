import BinomialPowerSums.QuarticSolutionAutomorphisms
import BinomialPowerSums.FifthGaloisFixedField
import BinomialPowerSums.GaloisIrreducibilityDescent

/-!
# Fixed field and irreducible Galois action for the quartic seed

The actual quartic solution field is the fraction field of its generated
solution ring. Differential simplicity and the fixed-field theorem
then apply to the complete differential automorphism group. Descent
and the proved simplicity of the actual quartic module give
an irreducible three-dimensional complex representation.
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

local instance quarticFixedLaurentDifferential : Differential L := ⟨CompanionJets.laurentD⟩
local instance quarticFixedLogDifferential : Differential E := ⟨QuarticJet.Frobenius.logDerivative⟩
local instance quarticFixedLaurentCharZero : CharZero L :=
  charZero_of_injective_algebraMap (algebraMap ℂ L).injective

/-- The rational connection matrix of the actual rank-three module. -/
def systemMatrix : Matrix (Fin 3) (Fin 3) K :=
  fun i j => connection.deriv (Pi.single i 1) j

/-- The actual invertible matrix satisfies a linear differential system
whose coefficients belong to ℂ(z). -/
theorem fundamentalMatrix_equation :
    (fun i j => (fundamentalMatrix i j)′) =
      systemMatrix.map (algebraMap K Extension)*fundamentalMatrix := by
  funext i j
  change (basisFunctional j (Pi.single i 1))′ = _
  rw [basisFunctional_solution j]
  have he (v : QuarticComplex.Module) : basisFunctional j v =
      ∑ k, algebraMap K Extension (v k)*basisFunctional j (Pi.single k 1) := by
    conv_lhs => rw [← (Pi.basisFun K (Fin 3)).sum_repr v]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [map_smul]
    simp only [Pi.basisFun_apply,Pi.basisFun_repr,Algebra.smul_def]
  exact he (connection.deriv (Pi.single i 1))

open DifferentialMatrix

/-- The certified origin fundamental matrix as an invertible matrix. -/
def originUnit : (Matrix (Fin 3) (Fin 3) QuarticSolutionField.Extension)ˣ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero QuarticSolutionField.fundamentalMatrix
    QuarticSolutionField.fundamentalMatrix_determinant_ne_zero

theorem origin_equation : derivative (originUnit : Matrix (Fin 3) (Fin 3)
    QuarticSolutionField.Extension) =
    QuarticSolutionField.systemMatrix.map (algebraMap K QuarticSolutionField.Extension)*originUnit :=
  QuarticSolutionField.fundamentalMatrix_equation

abbrev OriginRing := solutionRing (K := K) originUnit
@[instance_reducible] def originDifferential : Differential OriginRing :=
  ringDifferential systemMatrix originUnit origin_equation
attribute [local instance] originDifferential DifferentialFraction.differential
local instance : Algebra OriginRing (FractionRing OriginRing) := OreLocalization.instAlgebra
local instance : Algebra K (FractionRing OriginRing) := OreLocalization.instAlgebra (R₀ := K) (R := OriginRing)

/-- Embed the origin solution-ring fraction field in the previously
constructed actual differential solution field. -/
def originFractionMap : FractionRing OriginRing →ₐ[K] QuarticSolutionField.Extension :=
  DifferentialFraction.embedding (K := K) (R := OriginRing)
    (L := QuarticSolutionField.Extension)
    (OriginRing.val : OriginRing →ₐ[K] QuarticSolutionField.Extension)
    Subtype.val_injective

@[simp] theorem originFractionMap_algebraMap (a : OriginRing) :
    originFractionMap (algebraMap OriginRing (FractionRing OriginRing) a) =
      (a : QuarticSolutionField.Extension) := by
  exact DifferentialFraction.embedding_algebraMap
    (OriginRing.val : OriginRing →ₐ[K] QuarticSolutionField.Extension) Subtype.val_injective a

theorem originFractionMap_surjective : Function.Surjective originFractionMap := by
  let ψ : FractionRing OriginRing →ₐ[K] E := QuarticSolutionField.field.val.comp originFractionMap
  have hcontain : QuarticSolutionField.field ≤ ψ.fieldRange := by
    apply le_trans QuarticSolutionField.generated_by_fundamental_matrix.le
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨⟨i,j⟩,rfl⟩
    let a : OriginRing := ⟨(originUnit : Matrix (Fin 3) (Fin 3)
      QuarticSolutionField.Extension) j i,coordinate_mem_solutionRing originUnit (.inl (j,i))⟩
    refine ⟨algebraMap OriginRing (FractionRing OriginRing) a,?_⟩
    change (originFractionMap (algebraMap OriginRing (FractionRing OriginRing) a) : E) = _
    rw [originFractionMap_algebraMap]
    exact QuarticSolutionField.functional_single i j
  intro x
  obtain ⟨a,ha⟩ := hcontain x.property
  exact ⟨a,Subtype.ext ha⟩

/-- The fraction-field model agrees with the actual origin solution
field already used by the faithful representation. -/
def originFractionEquiv : FractionRing OriginRing ≃ₐ[K] QuarticSolutionField.Extension :=
  AlgEquiv.ofBijective originFractionMap
    ⟨originFractionMap.injective,originFractionMap_surjective⟩

theorem originFractionEquiv_differential (x : FractionRing OriginRing) :
    originFractionEquiv x′ = (originFractionEquiv x)′ := by
  change originFractionMap x′ = (originFractionMap x)′
  exact DifferentialFraction.embedding_differential (K := K) (R := OriginRing)
    (L := QuarticSolutionField.Extension)
    (OriginRing.val : OriginRing →ₐ[K] QuarticSolutionField.Extension)
    Subtype.val_injective (fun _ => rfl) x

/-- The actual origin extension is the fraction field of its fundamental
solution ring. -/
theorem originFractionRing : IsFractionRing OriginRing Extension := by
  let e : FractionRing OriginRing ≃ₐ[OriginRing] Extension :=
    { originFractionEquiv.toRingEquiv with
      commutes' := fun a => originFractionMap_algebraMap a }
  exact IsFractionRing.of_algEquiv e

attribute [local instance] originFractionRing

/-- The fixed field of the complete actual differential automorphism
group is exactly the rational-function parameter field. -/
theorem fixed_element_mem_base (x : Extension)
    (hx : ∀ σ : Automorphism, σ.val x = x) :
    ∃ a : K, algebraMap K Extension a = x := by
  exact DifferentialMatrix.fixed_element_mem_base
    (fun a ha => (constants a).mp ha)
    (fun c => (constants _).mpr ⟨c,rfl⟩)
    systemMatrix originUnit origin_equation x (fun σ hσ => hx ⟨σ,hσ⟩)

/-- Equality of the common fixed field, stated pointwise in both directions. -/
theorem fixed_iff_mem_base (x : Extension) :
    (∀ σ : Automorphism, σ.val x = x) ↔ ∃ a : K, algebraMap K Extension a = x := by
  constructor
  · exact fixed_element_mem_base x
  · rintro ⟨a,rfl⟩ σ
    exact σ.val.commutes a

/-- Differential simplicity is proved for the generated ring itself. -/
theorem origin_solutionRing_simple :
    letI := ringDifferential systemMatrix originUnit origin_equation
    ∀ I : Ideal OriginRing, DifferentialIdeal.Stable I → I = ⊥ ∨ I = ⊤ :=
  solutionRing_differential_simple
    (fun a ha => (constants a).mp ha)
    (fun c => (constants _).mpr ⟨c,rfl⟩)
    systemMatrix originUnit origin_equation
private def descentData : GaloisIrreducibilityDescent.Data K ℂ Extension (Fin 3) Automorphism where
  connection := QuarticComplex.connection
  u := basisFunctional
  horizontal := fun i v => basisFunctional_solution i v
  constants := fun c => (constants _).mpr ⟨c,rfl⟩
  det_ne_zero := by
    have h := fundamentalMatrix_determinant_ne_zero
    unfold fundamentalMatrix at h
    exact h
  automorphism := fun σ => σ.val
  fixes_constants := automorphism_constant
  actionMatrix := actionMatrix
  action := action_formula
  action_inverse := actionMatrix_mul_inverse

/-- The common fixed-field statement implies irreducibility of the
actual constant-matrix representation. The proof uses the unconditional
simplicity of the actual ordinary quartic module over ℂ(z). -/
theorem irreducible_of_fixed_field
    (hfixed : ∀ x : Extension, (∀ σ : Automorphism, σ.val x = x) →
      ∃ a : K, algebraMap K Extension a = x)
    (S : Submodule ℂ (Fin 3 → ℂ))
    (hS : ∀ σ : Automorphism, ∀ c ∈ S, (actionMatrix σ).mulVec c ∈ S) :
    S = ⊥ ∨ S = ⊤ :=
  descentData.irreducible_of_fixed_field QuarticComplex.simple.2 hfixed S hS

theorem representation_irreducible (S : Submodule ℂ (Fin 3 → ℂ))
    (hS : ∀ σ : Automorphism, ∀ c ∈ S, (actionMatrix σ).mulVec c ∈ S) :
    S = ⊥ ∨ S = ⊤ := irreducible_of_fixed_field fixed_element_mem_base S hS

end
end BinomialPowerSums.QuarticSolutionField
