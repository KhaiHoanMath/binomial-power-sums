import BinomialPowerSums.QuarticFifthJointComparison

/-!
# A nontrivial joint automorphism supported on the fifth-power factor

The fifth conifold turn restricts to the joint local solution ring.
Simultaneous comparison transports it to the joint origin ring, where
it fixes every value of the complete quartic horizontal system.
-/

namespace BinomialPowerSums.QuarticFifthJoint

open PeriodSubquotient RelativePeriodAlgebra FifthComplex DifferentialMatrix FifthLocal
open scoped Differential RatFunc
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] rationalParameter rationalAlgebra parameter rationalDifferentialAlgebra
attribute [local instance] Origin.algebra Origin.constantAlgebra Origin.differential Origin.differentialAlgebra
attribute [local instance] Origin.constantTower Origin.ringDifferential Conifold.ringDifferential
attribute [local instance] ConifoldModule.baseAlgebra ConifoldModule.logBaseAlgebra
attribute [local instance] FifthConifoldComplex.complexAlgebra
attribute [local instance] FifthConifoldComplex.rationalTower
attribute [local instance] FifthConifoldComplex.complexDifferentialAlgebra
attribute [local instance] FifthConifoldComplex.constantTower
attribute [local instance] FifthSolutionField.baseAlgebra
set_option backward.isDefEq.respectTransparency false

local instance : Differential ConifoldField.Field := ⟨ConifoldField.originalDerivative⟩

private theorem exists_localTurn :
    ∃ e : Conifold.Ring ≃ₐ[K] Conifold.Ring,
      (∀ x, (e x : ConifoldField.Field) = FifthConifoldTransport.ambientTurn x) ∧
      ∀ x, e x′ = (e x)′ := by
  exact differential_map_solutionRing_automorphism FifthConifoldComplex.constants
    systemMatrix Conifold.fundamentalUnit Conifold.equation
    (FifthConifoldTransport.ambientTurn.toAlgHom.comp Conifold.Ring.val)
    (fun x => (FifthConifoldTransport.ambientTurn_differential x).symm)

def localTurn : Conifold.Ring ≃ₐ[K] Conifold.Ring := Classical.choose exists_localTurn

@[simp] theorem localTurn_coe (x : Conifold.Ring) :
    (localTurn x : ConifoldField.Field) = FifthConifoldTransport.ambientTurn x :=
  (Classical.choose_spec exists_localTurn).1 x

theorem localTurn_differential (x : Conifold.Ring) : localTurn x′ = (localTurn x)′ :=
  (Classical.choose_spec exists_localTurn).2 x

def comparison : Origin.Ring ≃ₐ[K] Conifold.Ring :=
  Classical.choose origin_conifold_differential_equivalence

theorem comparison_differential (x : Origin.Ring) : comparison x′ = (comparison x)′ :=
  Classical.choose_spec origin_conifold_differential_equivalence x

private theorem comparison_symm_differential (x : Conifold.Ring) :
    comparison.symm x′ = (comparison.symm x)′ := by
  apply comparison.injective
  simpa only [comparison.apply_symm_apply] using
    (comparison_differential (comparison.symm x)).symm

def turn : Origin.Ring ≃ₐ[K] Origin.Ring :=
  comparison.trans (localTurn.trans comparison.symm)

theorem turn_differential (x : Origin.Ring) : turn x′ = (turn x)′ := by
  change comparison.symm (localTurn (comparison x′)) =
    (comparison.symm (localTurn (comparison x)))′
  rw [comparison_differential,localTurn_differential,comparison_symm_differential]

def ambientComparison : Origin.Ring →ₐ[K] ConifoldField.Field :=
  Conifold.Ring.val.comp comparison.toAlgHom

private theorem ambientComparison_apply (x : Origin.Ring) :
    ambientComparison x = (comparison x : ConifoldField.Field) := rfl

private theorem ambientTurn_apply (x : ConifoldField.Field) :
    FifthConifoldTransport.ambientTurn x = ConifoldField.turn x := rfl

theorem ambientComparison_differential (x : Origin.Ring) :
    ambientComparison x′ = (ambientComparison x)′ :=
  congrArg (fun a : Conifold.Ring => (a : ConifoldField.Field)) (comparison_differential x)

/-- Simultaneous transport fixes the entire actual origin quartic system. -/
theorem turn_quarticFunctional (j : Fin 3) (v : QuarticComplex.Module) :
    turn (Origin.quarticFunctional j v) = Origin.quarticFunctional j v := by
  apply comparison.injective
  change comparison (comparison.symm
    (localTurn (comparison (Origin.quarticFunctional j v)))) = _
  rw [comparison.apply_symm_apply]
  apply Subtype.ext
  rw [localTurn_coe]
  let f : QuarticComplex.Module →ₗ[K] ConifoldField.Field :=
    ambientComparison.toLinearMap.comp (Origin.quarticFunctional j)
  have hf : QuarticComplex.connection.IsSolution f := by
    intro w
    change (ambientComparison (Origin.quarticFunctional j w))′ =
      ambientComparison (Origin.quarticFunctional j (QuarticComplex.connection.deriv w))
    rw [← ambientComparison_differential,Origin.quarticFunctional_solution j]
  have he : f v = (comparison (Origin.quarticFunctional j v) : ConifoldField.Field) := by
    change ambientComparison (Origin.quarticFunctional j v) = _
    exact ambientComparison_apply _
  rw [ambientTurn_apply,← he]
  exact (QuarticAtFifthConifold.every_solution_fixed f hf v).trans he

private abbrev FifthRing := FifthSolutionRingComparison.ConifoldRing

local instance : Algebra FifthRing (FractionRing FifthRing) := OreLocalization.instAlgebra
local instance : Algebra K (FractionRing FifthRing) :=
  OreLocalization.instAlgebra (R₀ := K) (R := FifthRing)

private theorem fifth_ring_turn_moves :
    ∃ x : FifthRing, FifthConifoldTransport.ringTurn x ≠ x := by
  by_contra h
  push Not at h
  have hf : ∀ x : FractionRing FifthRing, FifthConifoldTransport.fractionTurn x = x := by
    intro x
    obtain ⟨a,b,_,rfl⟩ := IsFractionRing.div_surjective FifthRing x
    simp only [map_div₀,FifthConifoldTransport.fractionTurn,
      DifferentialFraction.equivalence_algebraMap,h]
  apply FifthConifoldTransport.conifoldTurn_ne_one
  apply Subtype.ext
  apply AlgEquiv.ext
  intro x
  change FifthConifoldTransport.comparison
    (FifthConifoldTransport.fractionTurn (FifthConifoldTransport.comparison.symm x)) = x
  rw [hf,FifthConifoldTransport.comparison.apply_symm_apply]

private def fifthInclusion : FifthRing →ₐ[K] Conifold.Ring :=
  Subalgebra.inclusion (solutionRing_directSum_right
    QuarticAtFifthConifold.fundamentalUnit FifthConifoldComplex.fundamentalUnit)

private theorem fifthInclusion_coe (x : FifthRing) :
    (fifthInclusion x : ConifoldField.Field) = (x : ConifoldField.Field) :=
  Subalgebra.coe_inclusion _ x

private theorem fifthInclusion_injective : Function.Injective fifthInclusion :=
  Subalgebra.inclusion_injective _

private theorem fifth_ringTurn_coe (x : FifthRing) :
    (FifthConifoldTransport.ringTurn x : ConifoldField.Field) =
      FifthConifoldTransport.ambientTurn (x : ConifoldField.Field) := rfl

private theorem localTurn_fifthInclusion (x : FifthRing) :
    localTurn (fifthInclusion x) = fifthInclusion (FifthConifoldTransport.ringTurn x) := by
  apply Subtype.ext
  rw [localTurn_coe,fifthInclusion_coe,fifthInclusion_coe,fifth_ringTurn_coe]

theorem localTurn_ne_one : localTurn ≠ 1 := by
  intro h
  obtain ⟨x,hx⟩ := fifth_ring_turn_moves
  apply hx
  apply fifthInclusion_injective
  have he := localTurn_fifthInclusion x
  rw [h,AlgEquiv.one_apply] at he
  exact he.symm

theorem turn_ne_one : turn ≠ 1 := by
  intro h
  apply localTurn_ne_one
  apply AlgEquiv.ext
  intro x
  have he := congrArg (fun e : Origin.Ring ≃ₐ[K] Origin.Ring =>
    comparison (e (comparison.symm x))) h
  simpa only [turn,AlgEquiv.trans_apply,comparison.apply_symm_apply,
    AlgEquiv.one_apply] using he

/-- A genuine nonidentity differential automorphism of the actual joint
origin ring fixes every horizontal quartic value. -/
theorem exists_supported_automorphism :
    ∃ σ : Origin.Ring ≃ₐ[K] Origin.Ring,
      (∀ x, σ x′ = (σ x)′) ∧ σ ≠ 1 ∧
      ∀ j v, σ (Origin.quarticFunctional j v) = Origin.quarticFunctional j v :=
  ⟨turn,turn_differential,turn_ne_one,turn_quarticFunctional⟩

attribute [local instance] DifferentialFraction.differential

local instance : Algebra Origin.Ring (FractionRing Origin.Ring) := OreLocalization.instAlgebra
local instance : Algebra K (FractionRing Origin.Ring) :=
  OreLocalization.instAlgebra (R₀ := K) (R := Origin.Ring)

def fractionTurn : FractionRing Origin.Ring ≃ₐ[K] FractionRing Origin.Ring :=
  DifferentialFraction.equivalence turn

theorem fractionTurn_differential (x : FractionRing Origin.Ring) :
    fractionTurn x′ = (fractionTurn x)′ :=
  DifferentialFraction.equivalence_differential turn turn_differential x

theorem fractionTurn_ne_one : fractionTurn ≠ 1 := by
  intro h
  apply turn_ne_one
  apply AlgEquiv.ext
  intro x
  apply IsFractionRing.injective Origin.Ring (FractionRing Origin.Ring)
  have he := congrArg (fun e : FractionRing Origin.Ring ≃ₐ[K] FractionRing Origin.Ring =>
    e (algebraMap Origin.Ring (FractionRing Origin.Ring) x)) h
  simpa only [fractionTurn,DifferentialFraction.equivalence_algebraMap,
    AlgEquiv.one_apply] using he

theorem fractionTurn_quarticFunctional (j : Fin 3) (v : QuarticComplex.Module) :
    fractionTurn (algebraMap Origin.Ring (FractionRing Origin.Ring) (Origin.quarticFunctional j v)) =
      algebraMap Origin.Ring (FractionRing Origin.Ring) (Origin.quarticFunctional j v) := by
  rw [fractionTurn,DifferentialFraction.equivalence_algebraMap,turn_quarticFunctional]

/-- The supported nontrivial automorphism also acts on the generated
joint differential solution field. -/
theorem exists_supported_field_automorphism :
    ∃ σ : FractionRing Origin.Ring ≃ₐ[K] FractionRing Origin.Ring,
      (∀ x, σ x′ = (σ x)′) ∧ σ ≠ 1 ∧
      ∀ j v, σ (algebraMap Origin.Ring (FractionRing Origin.Ring) (Origin.quarticFunctional j v)) =
        algebraMap Origin.Ring (FractionRing Origin.Ring) (Origin.quarticFunctional j v) :=
  ⟨fractionTurn,fractionTurn_differential,fractionTurn_ne_one,fractionTurn_quarticFunctional⟩

end
end BinomialPowerSums.QuarticFifthJoint
