import BinomialPowerSums.FifthOriginFixedSolution
import BinomialPowerSums.FifthFullGalois

/-!
# Rational correction in the actual fifth solution field

The actual full symplectic group contains a central automorphism acting
as minus the identity on every homogeneous solution. Sah's elementary
identity then makes twice an inhomogeneous solution plus a homogeneous
correction invariant. The certified fixed-field theorem makes that
correction rational. If the original solution is origin-fixed, the
homogeneous correction is a scalar seed.
-/

namespace BinomialPowerSums.FifthRationalCorrection

open PeriodSubquotient FifthComplex FifthSolutionField FifthConifoldCoordinates FifthTransvectionOrbit
open scoped Differential RatFunc
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] FifthComplex.parameter
attribute [local instance] FifthSolutionField.baseAlgebra FifthSolutionField.differential
attribute [local instance] FifthSolutionField.differentialAlgebra
attribute [local instance] FifthSolutionField.constantAlgebra FifthSolutionField.constantTower
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 2000
set_option maxHeartbeats 600000

local instance : _root_.Module K Extension :=
  @Algebra.toModule K Extension _ _ FifthSolutionField.baseAlgebra
local instance : _root_.Module ℂ Extension :=
  @Algebra.toModule ℂ Extension _ _ FifthSolutionField.constantAlgebra

private theorem exists_negation : ∃ a : Automorphism,
    actionEquiv a = LinearEquiv.neg ℂ := by
  obtain ⟨a,ha⟩ := symplecticRepresentation_bijective.2
    ⟨LinearEquiv.neg ℂ,by intro x y; simp⟩
  exact ⟨a,congrArg Subtype.val ha⟩

/-- The central actual automorphism acting by minus the identity on
all fifth-power homogeneous solutions. -/
def negation : Automorphism := Classical.choose exists_negation

theorem negation_action : actionEquiv negation = LinearEquiv.neg ℂ :=
  Classical.choose_spec exists_negation

theorem negation_central (σ : Automorphism) : Commute negation σ := by
  change negation*σ = σ*negation
  apply actionHom_injective
  rw [map_mul,map_mul]
  apply LinearEquiv.ext
  intro c
  change actionEquiv negation (actionEquiv σ c) = actionEquiv σ (actionEquiv negation c)
  simp only [negation_action,LinearEquiv.neg_apply,map_neg]

private theorem negation_commutes_value (σ : Automorphism) (x : Extension) :
    negation.val (σ.val x) = σ.val (negation.val x) :=
  congrArg (fun a : Automorphism => a.val x) (negation_central σ).eq

/-- The central actual automorphism negates every horizontal
functional, not merely the four chosen fundamental columns. -/
theorem negation_horizontal (f : FifthComplex.Module →ₗ[K] Extension)
    (hf : connection.IsSolution f) (v : FifthComplex.Module) :
    negation.val (f v) = -(f v) := by
  obtain ⟨c,hc⟩ := Connection.constant_coordinates connection basisFunctional
    basisFunctional_solution basisFunctional_independent basisFunctional_span
    (fun a ha => (constants a).mp ha) f hf
  have hv : f v = originSystem c v := hc v
  rw [hv,originSystem_action]
  have hn : (actionMatrix negation).mulVec c = -c := by
    simpa only [actionEquiv_apply,LinearEquiv.neg_apply] using
      congrArg (fun e : Vector ≃ₗ[ℂ] Vector => e c) negation_action
  rw [hn]
  exact congrFun (originSystem.map_neg c) v

/-- If all automorphism differences of an actual fifth-field-valued
functional are homogeneous, its central symmetrization is rational. -/
theorem rational_symmetrization (f : FifthComplex.Module →ₗ[K] Extension)
    (hhom : ∀ σ : Automorphism,
      connection.IsSolution (σ.val.toLinearMap.comp f-f)) (v : FifthComplex.Module) :
    ∃ b : K, algebraMap K Extension b = f v+negation.val (f v) := by
  apply fixed_element_mem_base
  intro σ
  have h := negation_horizontal (σ.val.toLinearMap.comp f-f) (hhom σ) v
  change negation.val (σ.val (f v)-f v) = -(σ.val (f v)-f v) at h
  rw [map_sub,negation_commutes_value] at h
  rw [map_add]
  linear_combination h

/-- An origin-fixed actual fifth-field-valued functional whose Galois
differences are homogeneous is a rational functional plus one scalar
seed functional. This supplies the precise corrected-solution input
for companion nonsplitting. -/
theorem rational_plus_seed (f : FifthComplex.Module →ₗ[K] Extension)
    (hhom : ∀ σ : Automorphism,
      connection.IsSolution (σ.val.toLinearMap.comp f-f))
    (hfix : ∀ v, originTurn.val (f v) = f v) :
    ∃ c : ℂ, ∀ v, ∃ b : K,
      f v = algebraMap K Extension b+algebraMap ℂ Extension c*basisFunctional 3 v := by
  let u : FifthComplex.Module →ₗ[K] Extension := negation.val.toLinearMap.comp f-f
  have hu : connection.IsSolution u := hhom negation
  have hufix (v : FifthComplex.Module) : originTurn.val (u v) = u v := by
    change originTurn.val (negation.val (f v)-f v) = negation.val (f v)-f v
    rw [map_sub,← negation_commutes_value,hfix]
  obtain ⟨c,hc⟩ := FifthOriginFixedSolution.fixed_horizontal u hu hufix
  refine ⟨-c/2,fun v => ?_⟩
  obtain ⟨b,hb⟩ := rational_symmetrization f hhom v
  refine ⟨b/2,?_⟩
  have hv := hc v
  change negation.val (f v)-f v = algebraMap ℂ Extension c*basisFunctional 3 v at hv
  simp only [map_div₀,map_neg,map_ofNat]
  linear_combination (1/2 : Extension)*hb.symm-(1/2 : Extension)*hv

end
end BinomialPowerSums.FifthRationalCorrection
