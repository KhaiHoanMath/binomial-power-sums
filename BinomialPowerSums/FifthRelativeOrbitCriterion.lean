import BinomialPowerSums.FifthFullGalois
import BinomialPowerSums.SymplecticNormalTransvections

/-!
# A relative orbit criterion for the actual fifth-power solution field

A coefficient field in a joint differential extension is fixed by a
normal subgroup of the actual fifth-power automorphism group. If every
fifth-power automorphism lifts, and the conifold flow lifts while fixing
the coefficient field, normal transvection generation supplies the full
relative column orbit. Polynomial evaluation then gives independence over
that entire coefficient field.
-/

namespace BinomialPowerSums.FifthRelativeOrbitCriterion

open FifthSolutionField FifthTransvectionOrbit FifthConifoldCoordinates
open scoped Differential RatFunc
noncomputable section
attribute [local instance] FifthSolutionField.baseAlgebra
attribute [local instance] FifthSolutionField.constantAlgebra FifthSolutionField.constantTower
attribute [local instance] FifthSolutionField.differential FifthSolutionField.differentialAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 2000

abbrev K := FifthComplex.K
abbrev F := FifthSolutionField.Extension

variable {S : Type*} [Field S] [aK : Algebra K S] [aF : Algebra F S]

local instance ambientBaseSMul : SMul K S := aK.toSMul
local instance ambientFifthSMul : SMul F S := aF.toSMul
local instance ambientBaseModule : Module K S := @Algebra.toModule K S _ _ aK
local instance ambientFifthModule : Module F S := @Algebra.toModule F S _ _ aF

variable [IsScalarTower K F S] [Differential S]

/-- A differential lift of an actual fifth-power automorphism. -/
structure IsLift (σ : Automorphism) (τ : S ≃ₐ[K] S) : Prop where
  differential : ∀ x : S, τ x′ = (τ x)′
  compatible : ∀ x : F, τ (algebraMap F S x) = algebraMap F S (σ.val x)

omit [IsScalarTower K F S] in
theorem lift_one : IsLift (1 : Automorphism) (1 : S ≃ₐ[K] S) :=
  ⟨fun _ => rfl,fun _ => rfl⟩

omit [IsScalarTower K F S] in
theorem IsLift.mul {σ ρ : Automorphism} {τ ν : S ≃ₐ[K] S}
    (hτ : IsLift σ τ) (hν : IsLift ρ ν) : IsLift (σ*ρ) (τ*ν) := by
  constructor
  · intro x
    change τ (ν x′) = (τ (ν x))′
    rw [hν.differential,hτ.differential]
  · intro x
    change τ (ν (algebraMap F S x)) = algebraMap F S (σ.val (ρ.val x))
    rw [hν.compatible,hτ.compatible]

omit [IsScalarTower K F S] in
theorem IsLift.inv {σ : Automorphism} {τ : S ≃ₐ[K] S}
    (hτ : IsLift σ τ) : IsLift σ⁻¹ τ⁻¹ := by
  constructor
  · intro x
    apply τ.injective
    simpa only [AlgEquiv.aut_inv,AlgEquiv.apply_symm_apply] using
      (hτ.differential (τ.symm x)).symm
  · intro x
    apply τ.injective
    change τ (τ.symm (algebraMap F S x)) =
      τ (algebraMap F S (σ.val.symm x))
    rw [τ.apply_symm_apply,hτ.compatible,σ.val.apply_symm_apply]

/-- Automorphisms admitting a lift fixing the entire coefficient field. -/
def fixedLiftGroup (B : IntermediateField K S) : Subgroup Automorphism where
  carrier := {σ | ∃ τ : S ≃ₐ[K] S, IsLift σ τ ∧ ∀ x ∈ B, τ x = x}
  one_mem' := ⟨1,lift_one,fun _ _ => rfl⟩
  mul_mem' := by
    rintro σ ρ ⟨τ,hτ,hfixτ⟩ ⟨ν,hν,hfixν⟩
    refine ⟨τ*ν,hτ.mul hν,fun x hx => ?_⟩
    change τ (ν x) = x
    rw [hfixν x hx,hfixτ x hx]
  inv_mem' := by
    rintro σ ⟨τ,hτ,hfix⟩
    refine ⟨τ⁻¹,hτ.inv,fun x hx => ?_⟩
    apply τ.injective
    simpa only [AlgEquiv.aut_inv,AlgEquiv.apply_symm_apply] using (hfix x hx).symm

variable (B : IntermediateField K S)
  (hstable : ∀ τ : S ≃ₐ[K] S, (∀ x : S, τ x′ = (τ x)′) →
    ∀ x ∈ B, τ x ∈ B)
  (hlift : ∀ σ : Automorphism, ∃ τ : S ≃ₐ[K] S, IsLift σ τ)
  (hflow : ∀ t : ℂ, ∃ τ : S ≃ₐ[K] S,
    IsLift (FifthConifoldTranslations.conifoldTranslation t) τ ∧ ∀ x ∈ B, τ x = x)

include hstable hlift in
theorem fixedLiftGroup_conjugate (σ ρ : Automorphism) (hρ : ρ ∈ fixedLiftGroup B) :
    σ*ρ*σ⁻¹ ∈ fixedLiftGroup B := by
  obtain ⟨τ,hτ⟩ := hlift σ
  obtain ⟨ν,hν,hfix⟩ := hρ
  refine ⟨τ*ν*τ⁻¹,(hτ.mul hν).mul hτ.inv,fun x hx => ?_⟩
  have hx' : τ⁻¹ x ∈ B := hstable τ⁻¹ hτ.inv.differential x hx
  change τ.symm x ∈ B at hx'
  change τ (ν (τ.symm x)) = x
  rw [hfix (τ.symm x) hx',τ.apply_symm_apply]

include hstable hlift hflow in
/-- The relative subgroup has every nonzero constant-vector orbit. -/
theorem relative_column_orbit (j : Fin 4) (c : Fin 4 → ℂ) (hc : c ≠ 0) :
    ∃ σ : Automorphism, σ ∈ fixedLiftGroup B ∧ ∀ i, actionMatrix σ i j = c i := by
  let H := (fixedLiftGroup B).map actionHom
  have hconj : ∀ e : Vector ≃ₗ[ℂ] Vector,
      (∀ x y, symplecticForm (e x) (e y) = symplecticForm x y) →
      ∀ g ∈ H, e*g*e⁻¹ ∈ H := by
    intro e he g hg
    obtain ⟨σ,hσ⟩ := symplecticRepresentation_bijective.2 ⟨e,he⟩
    have hσ' : actionHom σ = e := congrArg Subtype.val hσ
    obtain ⟨ρ,hρ,rfl⟩ := hg
    refine ⟨σ*ρ*σ⁻¹,fixedLiftGroup_conjugate B hstable hlift σ ρ hρ,?_⟩
    simp only [map_mul,map_inv,hσ']
  have haxis : SymplecticTransvectionClosure.Axis symplecticForm
      FifthSymplectic.Solutions.complexGram_alternating H vanishingVector := by
    intro t
    let σ := FifthConifoldTranslations.conifoldTranslation (t/transvectionScale)
    obtain ⟨τ,hτ,hfix⟩ := hflow (t/transvectionScale)
    refine ⟨σ,⟨τ,hτ,hfix⟩,?_⟩
    apply LinearEquiv.ext
    intro x
    change (actionMatrix (FifthConifoldTranslations.conifoldTranslation
      (t/transvectionScale))).mulVec x = _
    rw [actionMatrix_transvection,div_mul_cancel₀ t transvectionScale_ne_zero]
  have hj : (Pi.single j (1 : ℂ) : Vector) ≠ 0 := by
    intro h
    have hh := congrFun h j
    simp at hh
  obtain ⟨e,he,hej⟩ := SymplecticNormalTransvections.transitive_of_normal
    symplecticForm FifthSymplectic.Solutions.complexGram_alternating
    FifthSymplectic.Solutions.complexGram_nondegenerate H hconj vanishingVector
    vanishingVector_ne_zero haxis (Pi.single j 1) c hj hc
  obtain ⟨σ,hσ,rfl⟩ := he
  refine ⟨σ,hσ,fun i => ?_⟩
  change (actionMatrix σ).mulVec (Pi.single j 1) = c at hej
  simpa only [Matrix.mulVec_single_one,Matrix.col_apply] using congrFun hej i

variable [Algebra ℂ S] [IsScalarTower ℂ K S] [IsScalarTower ℂ F S]

include hstable hlift hflow in
omit [IsScalarTower ℂ K S] in
/-- Full relative column independence, with any nonzero rational scaling. -/
theorem scaled_column_independent (j : Fin 4) (a : K) (ha : a ≠ 0) :
    AlgebraicIndependent B
      (fun i : Fin 4 => algebraMap F S
        (algebraMap K F a * fundamentalMatrix i j)) := by
  let Y : Matrix (Fin 4) (Fin 4) S := fundamentalMatrix.map (algebraMap F S)
  have hYdet : Y.det ≠ 0 := by
    change ((algebraMap F S).mapMatrix fundamentalMatrix).det ≠ 0
    rw [← RingHom.map_det]
    exact (map_ne_zero_iff _ (algebraMap F S).injective).mpr
      fundamentalMatrix_determinant_ne_zero
  have hY : Function.Surjective Y.mulVecLin :=
    Matrix.mulVec_surjective_iff_isUnit.mpr
      (Y.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hYdet))
  let a' : S := algebraMap K S a
  have ha' : a' ≠ 0 := (map_ne_zero_iff _ (algebraMap K S).injective).mpr ha
  let M : Matrix (Fin 4) (Fin 4) S := fun i r => a' * Y i r
  let T := M.mulVecLin
  have hTi (y : Fin 4 → S) (i : Fin 4) : T y i = a' * Y.mulVecLin y i := by
    change (∑ r, (a' * Y i r) * y r) = a' * (∑ r, Y i r * y r)
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r _
    exact mul_assoc _ _ _
  have hT : Function.Surjective T := by
    intro x
    obtain ⟨y,hy⟩ := hY (fun i => a'⁻¹ * x i)
    refine ⟨y,?_⟩
    funext i
    rw [hTi,hy]
    exact mul_inv_cancel_left₀ ha' (x i)
  apply PolynomialOrbit.independent_of_constant_orbit (C := ℂ) T hT
  intro c hc
  obtain ⟨σ,hσ,hcol⟩ := relative_column_orbit B hstable hlift hflow j c hc
  obtain ⟨τ,hτ,hfix⟩ := hσ
  let e : S ≃ₐ[B] S :=
    { τ.toRingEquiv with commutes' := fun b => hfix b b.property }
  refine ⟨e,?_⟩
  funext i
  change τ (algebraMap F S (algebraMap K F a * basisFunctional j (Pi.single i 1))) = _
  rw [hτ.compatible,map_mul,σ.val.commutes,action_formula,map_mul,map_sum,hTi]
  change algebraMap F S (algebraMap K F a) *
      (∑ r, algebraMap F S (algebraMap ℂ F (actionMatrix σ r j) *
        basisFunctional r (Pi.single i 1))) =
    a' * (∑ r, Y i r * algebraMap ℂ S (c r))
  rw [← IsScalarTower.algebraMap_apply K F S]
  congr 1
  apply Finset.sum_congr rfl
  intro r _
  rw [map_mul,hcol,← IsScalarTower.algebraMap_apply ℂ F S]
  exact mul_comm _ _

end
end BinomialPowerSums.FifthRelativeOrbitCriterion
