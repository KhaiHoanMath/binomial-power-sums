import BinomialPowerSums.FifthCompanionRelativeBasis
import BinomialPowerSums.PolynomialTranslationAutomorphisms

/-!
# Every fifth-power companion translation is an actual differential automorphism

The eight positive-companion jets are independent rational coordinates
over the homogeneous fifth-power solution field. Translating them by
any two homogeneous solutions therefore gives an actual automorphism.
The affine differential equations prove that the automorphism commutes
with the derivation. These translations exhaust the relative
differential Galois group, with unique complex constant coordinates.
-/

namespace BinomialPowerSums.FifthCompanionGalois

open PeriodSubquotient RelativePeriodAlgebra FifthComplex FifthCompanionField
open FifthCompanionTranslations FifthConifoldCoordinates
open PrimeJet Companions PolynomialTranslation
open scoped Differential PowerSeries LaurentSeries RatFunc
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] rationalParameter rationalAlgebra FifthComplex.parameter
attribute [local instance] rationalDifferentialAlgebra logarithmAlgebra
attribute [local instance] rationalLogarithmTower laurentLogarithmTower logarithmDifferentialAlgebra
attribute [local instance] QuarticJet.Frobenius.baseAlgebra QuarticJet.Frobenius.logBaseAlgebra
attribute [local instance] FifthSolutionField.baseAlgebra FifthSolutionField.inclusionAlgebra
attribute [local instance] FifthSolutionField.baseInclusionTower FifthSolutionField.differential
attribute [local instance] FifthSolutionField.differentialAlgebra
attribute [local instance] FifthSolutionField.inclusionDifferentialAlgebra
attribute [local instance] FifthSolutionField.constantAlgebra FifthSolutionField.constantTower
attribute [local instance] FifthSolutionField.constantInclusionTower
attribute [local instance] FifthCompanionField.baseAlgebra FifthCompanionField.inclusionAlgebra
attribute [local instance] FifthCompanionField.baseInclusionTower FifthCompanionField.differential
attribute [local instance] FifthCompanionField.differentialAlgebra
attribute [local instance] FifthCompanionField.inclusionDifferentialAlgebra
attribute [local instance] FifthCompanionField.constantAlgebra FifthCompanionField.constantTower
attribute [local instance] FifthCompanionField.constantInclusionTower
attribute [local instance] homogeneousAlgebra homogeneousTower homogeneousConstantTower
attribute [local instance] homogeneousInclusionTower homogeneousDifferentialAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 2000

local notation "B" => FifthSolutionField.Extension
local notation "S" => FifthCompanionField.Extension

local instance : Differential L := ⟨CompanionJets.laurentD⟩
local instance : Differential E := ⟨QuarticJet.Frobenius.logDerivative⟩
local instance : _root_.Module K B := @Algebra.toModule K B _ _ FifthSolutionField.baseAlgebra
local instance : _root_.Module K S := @Algebra.toModule K S _ _ FifthCompanionField.baseAlgebra
local instance : _root_.Module ℂ B := @Algebra.toModule ℂ B _ _ FifthSolutionField.constantAlgebra
local instance : _root_.Module ℂ S := @Algebra.toModule ℂ S _ _ FifthCompanionField.constantAlgebra
local instance : _root_.Module B S := @Algebra.toModule B S _ _ homogeneousAlgebra

/-- The homogeneous solution with prescribed complex coordinates,
packaged as a functional over the parameter field. -/
def homogeneousFunctional (c : Vector) : FifthComplex.Module →ₗ[K] B where
  toFun := originSystem c
  map_add' v w := by
    simp only [originSystem,LinearMap.coe_mk,AddHom.coe_mk,map_add,mul_add,
      Finset.sum_add_distrib]
  map_smul' a v := by
    change (∑ i : Fin 4, algebraMap ℂ B (c i)*
      FifthSolutionField.basisFunctional i (a • v)) =
      a • ∑ i : Fin 4, algebraMap ℂ B (c i)*FifthSolutionField.basisFunctional i v
    simp only [map_smul]
    simp only [Algebra.smul_def,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring

@[simp] theorem homogeneousFunctional_apply (c : Vector) (v : FifthComplex.Module) :
    homogeneousFunctional c v = originSystem c v := rfl

theorem originSystem_derivative (c : Vector) (v : FifthComplex.Module) :
    (originSystem c v)′ = originSystem c (connection.deriv v) := by
  change (∑ i : Fin 4, algebraMap ℂ B (c i)*FifthSolutionField.basisFunctional i v)′ =
    ∑ i : Fin 4, algebraMap ℂ B (c i)*
      FifthSolutionField.basisFunctional i (connection.deriv v)
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hc : (algebraMap ℂ B (c i))′ = 0 :=
    (FifthSolutionField.constants _).mpr ⟨c i,rfl⟩
  rw [Derivation.leibniz,hc,FifthSolutionField.basisFunctional_solution]
  simp only [smul_eq_mul,mul_zero,add_zero]

/-- The actual automorphism translating the two positive companion
columns by two independently prescribed homogeneous solutions. -/
def translation (d : Fin 2 → Vector) : S ≃ₐ[B] S :=
  Classical.choose (exists_translation_automorphism tuple
    eight_jets_over_homogeneous tuple_generates (direction d))

theorem translation_tuple (d : Fin 2 → Vector) (p : Fin 2 × Fin 4) :
    translation d (tuple p) = tuple p+algebraMap B S (direction d p) :=
  Classical.choose_spec (exists_translation_automorphism tuple
    eight_jets_over_homogeneous tuple_generates (direction d)) p

/-- The coordinate translation has the expected action on the entire
companion functionals, not just their four initial coordinates. -/
theorem translation_functional (d : Fin 2 → Vector) (j : Fin 2)
    (v : FifthComplex.Module) :
    translation d (companionFunctional j v) = companionFunctional j v+
      algebraMap B S (originSystem (d j) v) := by
  let H : FifthComplex.Module →ₗ[K] S :=
    homogeneousEmbedding.toLinearMap.comp (homogeneousFunctional (d j))
  have he : ((translation d).restrictScalars K).toLinearMap.comp (companionFunctional j) =
      companionFunctional j+H := by
    apply (Pi.basisFun K (Fin 4)).ext
    intro i
    simp only [Pi.basisFun_apply]
    change translation d (tuple (j,i)) = tuple (j,i)+algebraMap B S (direction d (j,i))
    exact translation_tuple d (j,i)
  exact LinearMap.congr_fun he v

/-- Every constructed translation is differential. The verification
uses the rational inhomogeneous defects and the homogeneous solution
equations, then extends from the eight field generators. -/
theorem translation_differential (d : Fin 2 → Vector) (x : S) :
    (translation d x)′ = translation d x′ := by
  apply differential_of_generators
    (D := (Differential.deriv : Derivation ℤ S S))
    (fun a : B => ⟨a′,deriv_algebraMap a⟩)
    tuple tuple_generates (translation d) ?_ x
  intro p
  rw [translation_tuple,map_add,deriv_algebraMap]
  change (tuple p)′+algebraMap B S ((originSystem (d p.1) (Pi.single p.2 1))′) =
    translation d (tuple p)′
  rw [originSystem_derivative]
  obtain ⟨q,hq⟩ := companionFunctional_defect p.1 (Pi.single p.2 1)
  change (tuple p)′-companionFunctional p.1 (connection.deriv (Pi.single p.2 1)) =
    algebraMap K S q at hq
  rw [sub_eq_iff_eq_add.mp hq,map_add,translation_functional]
  have hqfix : translation d (algebraMap K S q) = algebraMap K S q :=
    (translation d).commutes (algebraMap K B q)
  rw [hqfix]
  ring

/-- Two relative automorphisms agreeing on the eight jets agree on
the complete augmented field. -/
theorem ext_tuple {σ τ : S ≃ₐ[B] S} (h : ∀ p, σ (tuple p) = τ (tuple p)) : σ = τ := by
  apply AlgEquiv.ext
  intro x
  have hx : x ∈ IntermediateField.adjoin B (Set.range tuple) := by
    rw [tuple_generates]
    trivial
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx => obtain ⟨p,rfl⟩ := hx; exact h p
  | algebraMap a => rw [σ.commutes,τ.commutes]
  | add x y _ _ hx hy => rw [map_add,map_add,hx,hy]
  | mul x y _ _ hx hy => rw [map_mul,map_mul,hx,hy]
  | inv x _ hx => rw [map_inv₀,map_inv₀,hx]

/-- The relative differential Galois group has unique coordinates in
two copies of the four-dimensional homogeneous solution space. -/
theorem every_relative_automorphism (σ : S ≃ₐ[B] S)
    (hσ : ∀ x : S, (σ x)′ = σ x′) :
    ∃! d : Fin 2 → Vector, translation d = σ := by
  obtain ⟨d,hd⟩ := companion_translations (σ.restrictScalars K) hσ
  have heq : translation d = σ := by
    apply ext_tuple
    intro p
    rw [translation_tuple]
    exact ((sub_eq_iff_eq_add.mp (hd p.1 (Pi.single p.2 1))).trans (add_comm _ _)).symm
  refine ⟨d,heq,?_⟩
  intro e he
  have hte : translation e = translation d := he.trans heq.symm
  funext j
  apply originSystem_injective
  funext v
  apply (algebraMap B S).injective
  have h := congrArg (fun τ : S ≃ₐ[B] S => τ (companionFunctional j v)) hte
  rw [translation_functional,translation_functional] at h
  exact add_left_cancel h

/-- Any homogeneous differential automorphism and any two companion
translation columns can be prescribed simultaneously. This proves the
full affine image for the actual augmented solution field. -/
theorem prescribed_homogeneous_and_translations
    (σ : FifthSolutionField.Automorphism) (d : Fin 2 → Vector) :
    ∃ τ : S ≃ₐ[K] S, (∀ x : S, (τ x)′ = τ x′) ∧
      (∀ b : B, τ (algebraMap B S b) = algebraMap B S (σ.val b)) ∧
      (∀ j v, τ (companionFunctional j v) = companionFunctional j v+
        algebraMap B S (originSystem (d j) v)) := by
  obtain ⟨τ,hτ,hτB⟩ := extends_homogeneous_automorphism σ.val (fun b => (σ.property b).symm)
  obtain ⟨w,hw⟩ := companion_translations τ (fun x => (hτ x).symm)
  let c : Fin 2 → Vector := fun j => d j-w j
  let ρ := translation c
  refine ⟨τ.trans (ρ.restrictScalars K),?_,?_,?_⟩
  · intro x
    change (translation c (τ x))′ = translation c (τ x′)
    rw [translation_differential,← hτ]
  · intro b
    change translation c (τ (algebraMap B S b)) = _
    rw [hτB,(translation c).commutes]
  · intro j v
    change translation c (τ (companionFunctional j v)) = _
    rw [sub_eq_iff_eq_add.mp (hw j v),map_add,(translation c).commutes,
      translation_functional]
    have he : originSystem (c j) v = originSystem (d j) v-originSystem (w j) v := by
      change originSystem (d j-w j) v = _
      rw [map_sub]
      rfl
    rw [he,map_sub]
    ring

/-- Every element of the full certified symplectic group, together
with every eight-dimensional companion translation, occurs as an
actual differential automorphism of the augmented field. -/
theorem full_affine_symplectic_image
    (g : FifthSolutionField.symplecticGroup) (d : Fin 2 → Vector) :
    ∃ τ : S ≃ₐ[K] S, (∀ x : S, (τ x)′ = τ x′) ∧
      (∀ c v, τ (algebraMap B S (originSystem c v)) =
        algebraMap B S (originSystem (g.val c) v)) ∧
      (∀ j v, τ (companionFunctional j v) = companionFunctional j v+
        algebraMap B S (originSystem (d j) v)) := by
  let σ := FifthSolutionField.differentialGaloisEquiv.symm g
  obtain ⟨τ,hτ,hτB,hτU⟩ := prescribed_homogeneous_and_translations σ d
  refine ⟨τ,hτ,?_,hτU⟩
  intro c v
  rw [hτB,originSystem_action]
  have he : FifthTransvectionOrbit.actionEquiv σ = g.val :=
    congrArg Subtype.val (FifthSolutionField.differentialGaloisEquiv.apply_symm_apply g)
  rw [← FifthTransvectionOrbit.actionEquiv_apply,he]

/-- Conversely, every differential automorphism of the augmented field
restricts to an actual homogeneous automorphism and has constant
translation coordinates on both positive companions. -/
theorem every_differential_automorphism (τ : S ≃ₐ[K] S)
    (hτ : ∀ x : S, (τ x)′ = τ x′) :
    ∃ σ : FifthSolutionField.Automorphism, ∃ d : Fin 2 → Vector,
      (∀ b : B, τ (algebraMap B S b) = algebraMap B S (σ.val b)) ∧
      (∀ j v, τ (companionFunctional j v) = companionFunctional j v+
        algebraMap B S (originSystem (d j) v)) := by
  let φ : B →ₐ[K] E := FifthCompanionField.field.val.comp
    (τ.toAlgHom.comp homogeneousEmbedding)
  have hφ (b : B) : (φ b)′ = φ b′ := by
    have h := hτ (algebraMap B S b)
    rw [deriv_algebraMap] at h
    exact congrArg (fun x : S => (x : E)) h
  obtain ⟨σ,hσ,_⟩ := FifthSolutionField.differential_embedding_eq_automorphism φ hφ
  obtain ⟨d,hd⟩ := companion_translations τ hτ
  refine ⟨σ,d,?_,?_⟩
  · intro b
    apply Subtype.ext
    exact (hσ b).symm
  · intro j v
    exact (sub_eq_iff_eq_add.mp (hd j v)).trans (add_comm _ _)

/-- The homogeneous restriction and eight companion coordinates
determine an automorphism of the entire augmented field. -/
theorem ext_homogeneous_companions {τ υ : S ≃ₐ[K] S}
    (hB : ∀ b : B, τ (algebraMap B S b) = υ (algebraMap B S b))
    (hU : ∀ p, τ (tuple p) = υ (tuple p)) : τ = υ := by
  apply AlgEquiv.ext
  intro x
  have hx : x ∈ IntermediateField.adjoin B (Set.range tuple) := by
    rw [tuple_generates]
    trivial
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx => obtain ⟨p,rfl⟩ := hx; exact hU p
  | algebraMap b => exact hB b
  | add x y _ _ hx hy => rw [map_add,map_add,hx,hy]
  | mul x y _ _ hx hy => rw [map_mul,map_mul,hx,hy]
  | inv x _ hx => rw [map_inv₀,map_inv₀,hx]

end
end BinomialPowerSums.FifthCompanionGalois
