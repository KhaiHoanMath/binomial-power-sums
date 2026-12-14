import BinomialPowerSums.FifthCompanionRelativeBasis
import BinomialPowerSums.RationalTranslationAutomorphism

/-!
# Actual differential translations of the fifth-power companions

Every pair of complex homogeneous-solution vectors occurs as the translation
of the two actual positive companion columns. The automorphism acts on the
generated augmented Picard--Vessiot field and fixes its entire homogeneous
solution subfield. Arbitrary homogeneous differential automorphisms can
therefore be lifted with independently prescribed companion translations.
-/

namespace BinomialPowerSums.FifthCompanionGalois

open PeriodSubquotient RelativePeriodAlgebra FifthComplex FifthCompanionField
open FifthConifoldCoordinates FifthCompanionTranslations PolynomialTranslation
open scoped Differential RatFunc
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
set_option maxHeartbeats 600000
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
local instance : Algebra B B := Algebra.id B

/-- A pair of complex translation columns. -/
abbrev TranslationVector := Fin 2 → Vector

/-- The homogeneous combination is linear in the differential-module argument. -/
def homogeneousFunctional (c : Vector) : FifthComplex.Module →ₗ[K] B where
  toFun := originSystem c
  map_add' v w := by
    change (∑ i : Fin 4, algebraMap ℂ B (c i)*FifthSolutionField.basisFunctional i (v+w)) =
      (∑ i : Fin 4, algebraMap ℂ B (c i)*FifthSolutionField.basisFunctional i v)+
        ∑ i : Fin 4, algebraMap ℂ B (c i)*FifthSolutionField.basisFunctional i w
    simp only [map_add,mul_add,Finset.sum_add_distrib]
  map_smul' a v := by
    change (∑ i : Fin 4, algebraMap ℂ B (c i)*FifthSolutionField.basisFunctional i (a • v)) =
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
  have hc (a : ℂ) : (algebraMap ℂ B a)′ = 0 :=
    (FifthSolutionField.constants _).mpr ⟨a,rfl⟩
  have hf (i : Fin 4) : (FifthSolutionField.basisFunctional i v)′ =
      FifthSolutionField.basisFunctional i (connection.deriv v) :=
    FifthSolutionField.basisFunctional_solution i v
  change (∑ i : Fin 4, algebraMap ℂ B (c i)*FifthSolutionField.basisFunctional i v)′ = _
  simp only [map_sum,Derivation.leibniz,smul_eq_mul,hc,mul_zero,add_zero,hf]
  rfl

/-- The actual base-field automorphism realizing an arbitrary constant
translation of both positive companion columns. -/
def translation (d : TranslationVector) : S ≃ₐ[B] S :=
  generatedTranslation tuple eight_jets_over_homogeneous tuple_generates (direction d)

@[simp] theorem translation_tuple (d : TranslationVector) (p : Fin 2 × Fin 4) :
    translation d (tuple p) = tuple p+algebraMap B S (direction d p) :=
  generatedTranslation_generator tuple eight_jets_over_homogeneous tuple_generates
    (direction d) p

/-- Translation holds on every vector of the actual differential module,
not only on the four chosen jet-coordinate vectors. -/
theorem translation_functional (d : TranslationVector) (j : Fin 2)
    (v : FifthComplex.Module) :
    translation d (companionFunctional j v) =
      companionFunctional j v+algebraMap B S (originSystem (d j) v) := by
  have he : ((translation d).restrictScalars K).toLinearMap.comp (companionFunctional j) =
      companionFunctional j+
        (IsScalarTower.toAlgHom K B S).toLinearMap.comp (homogeneousFunctional (d j)) := by
    apply (Pi.basisFun K (Fin 4)).ext
    intro i
    simp only [Pi.basisFun_apply]
    change translation d (companionFunctional j (Pi.single i 1)) =
      companionFunctional j (Pi.single i 1)+
        algebraMap B S (homogeneousFunctional (d j) (Pi.single i 1))
    rw [homogeneousFunctional_apply]
    exact translation_tuple d (j,i)
  exact DFunLike.congr_fun he v

/-- The constructed translations commute with the actual derivation. -/
theorem translation_differential (d : TranslationVector) :
    ∀ x : S, (translation d x)′ = translation d x′ := by
  apply differential_of_generated tuple tuple_generates
  intro p
  let v : FifthComplex.Module := Pi.single p.2 1
  obtain ⟨b,hb⟩ := companionFunctional_defect p.1 v
  have hb' : (tuple p)′ = companionFunctional p.1 (connection.deriv v)+algebraMap K S b := by
    exact (sub_eq_iff_eq_add.mp hb).trans (add_comm _ _)
  have hk (q : K) : translation d (algebraMap K S q) = algebraMap K S q :=
    (translation d).commutes (algebraMap K B q)
  rw [translation_tuple,map_add,deriv_algebraMap]
  change (tuple p)′+algebraMap B S ((originSystem (d p.1) v)′) = _
  rw [originSystem_derivative,hb',map_add,translation_functional,hk]
  ring

/-- Every homogeneous differential automorphism lifts with an arbitrary,
independently prescribed pair of constant translation columns. -/
theorem exists_lift_with_translation (σ : FifthSolutionField.Automorphism)
    (d : TranslationVector) :
    ∃ τ : S ≃ₐ[K] S,
      (∀ x : S, (τ x)′ = τ x′) ∧
      (∀ b : B, τ (algebraMap B S b) = algebraMap B S (σ.val b)) ∧
      (∀ j v, τ (companionFunctional j v) =
        companionFunctional j v+algebraMap B S (originSystem (d j) v)) := by
  obtain ⟨τ,hτ,hτB⟩ := extends_homogeneous_automorphism σ.val
    (fun b => (σ.property b).symm)
  obtain ⟨w,hw⟩ := companion_translations τ (fun x => (hτ x).symm)
  let ρ := translation (d-w)
  refine ⟨τ.trans (ρ.restrictScalars K),?_,?_,?_⟩
  · intro x
    change (ρ (τ x))′ = ρ (τ x′)
    rw [translation_differential,hτ]
  · intro b
    change ρ (τ (algebraMap B S b)) = _
    rw [hτB,ρ.commutes]
  · intro j v
    change ρ (τ (companionFunctional j v)) = _
    rw [(sub_eq_iff_eq_add.mp (hw j v)).trans (add_comm _ _),map_add,
      ρ.commutes,translation_functional]
    have he : originSystem ((d-w) j) v = originSystem (d j) v-originSystem (w j) v := by
      exact congrFun (originSystem.map_sub (d j) (w j)) v
    rw [he,map_sub]
    ring

end
end BinomialPowerSums.FifthCompanionGalois
