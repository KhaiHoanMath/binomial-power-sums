import BinomialPowerSums.FifthCompanionFieldActions
import BinomialPowerSums.FifthCompanionNonsplitting
import BinomialPowerSums.FifthTranslationBlock
import BinomialPowerSums.PolynomialTranslationCovariance
import BinomialPowerSums.PolynomialTranslationOrbit

/-!
# The full translation space of the actual fifth-power companions

Relation-preserving translations form a vector space. The actual
homogeneous fifth-power Galois action preserves its constant-coordinate
preimage, because every homogeneous automorphism lifts and every
companion difference is homogeneous. The relative fixed-field theorem
and actual companion nonsplitting separate the two columns. The proved
symplectic representation therefore fills the entire translation block.
-/

namespace BinomialPowerSums.FifthCompanionTranslations

open PeriodSubquotient RelativePeriodAlgebra FifthComplex FifthCompanionField
open FifthConifoldCoordinates FifthTransvectionOrbit
open CompanionJets PrimeJet Companions DifferentialMatrix PolynomialTranslation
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

local instance : Differential L := ⟨laurentD⟩
local instance : Differential E := ⟨QuarticJet.Frobenius.logDerivative⟩
local instance : CharZero B := charZero_of_injective_algebraMap (algebraMap ℂ B).injective
local instance : _root_.Module K B := @Algebra.toModule K B _ _ FifthSolutionField.baseAlgebra
local instance : _root_.Module K S := @Algebra.toModule K S _ _ FifthCompanionField.baseAlgebra
local instance : _root_.Module ℂ B := @Algebra.toModule ℂ B _ _ FifthSolutionField.constantAlgebra
local instance : _root_.Module ℂ S := @Algebra.toModule ℂ S _ _ FifthCompanionField.constantAlgebra
local instance : _root_.Module B S := @Algebra.toModule B S _ _ homogeneousAlgebra
local instance : _root_.Module B B := Semiring.toModule
local instance : _root_.Module S S := Semiring.toModule
local instance : _root_.Module B (Fin 2 × Fin 4 → B) :=
  Pi.Function.module (Fin 2 × Fin 4) B B
local instance : _root_.Module ℂ (Fin 2 × Fin 4 → B) :=
  Pi.Function.module (Fin 2 × Fin 4) ℂ B
local instance : _root_.Module S (Fin 2 × Fin 4 → S) :=
  Pi.Function.module (Fin 2 × Fin 4) S S

/-- The eight initial positive-companion jets in the actual augmented field. -/
def tuple (p : Fin 2 × Fin 4) : S :=
  companionFunctional p.1 (Pi.single p.2 1)

/-- Homogeneous translation columns, expressed in the certified constant
basis and then evaluated on the ordinary jet-coordinate vectors. -/
def direction : (Fin 2 → Vector) →ₗ[ℂ] (Fin 2 × Fin 4 → B) where
  toFun d p := originSystem (d p.1) (Pi.single p.2 1)
  map_add' d e := by
    funext p
    rw [Pi.add_apply,originSystem.map_add]
    rfl
  map_smul' c d := by
    funext p
    rw [Pi.smul_apply,originSystem.map_smul]
    rfl

@[simp] theorem direction_apply (d : Fin 2 → Vector) (p : Fin 2 × Fin 4) :
    direction d p = ∑ i : Fin 4,
      algebraMap ℂ B (d p.1 i)*FifthSolutionField.fundamentalMatrix p.2 i := rfl

/-- Constant-coordinate directions preserving all polynomial relations
of the actual eight companion jets over the homogeneous field. -/
def translationSpace : Submodule ℂ (Fin 2 → Vector) :=
  ((PolynomialTranslation.space (K := B) tuple).restrictScalars ℂ).comap direction

@[simp] theorem mem_translationSpace (d : Fin 2 → Vector) :
    d ∈ translationSpace ↔ Preserves tuple (direction d) := Iff.rfl

/-- Every relative differential automorphism contributes its actual
constant translation vector to the relation-preserving space. -/
theorem relative_translation (σ : S ≃ₐ[B] S)
    (hσ : ∀ x : S, (σ x)′ = σ x′) :
    ∃ d : Fin 2 → Vector, d ∈ translationSpace ∧
      ∀ j v, σ (companionFunctional j v)-companionFunctional j v =
        algebraMap B S (originSystem (d j) v) := by
  obtain ⟨d,hd⟩ := companion_translations (σ.restrictScalars K) hσ
  refine ⟨d,?_,hd⟩
  apply automorphism_preserves tuple (direction d) σ
  intro p
  exact (sub_eq_iff_eq_add.mp (hd p.1 (Pi.single p.2 1))).trans (add_comm _ _)

/-- Lifting the actual homogeneous automorphisms makes the constant
translation space invariant under the full actual symplectic action. -/
theorem translationSpace_invariant (d : Fin 2 → Vector) (hd : d ∈ translationSpace)
    (σ : FifthSolutionField.Automorphism) :
    (fun j => (FifthSolutionField.actionMatrix σ).mulVec (d j)) ∈ translationSpace := by
  obtain ⟨τ,hτ,hτB⟩ := extends_homogeneous_automorphism σ.val (fun x => (σ.property x).symm)
  obtain ⟨w,hw⟩ := companion_translations τ (fun x => (hτ x).symm)
  have ha : ∀ p, τ (tuple p) = tuple p+algebraMap B S (direction w p) := by
    intro p
    exact (sub_eq_iff_eq_add.mp (hw p.1 (Pi.single p.2 1))).trans (add_comm _ _)
  have hpres := (show Preserves tuple (direction d) from hd).affine_semilinear
    σ.val.toRingEquiv τ.toRingEquiv hτB (direction w) ha
  have he : (fun p => σ.val (direction d p)) =
      direction (fun j => (FifthSolutionField.actionMatrix σ).mulVec (d j)) := by
    funext p
    exact originSystem_action σ (d p.1) (Pi.single p.2 1)
  change Preserves tuple (fun p => σ.val (direction d p)) at hpres
  change Preserves tuple (direction (fun j => (FifthSolutionField.actionMatrix σ).mulVec (d j)))
  rwa [he] at hpres

private theorem relative_constant (σ : S ≃ₐ[B] S) (c : ℂ) :
    σ (algebraMap ℂ S c) = algebraMap ℂ S c :=
  σ.commutes (algebraMap ℂ B c)

/-- If a constant linear combination annihilates this translation
space, its companion combination is fixed by all relative automorphisms
and hence belongs to the homogeneous field. Actual nonsplitting makes
the constant combination zero. -/
theorem translationSpace_separates (c : Fin 2 → ℂ)
    (hc : ∀ d ∈ translationSpace, ∑ j, c j • d j = 0) : c = 0 := by
  apply FifthCompanionAffine.constant_block_separation c
  intro v
  let z : S := ∑ j : Fin 2, algebraMap ℂ S (c j)*companionFunctional j v
  have hfixed (σ : S ≃ₐ[B] S) (hσ : ∀ x : S, (σ x)′ = σ x′) : σ z = z := by
    obtain ⟨d,hd,htrans⟩ := relative_translation σ hσ
    have hzero : (∑ j : Fin 2, algebraMap ℂ B (c j)*originSystem (d j) v) = 0 := by
      have he (j : Fin 2) : originSystem (c j • d j) v =
          algebraMap ℂ B (c j)*originSystem (d j) v :=
        congrFun (originSystem.map_smul (c j) (d j)) v
      have h := congrFun (congrArg originSystem (hc d hd)) v
      rw [map_sum,map_zero] at h
      simpa only [Finset.sum_apply,he,Pi.zero_apply] using h
    have hzeroS := congrArg (algebraMap B S) hzero
    simp only [map_sum,map_mul,map_zero,
      ← IsScalarTower.algebraMap_apply ℂ B S] at hzeroS
    dsimp only [z]
    simp only [map_sum,map_mul,relative_constant]
    have hsum := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl
      (fun j _ => congrArg (fun x : S => algebraMap ℂ S (c j)*x) (htrans j v))
    simp only [mul_sub,Finset.sum_sub_distrib] at hsum
    exact sub_eq_zero.mp (hsum.trans hzeroS)
  obtain ⟨a,ha⟩ := fixed_over_homogeneous z hfixed
  have he := congrArg (fun x : S => (x : E)) ha
  have hz : (z : E) = ∑ j : Fin 2, algebraMap ℂ E (c j)*
      FifthCompanionAffine.functional (ordinaryCompanion 5 j.succ.val) v := by
    change FifthCompanionField.field.val z = _
    simp only [z,map_sum,map_mul]
    apply Finset.sum_congr rfl
    intro j _
    change algebraMap K E (algebraMap ℂ K (c j))*
      FifthCompanionAffine.functional (ordinaryCompanion 5 j.succ.val) v = _
    rw [← FifthSolutionField.complex_constant_tower]
  rw [hz] at he
  exact he ▸ a.property

/-- The actual two-column translation block is full. No image,
separation, or nonsplitting assumption remains. -/
theorem translationSpace_eq_top : translationSpace = ⊤ :=
  FifthTranslationBlock.full_of_invariant_separating translationSpace
    translationSpace_invariant translationSpace_separates

/-- The homogeneous Wronskian, transported into the actual augmented field. -/
def homogeneousUnit : (Matrix (Fin 4) (Fin 4) S)ˣ :=
  mapUnit homogeneousEmbedding.toRingHom FifthSolutionRingComparison.originUnit

/-- Apply the homogeneous Wronskian independently to each companion column. -/
def blockMap : (Fin 2 × Fin 4 → S) →ₗ[S] (Fin 2 × Fin 4 → S) where
  toFun x p := (homogeneousUnit : Matrix (Fin 4) (Fin 4) S).mulVec (fun i => x (p.1,i)) p.2
  map_add' x y := by
    funext p
    exact congrFun (Matrix.mulVec_add _ _ _) p.2
  map_smul' c x := by
    funext p
    exact congrFun (Matrix.mulVec_smul _ _ _) p.2

theorem blockMap_surjective : Function.Surjective blockMap := by
  intro x
  refine ⟨fun p => (↑homogeneousUnit⁻¹ : Matrix (Fin 4) (Fin 4) S).mulVec
    (fun i => x (p.1,i)) p.2,?_⟩
  funext p
  change ((homogeneousUnit : Matrix (Fin 4) (Fin 4) S).mulVec
    ((↑homogeneousUnit⁻¹ : Matrix (Fin 4) (Fin 4) S).mulVec (fun i => x (p.1,i)))) p.2 = _
  rw [Matrix.mulVec_mulVec,Units.mul_inv,Matrix.one_mulVec]

/-- The eight actual first jets of the two positive companions are
jointly algebraically independent over the entire homogeneous solution field. -/
theorem eight_jets_over_homogeneous : AlgebraicIndependent B tuple := by
  apply independent_of_constant_directions (C := ℂ) blockMap blockMap_surjective tuple
    (fun c => direction (fun j i => c (j,i)))
  · intro c p
    simp only [direction_apply,map_sum,map_mul,← IsScalarTower.algebraMap_apply ℂ B S]
    change (∑ i, algebraMap ℂ S (c (p.1,i))*
      algebraMap B S (FifthSolutionField.fundamentalMatrix p.2 i)) = _
    change _ = ∑ i, (homogeneousUnit : Matrix (Fin 4) (Fin 4) S) p.2 i*
      algebraMap ℂ S (c (p.1,i))
    apply Finset.sum_congr rfl
    intro i _
    exact mul_comm _ _
  · intro c
    have h : (fun j i => c (j,i)) ∈ translationSpace := by rw [translationSpace_eq_top]; trivial
    exact h

end
end BinomialPowerSums.FifthCompanionTranslations
