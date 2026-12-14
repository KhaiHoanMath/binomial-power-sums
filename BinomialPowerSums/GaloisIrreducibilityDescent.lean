import BinomialPowerSums.ConstantCoordinateAnnihilator
import BinomialPowerSums.PeriodSubquotient
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Ring

/-!
# Irreducibility by fixed-field descent

A full horizontal matrix over a differential extension, an actual
constant action of field automorphisms, and a common fixed-field theorem
turn simplicity of the original connection into irreducibility of its
constant solution representation. The proof descends annihilators;
no classification of groups or differential Galois theorem is assumed.
-/

namespace BinomialPowerSums.GaloisIrreducibilityDescent

open PeriodSubquotient
open scoped Differential
noncomputable section

variable (K C E I Γ : Type*) [Field K] [Field C] [Field E]
  [Differential K] [Differential E] [Algebra K E] [Algebra C E]
  [Fintype I] [DecidableEq I] [Group Γ]

/-- Concrete data for a full horizontal solution representation. -/
structure Data where
  connection : Connection K (I → K)
  u : I → (I → K) →ₗ[K] E
  horizontal : ∀ i v, (u i v)′ = u i (connection.deriv v)
  constants : ∀ c : C, (algebraMap C E c)′ = 0
  det_ne_zero : Matrix.det (fun i j => u j (Pi.single i 1)) ≠ 0
  automorphism : Γ → E ≃ₐ[K] E
  fixes_constants : ∀ σ c, automorphism σ (algebraMap C E c) = algebraMap C E c
  actionMatrix : Γ → Matrix I I C
  action : ∀ σ j v, automorphism σ (u j v) =
    ∑ i, algebraMap C E (actionMatrix σ i j)*u i v
  action_inverse : ∀ σ, actionMatrix σ*actionMatrix σ⁻¹ = 1

variable {K C E I Γ}

namespace Data

variable (B : Data K C E I Γ)

private def fundamentalMatrix : Matrix I I E :=
  fun i j => B.u j (Pi.single i 1)

private def extendedFunctional (i : I) : (I → E) →ₗ[E] E :=
  ∑ j, B.u i (Pi.single j 1) • LinearMap.proj j

private theorem extendedFunctional_apply (i : I) (v : I → E) :
    B.extendedFunctional i v = ∑ j, B.u i (Pi.single j 1)*v j := by
  simp only [extendedFunctional,LinearMap.sum_apply,LinearMap.smul_apply,
    LinearMap.proj_apply,smul_eq_mul]

private def extendedVector : (I → E) →ₗ[E] (I → E) :=
  LinearMap.pi B.extendedFunctional

private theorem extendedVector_apply (v : I → E) (i : I) :
    B.extendedVector v i = B.extendedFunctional i v := rfl

private theorem extendedVector_matrix (v : I → E) :
    B.extendedVector v = B.fundamentalMatrix.transpose.mulVec v := by
  ext i
  exact B.extendedFunctional_apply i v

private theorem extendedVector_bijective : Function.Bijective B.extendedVector := by
  have hd : B.fundamentalMatrix.transpose.det ≠ 0 := by
    rw [Matrix.det_transpose]
    unfold fundamentalMatrix
    exact B.det_ne_zero
  have hu : IsUnit B.fundamentalMatrix.transpose :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hd)
  constructor
  · intro x y h
    apply Matrix.mulVec_injective_iff_isUnit.mpr hu
    simpa only [← B.extendedVector_matrix] using h
  · intro y
    obtain ⟨x,hx⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr hu y
    exact ⟨x,(B.extendedVector_matrix x).trans hx⟩

private theorem extendedFunctional_base (i : I) (v : (I → K)) :
    B.extendedFunctional i (AutomorphismConstants.coordinateInclusion v) =
      B.u i v := by
  rw [B.extendedFunctional_apply]
  conv_rhs => rw [← Finset.univ_sum_single v]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  have he : Pi.single j (v j) = (v j) • Pi.single j (1 : K) := by
    rw [← Pi.single_smul']
    simp only [smul_eq_mul,mul_one]
  rw [he,map_smul,Algebra.smul_def]
  exact mul_comm _ _

private theorem extendedFunctional_action (σ : Γ) (i : I)
    (v : I → E) :
    B.automorphism σ (B.extendedFunctional i v) =
      ∑ k, algebraMap C E (B.actionMatrix σ k i)*
        B.extendedFunctional k (fun j => B.automorphism σ (v j)) := by
  simp only [B.extendedFunctional_apply,map_sum,map_mul,B.action,
    Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem pair_action (σ : Γ) (c : I → C)
    (v : I → E) :
    B.automorphism σ (ConstantCoordinates.pair c (B.extendedVector v)) =
      ConstantCoordinates.pair ((B.actionMatrix σ).mulVec c)
        (B.extendedVector (fun j => B.automorphism σ (v j))) := by
  simp only [ConstantCoordinates.pair_apply,B.extendedVector_apply,map_sum,map_mul,
    B.fixes_constants,B.extendedFunctional_action,Matrix.mulVec,dotProduct,
    Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

private def moduleAnnihilator (S : Submodule C (I → C)) :
    Submodule E (I → E) :=
  (ConstantCoordinates.annihilator S).comap B.extendedVector

private theorem mem_moduleAnnihilator (S : Submodule C (I → C))
    (v : I → E) :
    v ∈ B.moduleAnnihilator S ↔
      ∀ c ∈ S, ConstantCoordinates.pair c (B.extendedVector v) = 0 := by
  exact ConstantCoordinates.mem_annihilator S (B.extendedVector v)

private theorem moduleAnnihilator_invariant (S : Submodule C (I → C))
    (hS : ∀ σ : Γ, ∀ c ∈ S, (B.actionMatrix σ).mulVec c ∈ S)
    (σ : Γ) (v : I → E) (hv : v ∈ B.moduleAnnihilator S) :
    (fun j => B.automorphism σ (v j)) ∈ B.moduleAnnihilator S := by
  rw [B.mem_moduleAnnihilator] at hv ⊢
  intro c hc
  have h := congrArg (B.automorphism σ) (hv ((B.actionMatrix σ⁻¹).mulVec c) (hS σ⁻¹ c hc))
  rw [B.pair_action,Matrix.mulVec_mulVec,B.action_inverse,Matrix.one_mulVec,
    map_zero] at h
  exact h

private theorem moduleAnnihilator_ne_bot (S : Submodule C (I → C))
    (hS : S ≠ ⊤) : B.moduleAnnihilator S ≠ ⊥ := by
  have he : (B.moduleAnnihilator S).map B.extendedVector =
      ConstantCoordinates.annihilator S :=
    Submodule.map_comap_eq_of_surjective B.extendedVector_bijective.2 _
  intro h
  rw [h,Submodule.map_bot] at he
  exact ConstantCoordinates.annihilator_ne_bot S hS he.symm

private theorem moduleAnnihilator_ne_top (S : Submodule C (I → C))
    (hS : S ≠ ⊥) : B.moduleAnnihilator S ≠ ⊤ := by
  intro h
  apply ConstantCoordinates.annihilator_ne_top (E := E) S hS
  apply eq_top_iff.mpr
  intro x _
  obtain ⟨v,rfl⟩ := B.extendedVector_bijective.2 x
  have hv : v ∈ B.moduleAnnihilator S := by rw [h]; exact Submodule.mem_top
  exact hv

private theorem pair_base_derivative (c : I → C) (v : (I → K)) :
    (ConstantCoordinates.pair c
      (B.extendedVector (AutomorphismConstants.coordinateInclusion v)))′ =
    ConstantCoordinates.pair c
      (B.extendedVector (AutomorphismConstants.coordinateInclusion (B.connection.deriv v))) := by
  simp only [ConstantCoordinates.pair_apply,B.extendedVector_apply,B.extendedFunctional_base]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hc : (algebraMap C E (c i))′ = 0 := B.constants (c i)
  rw [Derivation.leibniz,hc,smul_zero,add_zero,B.horizontal,smul_eq_mul]

private theorem descendedAnnihilator_stable (S : Submodule C (I → C))
    (v : (I → K))
    (hv : v ∈ AutomorphismConstants.descendedSpace (K := K) (B.moduleAnnihilator S)) :
    B.connection.deriv v ∈
      AutomorphismConstants.descendedSpace (K := K) (B.moduleAnnihilator S) := by
  change AutomorphismConstants.coordinateInclusion v ∈ B.moduleAnnihilator S at hv
  change AutomorphismConstants.coordinateInclusion (B.connection.deriv v) ∈ B.moduleAnnihilator S
  rw [B.mem_moduleAnnihilator] at hv ⊢
  intro c hc
  rw [← B.pair_base_derivative,hv c hc,map_zero]

/-- Simplicity of the connection, together with the common fixed field,
forces irreducibility of the actual constant solution representation. -/
theorem irreducible_of_fixed_field
    (hsimple : ∀ U : Submodule K (I → K),
      (∀ v ∈ U, B.connection.deriv v ∈ U) → U = ⊥ ∨ U = ⊤)
    (hfixed : ∀ x : E, (∀ σ : Γ, B.automorphism σ x = x) →
      ∃ a : K, algebraMap K E a = x)
    (S : Submodule C (I → C))
    (hS : ∀ σ : Γ, ∀ c ∈ S, (B.actionMatrix σ).mulVec c ∈ S) :
    S = ⊥ ∨ S = ⊤ := by
  by_cases hbot : S = ⊥
  · exact Or.inl hbot
  right
  by_contra htop
  let W := B.moduleAnnihilator S
  have hf : ∀ x : E, (∀ σ : Γ, B.automorphism σ x = x) →
      ∃ a : K, x = algebraMap K E a := by
    intro x hx
    obtain ⟨a,ha⟩ := hfixed x hx
    exact ⟨a,ha.symm⟩
  have hproper := AutomorphismConstants.descendedSpace_nonzero_proper
    B.automorphism hf W
    (B.moduleAnnihilator_invariant S hS)
    (B.moduleAnnihilator_ne_bot S htop) (B.moduleAnnihilator_ne_top S hbot)
  rcases hsimple (AutomorphismConstants.descendedSpace (K := K) W)
      (B.descendedAnnihilator_stable S) with hz | ht
  · exact hproper.1 hz
  · exact hproper.2 ht

end Data
end
end BinomialPowerSums.GaloisIrreducibilityDescent
