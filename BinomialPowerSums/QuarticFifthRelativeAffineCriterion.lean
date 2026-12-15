import BinomialPowerSums.QuarticFifthRelativeRestriction
import BinomialPowerSums.QuarticFifthRelativeAffineGroup

/-!
# Full relative affine action from full homogeneous action

For the actual augmented fifth-power field, complete additional solution
factors make the supported relative image a normal subgroup. The full
homogeneous image then gives every affine automorphism by the commutator
criterion. No relative translation hypothesis is needed.
-/

namespace BinomialPowerSums.FifthAffineRelativeCriterion

open RelativePeriodAlgebra FifthComplex DifferentialMatrix
open scoped Differential RatFunc
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] rationalParameter rationalAlgebra parameter rationalDifferentialAlgebra
attribute [local instance] FifthSolutionField.baseAlgebra FifthSolutionField.differential
attribute [local instance] FifthSolutionField.differentialAlgebra
attribute [local instance] FifthCompanionField.baseAlgebra FifthCompanionField.differential
attribute [local instance] FifthCompanionField.differentialAlgebra FifthCompanionField.fractionRing
attribute [local instance] FifthCompanionField.homogeneousAlgebra
attribute [local instance] FifthCompanionField.homogeneousTower
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {S n m : Type*} [Field S] [Algebra K S] [Algebra ℂ S]
  [IsScalarTower ℂ K S] [Differential S] [DifferentialAlgebra K S]
  [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- Full relative augmented fifth action follows from full homogeneous
relative action when the fixed factor is a complete fundamental system. -/
theorem full_relative_action
    (hc : ∀ a : S, a′ = 0 → ∃ c : ℂ, a = algebraMap ℂ S c)
    (hc0 : ∀ c : ℂ, (algebraMap ℂ S c)′ = 0)
    (A : Matrix m m K) (Y : (Matrix m m S)ˣ)
    (hY : derivative Y.val = A.map (algebraMap K S)*Y.val)
    [IsFractionRing (solutionRing (K := K) Y) S]
    (B : Matrix n n K) (Q : (Matrix n n S)ˣ)
    (hQ : derivative Q.val = B.map (algebraMap K S)*Q.val)
    (f : FifthCompanionField.Extension →ₐ[K] S) (hf : ∀ x, f x′ = (f x)′)
    (hh : ∀ ρ : FifthSolutionField.Automorphism, ∃ τ : S ≃ₐ[K] S,
      (∀ x, τ x′ = (τ x)′) ∧
      (∀ x ∈ solutionRing (K := K) Q, τ x = x) ∧
      ∀ x, τ (f (FifthCompanionField.homogeneousEmbedding x)) =
        f (FifthCompanionField.homogeneousEmbedding (ρ.val x)))
    (σ : FifthCompanionGalois.Automorphism) :
    ∃ τ : S ≃ₐ[K] S, (∀ x, τ x′ = (τ x)′) ∧
      (∀ x ∈ IntermediateField.adjoin K (Set.range (coordinates Q)), τ x = x) ∧
      ∀ x, τ (f x) = f (σ.val x) := by
  let D (τ : S ≃ₐ[K] S) : Prop := ∀ x, τ x′ = (τ x)′
  let F (τ : S ≃ₐ[K] S) : Prop := ∀ x ∈ solutionRing (K := K) Q, τ x = x
  let I (τ : S ≃ₐ[K] S) (ρ : FifthCompanionGalois.Automorphism) : Prop :=
    ∀ x, τ (f x) = f (ρ.val x)
  have dmul {τ υ : S ≃ₐ[K] S} (hτ : D τ) (hυ : D υ) : D (τ*υ) := by
    intro x
    change τ (υ x′) = (τ (υ x))′
    rw [hυ,hτ]
  have dinv {τ : S ≃ₐ[K] S} (hτ : D τ) : D τ⁻¹ := by
    intro x
    have he := congrArg τ.symm (hτ (τ.symm x))
    simpa only [AlgEquiv.aut_inv,AlgEquiv.apply_symm_apply,AlgEquiv.symm_apply_apply] using he.symm
  have imul {τ υ : S ≃ₐ[K] S} {ρ π : FifthCompanionGalois.Automorphism}
      (hτ : I τ ρ) (hυ : I υ π) : I (τ*υ) (ρ*π) := by
    intro x
    change τ (υ (f x)) = f (ρ.val (π.val x))
    rw [hυ,hτ]
  have iinv {τ : S ≃ₐ[K] S} {ρ : FifthCompanionGalois.Automorphism}
      (hτ : I τ ρ) : I τ⁻¹ ρ⁻¹ := by
    intro x
    apply τ.injective
    change τ (τ.symm (f x)) = τ (f (ρ.val.symm x))
    rw [τ.apply_symm_apply,hτ,ρ.val.apply_symm_apply]
  let H : Subgroup FifthCompanionGalois.Automorphism :=
    { carrier := {ρ | ∃ τ : S ≃ₐ[K] S, D τ ∧ F τ ∧ I τ ρ}
      one_mem' := ⟨1,(fun _ => rfl),(fun _ _ => rfl),(fun _ => rfl)⟩
      mul_mem' := by
        rintro ρ π ⟨τ,hτ,hqτ,heτ⟩ ⟨υ,hυ,hqυ,heυ⟩
        refine ⟨τ*υ,dmul hτ hυ,?_,imul heτ heυ⟩
        intro x hx
        change τ (υ x) = x
        rw [hqυ x hx,hqτ x hx]
      inv_mem' := by
        rintro ρ ⟨τ,hτ,hqτ,heτ⟩
        refine ⟨τ⁻¹,dinv hτ,?_,iinv heτ⟩
        intro x hx
        exact (congrArg τ.symm (hqτ x hx)).symm.trans (τ.symm_apply_apply x) }
  have stable (τ : S ≃ₐ[K] S) (hτ : D τ)
      (x : S) (hx : x ∈ solutionRing (K := K) Q) : τ x ∈ solutionRing (K := K) Q := by
    have he := differential_solutionRing_map_eq hc B Q hQ τ hτ
    have hm : τ x ∈ (solutionRing (K := K) Q).map τ.toAlgHom :=
      Subalgebra.mem_map.mpr ⟨x,hx,rfl⟩
    rwa [he] at hm
  have lift_fifth (ρ : FifthCompanionGalois.Automorphism) :
      ∃ τ : S ≃ₐ[K] S, D τ ∧ I τ ρ := by
    let : Algebra FifthCompanionField.Extension S := f.toRingHom.toAlgebra
    let : IsScalarTower K FifthCompanionField.Extension S :=
      IsScalarTower.of_algebraMap_eq fun a => (f.commutes a).symm
    let : DifferentialAlgebra FifthCompanionField.Extension S := ⟨fun x => (hf x).symm⟩
    exact exists_differential_automorphism_extension hc hc0 A Y hY ρ.val
      (fun x => (ρ.property x).symm)
  have hconj (ρ π : FifthCompanionGalois.Automorphism) (hπ : π ∈ H) : ρ*π*ρ⁻¹ ∈ H := by
    obtain ⟨τ,hτ,hqτ,heτ⟩ := hπ
    obtain ⟨υ,hυ,heυ⟩ := lift_fifth ρ
    refine ⟨υ*τ*υ⁻¹,dmul (dmul hυ hτ) (dinv hυ),?_,
      imul (imul heυ heτ) (iinv heυ)⟩
    intro x hx
    change υ (τ (υ.symm x)) = x
    rw [hqτ (υ.symm x) (stable υ⁻¹ (dinv hυ) x hx),υ.apply_symm_apply]
  have hfull (ρ : FifthSolutionField.Automorphism) :
      ∃ π ∈ H, FifthCompanionGalois.restriction π = ρ := by
    obtain ⟨τ,hτ,hqτ,heτ⟩ := hh ρ
    obtain ⟨π,hπ,heπ⟩ := exists_differential_restriction hc
      FifthCompanionAffine.augmentedSystem FifthCompanionField.fundamentalUnit
      FifthCompanionField.fundamentalUnit_equation f hf τ hτ
    let π' : FifthCompanionGalois.Automorphism := ⟨π,fun x => (hπ x).symm⟩
    refine ⟨π',⟨τ,hτ,hqτ,fun x => (heπ x).symm⟩,?_⟩
    apply Subtype.ext
    apply AlgEquiv.ext
    intro x
    apply FifthCompanionField.homogeneousEmbedding.injective
    apply f.injective
    change f (FifthCompanionField.homogeneousEmbedding
        ((FifthCompanionGalois.restriction π').val x)) =
      f (FifthCompanionField.homogeneousEmbedding (ρ.val x))
    calc
      f (FifthCompanionField.homogeneousEmbedding
          ((FifthCompanionGalois.restriction π').val x)) =
        f (π (FifthCompanionField.homogeneousEmbedding x)) :=
          congrArg f (FifthCompanionGalois.restriction_apply π' x)
      _ = τ (f (FifthCompanionField.homogeneousEmbedding x)) := heπ _
      _ = f (FifthCompanionField.homogeneousEmbedding (ρ.val x)) := heτ x
  have htop : H = ⊤ :=
    FifthCompanionGalois.subgroup_eq_top_of_full_restriction H hconj hfull
  have hσ : σ ∈ H := by rw [htop]; exact Subgroup.mem_top σ
  obtain ⟨τ,hτ,hqτ,heτ⟩ := hσ
  refine ⟨τ,hτ,?_,heτ⟩
  intro x hx
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx => exact hqτ x (Algebra.subset_adjoin hx)
  | algebraMap a => exact τ.commutes a
  | add x y _ _ hx hy => rw [map_add,hx,hy]
  | mul x y _ _ hx hy => rw [map_mul,hx,hy]
  | inv x _ hx => rw [map_inv₀,hx]

end
end BinomialPowerSums.FifthAffineRelativeCriterion
