import BinomialPowerSums.FifthConifoldTransvection
import BinomialPowerSums.UnipotentCubicAxes
import BinomialPowerSums.FifthOrbitCriterion

/-!
# From irreducibility of the actual fifth-power representation to four jets

The actual conifold transvection subgroup and the regular origin
unipotent supply every nonzero vector orbit as soon as the actual
constant representation is irreducible. The proof chooses a conjugate
conifold axis cyclic for the regular unipotent and uses a spanning cubic
curve of transvection axes. No classification of algebraic subgroups is
assumed. The representation-irreducibility premise remains explicit.
-/

namespace BinomialPowerSums.FifthTransvectionOrbit

open FifthSolutionField FifthConifoldCoordinates SymplecticTransvectionClosure
open scoped RatFunc
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 2000

/-- The actual constant representation as linear equivalences. -/
def actionEquiv (σ : Automorphism) : Vector ≃ₗ[ℂ] Vector :=
  { (actionMatrix σ).mulVecLin with
    invFun := (actionMatrix σ⁻¹).mulVec
    left_inv := fun x => by
      change (actionMatrix σ⁻¹).mulVec ((actionMatrix σ).mulVec x) = x
      rw [Matrix.mulVec_mulVec,actionMatrix_inverse_mul,Matrix.one_mulVec]
    right_inv := fun x => by
      change (actionMatrix σ).mulVec ((actionMatrix σ⁻¹).mulVec x) = x
      rw [Matrix.mulVec_mulVec,actionMatrix_mul_inverse,Matrix.one_mulVec] }

theorem actionEquiv_apply (σ : Automorphism) (x : Vector) :
    actionEquiv σ x = (actionMatrix σ).mulVec x := rfl

def actionHom : Automorphism →* (Vector ≃ₗ[ℂ] Vector) where
  toFun := actionEquiv
  map_one' := by
    apply LinearEquiv.ext
    intro x
    change (actionMatrix 1).mulVec x = x
    rw [actionMatrix_one,Matrix.one_mulVec]
  map_mul' σ τ := by
    apply LinearEquiv.ext
    intro x
    change (actionMatrix (σ*τ)).mulVec x =
      (actionMatrix σ).mulVec ((actionMatrix τ).mulVec x)
    rw [actionMatrix_mul,Matrix.mulVec_mulVec]

theorem actionHom_injective : Function.Injective actionHom := by
  intro σ τ h
  apply actionMatrix_injective
  apply Matrix.ext_of_mulVec_single
  intro j
  exact congrArg (fun e : Vector ≃ₗ[ℂ] Vector => e (Pi.single j 1)) h

/-- The actual differential automorphism image, with no closure enlargement. -/
def image : Subgroup (Vector ≃ₗ[ℂ] Vector) := actionHom.range

theorem actionEquiv_mem_image (σ : Automorphism) : actionEquiv σ ∈ image := ⟨σ,rfl⟩

theorem image_preserves (e : Vector ≃ₗ[ℂ] Vector) (he : e ∈ image) (x y : Vector) :
    symplecticForm (e x) (e y) = symplecticForm x y := by
  obtain ⟨σ,rfl⟩ := he
  exact actionMatrix_preserves σ x y

/-- Irreducibility of the actual constant-matrix representation. -/
def Irreducible : Prop :=
  ∀ S : Submodule ℂ Vector,
    (∀ σ : Automorphism, ∀ x ∈ S, (actionMatrix σ).mulVec x ∈ S) → S = ⊥ ∨ S = ⊤

def originNilpotent : Vector →ₗ[ℂ] Vector := (actionMatrix originTurn).mulVecLin - LinearMap.id

theorem originNilpotent_apply (x : Vector) : originNilpotent x = ![0,x 0,x 1,x 2] := by
  ext i
  fin_cases i <;>
    simp [originNilpotent,actionMatrix_originTurn,originMatrix,dotProduct,
      Fin.sum_univ_succ]

theorem originNilpotent_four (x : Vector) :
    originNilpotent (originNilpotent (originNilpotent (originNilpotent x))) = 0 := by
  ext i
  fin_cases i <;> simp [originNilpotent_apply]

theorem originNilpotent_three_value (x : Vector) :
    originNilpotent (originNilpotent (originNilpotent x)) 3 = x 0 := by
  simp [originNilpotent_apply]

theorem conifold_axis : Axis symplecticForm
    FifthSymplectic.Solutions.complexGram_alternating image vanishingVector := by
  intro t
  obtain ⟨σ,hσ⟩ := full_transvection_subgroup t
  refine ⟨σ,?_⟩
  apply LinearEquiv.ext
  intro x
  exact hσ x

theorem conjugate_conifold_axis (σ : Automorphism) : Axis symplecticForm
    FifthSymplectic.Solutions.complexGram_alternating image
      ((actionMatrix σ).mulVec vanishingVector) :=
  conjugate_axis symplecticForm FifthSymplectic.Solutions.complexGram_alternating image
    (actionEquiv σ) (actionEquiv_mem_image σ) (actionMatrix_preserves σ) conifold_axis

theorem conifold_orbit_span (hi : Irreducible) :
    Submodule.span ℂ (Set.range (fun σ : Automorphism =>
      (actionMatrix σ).mulVec vanishingVector)) = ⊤ := by
  let S := Submodule.span ℂ (Set.range (fun σ : Automorphism =>
    (actionMatrix σ).mulVec vanishingVector))
  have hinv : ∀ σ : Automorphism, ∀ x ∈ S, (actionMatrix σ).mulVec x ∈ S := by
    intro σ x hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨τ,rfl⟩ := hy
      rw [Matrix.mulVec_mulVec,← actionMatrix_mul]
      exact Submodule.subset_span ⟨σ*τ,rfl⟩
    | zero => rw [Matrix.mulVec_zero]; exact S.zero_mem
    | add x y _ _ hx hy => rw [Matrix.mulVec_add]; exact S.add_mem hx hy
    | smul c x _ hx => rw [Matrix.mulVec_smul]; exact S.smul_mem c hx
  rcases hi S hinv with hbot | htop
  · exfalso
    apply vanishingVector_ne_zero
    have hmem : (actionMatrix (1 : Automorphism)).mulVec vanishingVector ∈ S :=
      Submodule.subset_span ⟨1,rfl⟩
    simpa only [actionMatrix_one,Matrix.one_mulVec,hbot,Submodule.mem_bot] using hmem
  · exact htop

/-- Irreducibility supplies a conjugate conifold axis cyclic for the
single origin Jordan block. No numerical connection coefficient is required. -/
theorem exists_cyclic_conifold_axis (hi : Irreducible) :
    ∃ σ : Automorphism,
      originNilpotent (originNilpotent (originNilpotent
        ((actionMatrix σ).mulVec vanishingVector))) ≠ 0 := by
  by_contra! h
  let T := originNilpotent.comp (originNilpotent.comp originNilpotent)
  have hle : Submodule.span ℂ (Set.range (fun σ : Automorphism =>
      (actionMatrix σ).mulVec vanishingVector)) ≤ LinearMap.ker T := by
    apply Submodule.span_le.mpr
    rintro _ ⟨σ,rfl⟩
    exact h σ
  rw [conifold_orbit_span hi] at hle
  have hz := hle (Submodule.mem_top : (Pi.single 0 1 : Vector) ∈ (⊤ : Submodule ℂ Vector))
  have he := congrFun hz 3
  change originNilpotent (originNilpotent (originNilpotent (Pi.single 0 1))) 3 = 0 at he
  rw [originNilpotent_three_value,Pi.single_eq_same] at he
  exact one_ne_zero he

theorem full_nonzero_orbit_of_irreducible (hi : Irreducible)
    (x y : Vector) (hx : x ≠ 0) (hy : y ≠ 0) :
    ∃ σ : Automorphism, (actionMatrix σ).mulVec x = y := by
  obtain ⟨τ,hτ⟩ := exists_cyclic_conifold_axis hi
  obtain ⟨e,he,hey⟩ := UnipotentCubicAxes.transitive_of_cyclic_axis originNilpotent
    ((actionMatrix τ).mulVec vanishingVector) (by simp [FifthConifoldCoordinates.Vector])
    (originNilpotent_four _) hτ symplecticForm
    FifthSymplectic.Solutions.complexGram_alternating
    FifthSymplectic.Solutions.complexGram_nondegenerate image image_preserves
    (actionEquiv originTurn) (actionEquiv_mem_image originTurn)
    (fun v => by change (actionMatrix originTurn).mulVec v =
      v + ((actionMatrix originTurn).mulVec v-v); abel)
    (conjugate_conifold_axis τ) x y hx hy
  obtain ⟨σ,rfl⟩ := he
  exact ⟨σ,hey⟩

theorem fullColumnOrbit_of_irreducible (hi : Irreducible) (j : Fin 4) : FullColumnOrbit j := by
  intro c hc
  have hj : (Pi.single j (1 : ℂ) : Vector) ≠ 0 := by
    intro hz
    have h := congrFun hz j
    simp at h
  obtain ⟨σ,hσ⟩ := full_nonzero_orbit_of_irreducible hi (Pi.single j 1) c hj hc
  refine ⟨σ,fun i => ?_⟩
  simpa only [Matrix.mulVec_single_one,Matrix.col_apply] using congrFun hσ i

/-- Every symplectic isometry occurs in the actual differential
automorphism image once its representation irreducibility is discharged. -/
theorem fullSymplecticImage_of_irreducible (hi : Irreducible) : FullSymplecticImage := by
  intro e he
  obtain ⟨τ,hτ⟩ := exists_cyclic_conifold_axis hi
  have hmem := UnipotentCubicAxes.full_group_of_cyclic_axis originNilpotent
    ((actionMatrix τ).mulVec vanishingVector) (by simp [FifthConifoldCoordinates.Vector])
    (originNilpotent_four _) hτ symplecticForm
    FifthSymplectic.Solutions.complexGram_alternating
    FifthSymplectic.Solutions.complexGram_nondegenerate image image_preserves
    (actionEquiv originTurn) (actionEquiv_mem_image originTurn)
    (fun v => by change (actionMatrix originTurn).mulVec v =
      v + ((actionMatrix originTurn).mulVec v-v); abel)
    (conjugate_conifold_axis τ) e he
  obtain ⟨σ,hσ⟩ := hmem
  refine ⟨σ,fun i j => ?_⟩
  have hv := congrArg (fun f : Vector ≃ₗ[ℂ] Vector => f (Pi.single j 1) i) hσ
  change (actionMatrix σ).mulVec (Pi.single j 1) i = e (Pi.single j 1) i at hv
  simpa only [Matrix.mulVec_single_one,Matrix.col_apply] using hv

/-- The actual four seed jets follow from actual representation
irreducibility; all transvection and orbit steps are discharged. -/
theorem four_seed_jets_of_irreducible (hi : Irreducible) :
    AlgebraicIndependent FifthComplex.K
      (fun i : Fin 4 => FifthComplex.complexJet i.val) :=
  four_seed_jets_of_fullOrbit (fullColumnOrbit_of_irreducible hi 3)

end
end BinomialPowerSums.FifthTransvectionOrbit
