import BinomialPowerSums.SeedGaloisAction

/-!
# Fixed fields and irreducibility for horizontal frames

The matrix and its inverse generate a differential ring. Its fraction
field is the field of the horizontal solutions. Fixed-field descent then
applies to the actual group of differential field automorphisms.
-/

namespace BinomialPowerSums.SeedGalois.Frame

open PeriodSubquotient DifferentialMatrix
open scoped Differential RatFunc
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] FifthComplex.parameter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

open FifthComplex (K)

variable {n : ℕ} {E : Type} [Field E] [Algebra K E] [Algebra ℂ E]
  [Differential E] (B : Frame n E)

theorem fraction (hgen : B.field = ⊤) :
    IsFractionRing (solutionRing (K := K) B.unit) E := by
  let S := solutionRing (K := K) B.unit
  let : FaithfulSMul S E :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr Subtype.val_injective
  apply IsFractionRing.of_field
  intro x
  have hx : x ∈ IntermediateField.adjoin K (Set.range (coordinates B.unit)) := by
    have h : x ∈ B.field := by rw [hgen]; trivial
    rw [field,Connection.solutionField_eq_basis (Pi.basisFun K (Fin n))] at h
    refine IntermediateField.adjoin.mono K _ _ ?_ h
    rintro _ ⟨⟨i,j⟩,rfl⟩
    exact ⟨Sum.inl (j,i),by simp only [coordinates,unit_val,matrix,Pi.basisFun_apply]⟩
  obtain ⟨a,ha,b,hb,he⟩ := IntermediateField.mem_adjoin_iff_div.mp hx
  exact ⟨⟨a,ha⟩,⟨b,hb⟩,he⟩

variable [IsScalarTower ℂ K E] [DifferentialAlgebra K E]

theorem fixed (hgen : B.field = ⊤) (x : E) :
    (∀ σ : automorphisms E, σ.val x = x) ↔ ∃ a : K, algebraMap K E a = x := by
  let := B.fraction hgen
  constructor
  · intro hx
    exact fixed_element_mem_base (C := ℂ)
      (fun a ha => (B.constants a).mp ha)
      (fun c => (B.constants _).mpr ⟨c,rfl⟩)
      B.system B.unit B.equation x (fun σ hσ => hx ⟨σ,hσ⟩)
  · rintro ⟨a,rfl⟩ σ
    exact σ.val.commutes a

theorem ring_simple :
    letI := ringDifferential B.system B.unit B.equation
    ∀ I : Ideal (solutionRing (K := K) B.unit), DifferentialIdeal.Stable I →
      I = ⊥ ∨ I = ⊤ :=
  solutionRing_differential_simple (C := ℂ) (fun a ha => (B.constants a).mp ha)
    (fun c => (B.constants _).mpr ⟨c,rfl⟩)
    B.system B.unit B.equation

private def descent : GaloisIrreducibilityDescent.Data K ℂ E (Fin n) (automorphisms E) where
  connection := B.D
  u := B.u
  horizontal := B.horizontal
  constants := fun c => (B.constants _).mpr ⟨c,rfl⟩
  det_ne_zero := isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det B.matrix).mp B.matrix_isUnit)
  automorphism := fun σ => σ.val
  fixes_constants := automorphism_constant
  actionMatrix := B.actionMatrix
  action := B.action_formula
  action_inverse := B.actionMatrix_mul_inverse

/-- No nonzero proper complex subspace is stable under the action. -/
theorem irreducible (hgen : B.field = ⊤) (hs : B.D.Simple)
    (S : Submodule ℂ (Fin n → ℂ))
    (hS : ∀ σ : automorphisms E, ∀ c ∈ S, (B.actionMatrix σ).mulVec c ∈ S) :
    S = ⊥ ∨ S = ⊤ :=
  B.descent.irreducible_of_fixed_field hs.2 (fun x => (B.fixed hgen x).mp) S hS

attribute [local instance] baseAlgebra inclusionAlgebra baseTower differential
  differentialAlgebra constantAlgebra constantTower

/-- The full representation theorem in the generated field. -/
theorem galois (hs : B.D.Simple) :
    Function.Injective B.closed.representation ∧
    (∀ x : B.Extension, (∀ σ : automorphisms B.Extension, σ.val x = x) ↔
      ∃ a : K, algebraMap K B.Extension a = x) ∧
    ∀ S : Submodule ℂ (Fin n → ℂ),
      (∀ σ : automorphisms B.Extension, ∀ c ∈ S, (B.closed.actionMatrix σ).mulVec c ∈ S) →
        S = ⊥ ∨ S = ⊤ :=
  ⟨B.closed.faithful B.closed_generates, B.closed.fixed B.closed_generates,
    B.closed.irreducible B.closed_generates hs⟩

end
end BinomialPowerSums.SeedGalois.Frame
