import BinomialPowerSums.FifthCompanionTranslationSpace

/-!
# Rational coordinates over the homogeneous fifth-power field

The actual augmented solution field is a rational function field in the
eight initial positive-companion jets over the homogeneous solution
field. This records the precise relative transcendence degree behind
the twelve-coordinate companion-field theorem.
-/

namespace BinomialPowerSums.FifthCompanionTranslations

open FifthComplex FifthCompanionField DifferentialMatrix
open scoped RatFunc
noncomputable section
attribute [local instance] FifthSolutionField.baseAlgebra FifthCompanionField.baseAlgebra
attribute [local instance] homogeneousAlgebra homogeneousTower
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 2000

local notation "B" => FifthSolutionField.Extension
local notation "S" => FifthCompanionField.Extension

local instance : Algebra B B := Algebra.id B
local instance : SMul B S := @Algebra.toSMul B S _ _ homogeneousAlgebra
local instance : _root_.Module B S := @Algebra.toModule B S _ _ homogeneousAlgebra
local instance : FaithfulSMul B S :=
  (faithfulSMul_iff_algebraMap_injective B S).mpr (algebraMap B S).injective

private theorem fundamentalUnit_affine :
    fundamentalUnit = affineUnit homogeneousUnit (fun i j => tuple (j,i)) := by
  apply Units.ext
  funext i j
  apply Subtype.ext
  cases i with
  | inl i => cases j <;> rfl
  | inr i =>
    cases j with
    | inl j => rfl
    | inr j =>
      change (1 : Matrix (Fin 2) (Fin 2) E) i j =
        (((1 : Matrix (Fin 2) (Fin 2) S) i j : S) : E)
      simp only [Matrix.one_apply]
      split_ifs <;> rfl

private theorem homogeneous_coordinates_generate_bot :
    IntermediateField.adjoin B (Set.range (coordinates homogeneousUnit)) = ⊥ := by
  apply bot_unique
  apply IntermediateField.adjoin_le_iff.mpr
  rintro _ ⟨p,rfl⟩
  rw [homogeneousUnit,coordinates_mapUnit]
  exact IntermediateField.algebraMap_mem _
    (coordinates FifthSolutionRingComparison.originUnit p)

/-- The eight positive-companion jets generate the actual augmented
field over the actual homogeneous solution field. -/
theorem tuple_generates : IntermediateField.adjoin B (Set.range tuple) = ⊤ := by
  have h := relative_fundamentalUnit_generates
  rw [fundamentalUnit_affine,affineUnit_generated_field,
    homogeneous_coordinates_generate_bot,bot_sup_eq] at h
  have hr : Set.range (fun p : Fin 4 × Fin 2 => tuple (p.2,p.1)) = Set.range tuple := by
    ext x
    constructor
    · rintro ⟨⟨i,j⟩,rfl⟩
      exact ⟨(j,i),rfl⟩
    · rintro ⟨⟨j,i⟩,rfl⟩
      exact ⟨(i,j),rfl⟩
  simpa only [hr] using h

/-- The eight initial positive-companion jets form a transcendence
basis over the complete homogeneous fifth-power solution field. -/
theorem tuple_transcendenceBasis : IsTranscendenceBasis B tuple := by
  apply eight_jets_over_homogeneous.isTranscendenceBasis_iff_isAlgebraic.mpr
  apply IntermediateField.isAlgebraic_adjoin_iff_top.mp
  constructor
  intro x
  have hx : x ∈ IntermediateField.adjoin B (Set.range tuple) := by
    rw [tuple_generates]
    trivial
  exact isAlgebraic_algebraMap (A := S)
    (⟨x,hx⟩ : IntermediateField.adjoin B (Set.range tuple))

/-- Adjoining the two actual positive companion columns adds exactly
eight transcendence degrees to the homogeneous fifth-power field. -/
theorem relative_trdeg_eight : Algebra.trdeg B S = 8 := by
  simpa using tuple_transcendenceBasis.cardinalMk_eq_trdeg.symm

local instance : Algebra B (MvPolynomial (Fin 2 × Fin 4) B) :=
  AddMonoidAlgebra.algebra
local instance : Algebra B (FractionRing (MvPolynomial (Fin 2 × Fin 4) B)) :=
  OreLocalization.instAlgebra (R₀ := B) (R := MvPolynomial (Fin 2 × Fin 4) B)
local instance : Algebra B (IntermediateField.adjoin B (Set.range tuple)) :=
  (IntermediateField.adjoin B (Set.range tuple)).toSubalgebra.algebra
local instance : Algebra B (⊤ : IntermediateField B S) :=
  (⊤ : IntermediateField B S).toSubalgebra.algebra

/-- The actual augmented field is rational in the eight specified jets
over the actual homogeneous solution field. -/
def relativeRationalEquiv : FractionRing (MvPolynomial (Fin 2 × Fin 4) B) ≃ₐ[B] S :=
  (eight_jets_over_homogeneous.aevalEquivField.trans
    (IntermediateField.equivOfEq tuple_generates)).trans IntermediateField.topEquiv

end
end BinomialPowerSums.FifthCompanionTranslations
