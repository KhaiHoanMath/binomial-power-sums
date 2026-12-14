import BinomialPowerSums.QuarticNormalizedAction
import BinomialPowerSums.QuarticDeterminantCharacter
import BinomialPowerSums.OrthogonalThreeOppositeRoot

/-!
# The full orthogonal differential Galois group of the actual quartic seed

The actual solution-field representation is irreducible, preserves a
nondegenerate symmetric form, and contains all formal origin translations.
In explicit split coordinates, elementary matrix generation supplies the
whole special orthogonal group. The certified determinant character
supplies the other component. Thus the actual differential automorphism
group is isomorphic to the full split orthogonal group in dimension three.
-/

namespace BinomialPowerSums.QuarticSolutionField

open SeedOrthogonalThreeContinuation
noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- The full complex orthogonal group of the explicit split Gram matrix. -/
def orthogonalGroup : Subgroup QuarticMatrixˣ where
  carrier := {A | (A : QuarticMatrix).transpose * splitGram * (A : QuarticMatrix) = splitGram}
  one_mem' := by simp
  mul_mem' := by
    intro A B hA hB
    exact orthogonal_mul hA hB
  inv_mem' := by
    intro A hA
    let B : QuarticMatrix := (A⁻¹ : QuarticMatrixˣ)
    have hi : (A : QuarticMatrix) * B = 1 := A.val_inv
    have ht : B.transpose * (A : QuarticMatrix).transpose = 1 := by
      rw [← Matrix.transpose_mul,hi,Matrix.transpose_one]
    change B.transpose * splitGram * B = splitGram
    calc
      _ = B.transpose * ((A : QuarticMatrix).transpose * splitGram * (A : QuarticMatrix)) * B :=
        by rw [hA]
      _ = (B.transpose * (A : QuarticMatrix).transpose) * splitGram *
          ((A : QuarticMatrix) * B) := by noncomm_ring
      _ = _ := by rw [ht,hi,one_mul,mul_one]

/-- Every isometry of the split Gram form is realized by an actual
differential automorphism of the generated quartic solution field. -/
theorem fullOrthogonalImage (A : QuarticMatrixˣ)
    (hA : (A : QuarticMatrix).transpose * splitGram * (A : QuarticMatrix) = splitGram) :
    ∃ σ : Automorphism, normalizedRepresentation σ = A := by
  let H : Subgroup QuarticMatrixˣ := normalizedRepresentation.range
  have hH : ∀ B : QuarticMatrixˣ, B ∈ H →
      (B : QuarticMatrix).transpose * gram * (B : QuarticMatrix) = gram := by
    rintro B ⟨σ,rfl⟩
    exact normalizedMatrix_orthogonal σ
  have hu : ∀ t : ℂ, upperUnit t ∈ H := by
    intro t
    refine ⟨originTranslation t,?_⟩
    apply Units.ext
    exact normalizedMatrix_originTranslation t
  have hI : OrthogonalThreeOppositeRoot.Irreducible H := by
    intro W hW
    apply normalizedRepresentation_irreducible W
    intro σ c hc
    exact hW (normalizedRepresentation σ) ⟨σ,rfl⟩ c hc
  have hl : ∀ t : ℂ, lowerUnit t ∈ H :=
    OrthogonalThreeOppositeRoot.lower_mem_of_irreducible H hH hu hI
  have hn : ∃ R : QuarticMatrixˣ, R ∈ H ∧ (R : QuarticMatrix).det = -1 := by
    obtain ⟨σ,hσ⟩ := exists_determinant_neg_one
    refine ⟨normalizedRepresentation σ,⟨σ,rfl⟩,?_⟩
    exact (normalizedMatrix_determinant σ).trans hσ
  exact units_mem_of_upper_lower_and_negative H hH hu hl hn A hA

/-- The actual differential Galois representation with its orthogonal codomain. -/
def orthogonalRepresentation : Automorphism →* orthogonalGroup where
  toFun σ := ⟨normalizedRepresentation σ,normalizedMatrix_orthogonal σ⟩
  map_one' := Subtype.ext normalizedRepresentation.map_one
  map_mul' σ τ := Subtype.ext (normalizedRepresentation.map_mul σ τ)

theorem orthogonalRepresentation_bijective : Function.Bijective orthogonalRepresentation := by
  constructor
  · intro σ τ h
    exact normalizedRepresentation_injective (congrArg Subtype.val h)
  · intro A
    obtain ⟨σ,hσ⟩ := fullOrthogonalImage A.val A.property
    exact ⟨σ,Subtype.ext hσ⟩

/-- The actual quartic differential Galois group is the full complex
orthogonal group in dimension three, including both determinant components. -/
def differentialGaloisEquiv : Automorphism ≃* orthogonalGroup :=
  MulEquiv.ofBijective orthogonalRepresentation orthogonalRepresentation_bijective

end
end BinomialPowerSums.QuarticSolutionField
