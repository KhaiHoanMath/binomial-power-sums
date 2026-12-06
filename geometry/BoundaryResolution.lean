import BinomialPowerSums.CompactificationBoundary
import Hironaka.Resolution.Algebraic.Hir64.ComponentwiseCorollaries
import Hironaka.Resolution.Algebraic.Kol07.IsoRestrict
import Hironaka.Scheme.BlowUpSequence.Projective
import Hironaka.Scheme.ProjectiveBundle.Proper
import Hironaka.Algebra.RegularSmooth.RegularSmoothEquiv

/-! # Log resolutions of the open strata of the period blocks

After filtering the relative de Rham complex by the closed faces, each term
comes from a single smooth affine stratum. Its whole complement in projective
space is nowhere dense. Embedded resolution of that complement is therefore
an isomorphism on the entire stratum, even when the polar hypersurface is
singular at infinity. This argument does not require resolutions of different
open strata to be compatible.
-/

namespace BinomialPowerSums.BoundaryResolution
open AlgebraicGeometry CategoryTheory Scheme Scheme.IdealSheafData RelativeTopDeRham
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {k : Type} [Field k] [CharZero k]
variable {U X : Scheme} (j : U ⟶ X) [IsOpenImmersion j]

/-- Resolution of a dense open in a smooth proper ambient over a characteristic-zero field.
The map is an isomorphism above the whole open and the reduced inverse image of its
complement is a simple normal-crossing Cartier divisor. -/
theorem exists_resolution [IsDominant j] (f : X ⟶ Spec (.of k)) [Smooth f] [IsProper f] :
    ∃ S : BlowUpSequence X, IsProper S.composite ∧ Smooth (S.composite ≫ f) ∧
      IsProper (S.composite ≫ f) ∧ IsIso (S.composite ∣_ j.opensRange) ∧
      ((boundaryIdeal j).comap S.composite).radical.IsInvertible ∧
      ((boundaryIdeal j).comap S.composite).radical.IsSncBoundary := by
  let Xk : AlgScheme k := MorphismProperty.Over.mk ⊤ f ⟨inferInstance, inferInstance⟩
  have : Smooth (Xk.left ↘ Spec (.of k)) := ‹Smooth f›
  obtain ⟨S, _, hreg, hcenters, hinv, hsnc⟩ :
      ∃ S : BlowUpSequence X, (∀ i, IsRegular (S.center i).subscheme) ∧
        IsRegular S.last ∧
        (∀ i, ∀ x ∈ (S.center i).support, S.stageMap i.castSucc x ∈ (boundaryIdeal j).support) ∧
        ((boundaryIdeal j).comap S.composite).radical.IsInvertible ∧
        ((boundaryIdeal j).comap S.composite).radical.IsSncBoundary :=
    exists_blowUpSequence_isInvertible_isSncBoundary_radical_comap Xk (boundaryIdeal j) (nowhereDense_boundary j)
  have : IsNoetherian X := f.isNoetherian_of_field
  have : IsProjective S.composite := S.isProjective_composite
  have hproper : IsProper S.composite := inferInstance
  refine ⟨S, hproper, (Scheme.smooth_iff_isRegular _).mpr hreg, inferInstance, ?_, hinv, hsnc⟩
  apply Hironaka.Sequence.isIso_composite_restrict_of_centers_disjoint
  intro i
  apply Set.disjoint_left.mpr
  intro x hx hU
  exact Set.disjoint_left.mp (disjoint_boundary_open j) (hcenters i x hx) hU

/-- Every compatible open face occurring in either family has such a resolution. -/
theorem face_resolution {t c : ℕ} (B : MvPolynomial (Index t c) k) (v : Fin c → Option Bool)
    (hB : restrictPolynomial v B ≠ 0) :
    ∃ S : BlowUpSequence (ambient (FreeIndex t v) k), IsProper S.composite ∧
      Smooth (S.composite ≫ ProjectivePolynomialChart.structureMap (Option (FreeIndex t v)) k) ∧
      IsProper (S.composite ≫ ProjectivePolynomialChart.structureMap (Option (FreeIndex t v)) k) ∧
      IsIso (S.composite ∣_ (faceProjectiveInclusion B v).opensRange) ∧
      ((boundaryIdeal (faceProjectiveInclusion B v)).comap S.composite).radical.IsInvertible ∧
      ((boundaryIdeal (faceProjectiveInclusion B v)).comap S.composite).radical.IsSncBoundary := by
  obtain ⟨_, hdom, _, _, _⟩ := face_smoothProperCompactification B v hB
  exact exists_resolution (faceProjectiveInclusion B v) _


/-- A smooth proper compactification of the given open, with its actual reduced boundary.
Both the identification of the open and the divisor refer to the same modification. -/
structure ResolvedOpen {U X : Scheme} (j : U ⟶ X) [IsOpenImmersion j]
    (f : X ⟶ Spec (.of k)) where
  sequence : BlowUpSequence X
  properModification : IsProper sequence.composite
  smooth : Smooth (sequence.composite ≫ f)
  proper : IsProper (sequence.composite ≫ f)
  unchanged : IsIso (sequence.composite ∣_ j.opensRange)
  cartier : ((boundaryIdeal j).comap sequence.composite).radical.IsInvertible
  snc : ((boundaryIdeal j).comap sequence.composite).radical.IsSncBoundary

/-- The resolution exists for the given immersion, with no boundary data supplied by the caller. -/
def resolvedOpen [IsDominant j] (f : X ⟶ Spec (.of k)) [Smooth f] [IsProper f] : ResolvedOpen j f :=
  Classical.choice <| by
    obtain ⟨S, hπ, hs, hp, hi, hc, he⟩ := exists_resolution j f
    exact ⟨⟨S, hπ, hs, hp, hi, hc, he⟩⟩

namespace ResolvedOpen
variable {j} {f : X ⟶ Spec (.of k)} (R : ResolvedOpen j f)

abbrev boundary := ((boundaryIdeal j).comap R.sequence.composite).radical
abbrev toBase := R.sequence.composite ≫ f

/-- The entire boundary complement on the resolution is the original scheme. -/
def openIso : (R.boundary.support.compl : Scheme) ≅ U := by
  have := R.unchanged
  exact complementIso j R.sequence.composite

end ResolvedOpen

end
end BinomialPowerSums.BoundaryResolution
