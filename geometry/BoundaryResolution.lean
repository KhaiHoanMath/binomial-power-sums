import BinomialPowerSums.RelativeFaceProjectiveAmbient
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

/-- The reduced complement of precisely the given affine open. -/
def boundaryIdeal : X.IdealSheafData := vanishingIdeal j.opensRange.compl

theorem support_boundaryIdeal : ((boundaryIdeal j).support : Set X) = (Set.range j)ᶜ := by
  rw [boundaryIdeal, coe_support_vanishingIdeal]
  rfl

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
  have hn : IsNowhereDense ((boundaryIdeal j).support : Set X) := by
    rw [support_boundaryIdeal]
    exact (isClosed_isNowhereDense_iff_compl.mpr (by
      simpa only [compl_compl] using And.intro j.opensRange.isOpen j.denseRange)).2
  obtain ⟨S, _, hreg, hcenters, hinv, hsnc⟩ :=
    exists_blowUpSequence_isInvertible_isSncBoundary_radical_comap Xk (boundaryIdeal j) hn
  have : IsNoetherian X := f.isNoetherian_of_field
  have : IsProjective S.composite := S.isProjective_composite
  have hproper : IsProper S.composite := inferInstance
  refine ⟨S, hproper, (Scheme.smooth_iff_isRegular _).mpr hreg, inferInstance, ?_, hinv, hsnc⟩
  apply Hironaka.Sequence.isIso_composite_restrict_of_centers_disjoint
  intro i
  apply Set.disjoint_left.mpr
  intro x hx hU
  have hx' : S.stageMap i.castSucc x ∈ (boundaryIdeal j).support := hcenters i x hx
  rw [show (boundaryIdeal j).support.carrier = (Set.range j)ᶜ from support_boundaryIdeal j] at hx'
  exact hx' hU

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

end
end BinomialPowerSums.BoundaryResolution
