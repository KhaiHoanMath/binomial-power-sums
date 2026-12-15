import BinomialPowerSums.SeedRamifiedSubquotient
import BinomialPowerSums.SeedRamifiedClassification
import BinomialPowerSums.SeedRamifiedSquare
import BinomialPowerSums.SeedRamifiedProper

/-! # Local obstructions on the ambient differential module

Both the existence of a full solution field and the exact variation
bound pass to horizontal subquotients on the same ramified cover.
In particular each realization of a signed seed at exponent at least
four forces even ramification on the ambient field, regardless of its
rank or variation bound. The lattice and solution criteria for smooth
models agree.
-/

namespace BinomialPowerSums.GeometricObstruction.Ramified

open RelativePeriodAlgebra PeriodSubquotient DifferentialBound SeedSharp
open AlgebraicGeometry CategoryTheory ParameterCotangent
open scoped RatFunc PowerSeries
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] rationalParameter HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
local notation "K" => RatFunc ℚ

variable {V W : Type} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  {D : Connection K V} {G : Connection K W} {r e b n : ℕ} {he : 0 < e}

theorem FullAt.subquotient (h : FullAt he D) (hG : G.IsSubquotientOf D) :
    FullAt he G := by
  let := Standard.algebra he
  let := Standard.differential he
  exact Connection.FullSolutions.subquotient h hG

theorem LocalMonodromyAt.subquotient (h : LocalMonodromyAt he D b)
    (hG : G.IsSubquotientOf D) : LocalMonodromyAt he G b := by
  let := Standard.algebra he
  let := Standard.differential he
  exact ⟨h.1.subquotient hG,h.2.subquotient h.1 hG⟩

theorem HasFrameAt.subquotient (h : HasFrameAt he D b) (hG : G.IsSubquotientOf D) :
    HasFrameAt he G b := by
  obtain ⟨hfin,hm⟩ := hasFrameAt_iff.mp h
  refine hasFrameAt_iff.mpr ⟨?_,hm.subquotient hG⟩
  obtain ⟨S,_,π,_,hs⟩ := hG
  exact Module.Finite.of_surjective π hs

theorem Square.NormalForm.subquotient (h : Square.NormalForm he D b)
    (hG : G.IsSubquotientOf D) : Square.NormalForm he G b :=
  Square.normalForm_iff.mpr (h.hasFrameAt.subquotient hG)

/-- The ordinary module forces the lower bound on the variation index
of every ambient full solution system after any cover. -/
theorem ordinary_ambient_lower (hr : 2 ≤ r)
    (hμ : IsLeast {j | HasRationalOrderAtMost j (primary r)} n)
    {R : Fin (n+1) → K} (hR : RationalOperatorAnnihilates R (primary r))
    (hl : R (Fin.last n) ≠ 0) (h : LocalMonodromyAt he D b)
    (hsub : (scalarOperatorConnection (differentialCoefficients R)).IsSubquotientOf D) :
    r-1 ≤ b :=
  (ordinary_monodromy_iff hr he hμ hR hl).mp (h.subquotient hsub)

/-- For a signed module, the bound and the cover obstruction hold together. -/
theorem alternating_ambient_lower (hr : 2 ≤ r)
    (hμ : IsLeast {j | HasRationalOrderAtMost j (signedPrimary r)} n)
    {R : Fin (n+1) → K} (hR : RationalOperatorAnnihilates R (signedPrimary r))
    (hl : R (Fin.last n) ≠ 0) (h : LocalMonodromyAt he D b)
    (hsub : (scalarOperatorConnection (differentialCoefficients R)).IsSubquotientOf D) :
    (r ≤ 3 ∨ Even e) ∧ r-1 ≤ b :=
  (alternating_monodromy_iff hr he hμ hR hl).mp (h.subquotient hsub)

/-- Even ramification is necessary on every ambient full solution field,
including for modules on which no monodromy bound is assumed. -/
theorem alternating_ambient_even (hr : 4 ≤ r)
    (hμ : IsLeast {j | HasRationalOrderAtMost j (signedPrimary r)} n)
    {R : Fin (n+1) → K} (hR : RationalOperatorAnnihilates R (signedPrimary r))
    (hl : R (Fin.last n) ≠ 0) (h : FullAt he D)
    (hsub : (scalarOperatorConnection (differentialCoefficients R)).IsSubquotientOf D) :
    Even e :=
  ((alternating_full_iff (by omega : 2 ≤ r) he hμ hR hl).mp
    (h.subquotient hsub)).resolve_left (by omega)

theorem frameBoundBelow_iff {q : ℕ} : FrameBoundBelow q ↔ MonodromyBelow q := by
  refine ⟨?_,MonodromyBelow.frame⟩
  intro h j hj hjq X p hs hsep hqc
  exact hasFrame_iff.mp (h j hj hjq X p)

/-- The ordinary square-gauge formulation of the comparison, with no
rectangular embeddings and no specified power of a turn. -/
theorem monodromyBelow_iff_normalForm {q : ℕ} :
    MonodromyBelow q ↔
      ∀ j : ℕ, 0 < j → j < q → ∀ (X : Scheme.{0}) (p : X ⟶ Spec (.of K))
        [Smooth p] [IsSeparated p] [QuasiCompact p],
        ∃ (e : ℕ) (he : 0 < e), Square.NormalForm he (gaussManinConnection p j) (j+1) := by
  rw [← frameBoundBelow_iff]
  constructor
  · intro h j hj hjq X p hs hsep hqc
    obtain ⟨e,he,hh⟩ := h j hj hjq X p
    exact ⟨e,he,Square.normalForm_iff.mpr hh⟩
  · intro h j hj hjq X p hs hsep hqc
    obtain ⟨_,_,hh⟩ := h j hj hjq X p
    exact hh.hasFrameAt.hasFrame

end
end BinomialPowerSums.GeometricObstruction.Ramified
