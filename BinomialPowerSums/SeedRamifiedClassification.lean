import BinomialPowerSums.SeedRamifiedOddBranch
import BinomialPowerSums.SeedRamifiedUnramified
import BinomialPowerSums.SeedRamifiedRank
import BinomialPowerSums.SeedRamifiedAscent

/-! # Ramification and local variation of every minimal binomial seed

For an ordinary seed every positive ramification index works.
For the signed seed at exponents at least four the index must be even,
and every even index works. The smaller signed exponents are unramified.
In each allowed cover the sharp bound on variation is `r−1`, even
if passing to a further power of the normalized logarithmic turn is
permitted in the bound.
-/

namespace BinomialPowerSums.GeometricObstruction.Ramified

open DifferentialBound RelativePeriodAlgebra SeedSharp PeriodSubquotient
open scoped RatFunc PowerSeries
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] rationalParameter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
local notation "QK" => RatFunc ℚ

variable {e b n r : ℕ} {V : Type} [AddCommGroup V] [Module QK V] {D : Connection QK V}

theorem HasFrameAt.mono {he : 0 < e} {k : ℕ} (h : HasFrameAt he D b) (hk : b ≤ k) :
    HasFrameAt he D k := by
  obtain ⟨n,d,F,A,h,hn⟩ := h
  exact ⟨n,d,F,A,h,pow_eq_zero_of_le hk hn⟩

theorem HasFrameAt.of_one (he : 0 < e) (h : HasFrameAt (by decide : 0 < 1) D b) :
    HasFrameAt he D b := by
  simpa only [mul_one] using Ascent.multiply he h

theorem HasFrameAt.of_two (he : 0 < e) (heven : Even e)
    (h : HasFrameAt (by decide : 0 < 2) D b) : HasFrameAt he D b := by
  obtain ⟨m,hm⟩ := heven
  rw [← mul_two] at hm
  subst e
  exact Ascent.multiply (by omega) h

/-- All ramification indices and all nilpotence bounds, ordinary sign. -/
theorem ordinary_frame_iff (hr : 2 ≤ r) (he : 0 < e)
    (hμ : IsLeast {j | HasRationalOrderAtMost j (primary r)} n)
    {R : Fin (n+1) → QK} (hR : RationalOperatorAnnihilates R (primary r))
    (hl : R (Fin.last n) ≠ 0) :
    HasFrameAt he (scalarOperatorConnection (differentialCoefficients R)) b ↔ r-1 ≤ b :=
  ⟨fun h => (ordinary_least_index hr hμ hR hl).1.2 h.hasFrame,
    fun h => (HasFrameAt.of_one he (ordinary_fixed_frame hr hμ hR hl)).mono h⟩

/-- All ramification indices and all nilpotence bounds, alternating sign. -/
theorem alternating_frame_iff (hr : 2 ≤ r) (he : 0 < e)
    (hμ : IsLeast {j | HasRationalOrderAtMost j (signedPrimary r)} n)
    {R : Fin (n+1) → QK} (hR : RationalOperatorAnnihilates R (signedPrimary r))
    (hl : R (Fin.last n) ≠ 0) :
    HasFrameAt he (scalarOperatorConnection (differentialCoefficients R)) b ↔
      (r ≤ 3 ∨ Even e) ∧ r-1 ≤ b := by
  constructor
  · intro h
    refine ⟨?_,(alternating_least_index hr hμ hR hl).1.2 h.hasFrame⟩
    by_cases hs : r ≤ 3
    · exact Or.inl hs
    · exact Or.inr (OddBranch.even_required (by omega) hR h)
  · rintro ⟨hs|hs,hb⟩
    · exact (HasFrameAt.of_one he (Unramified.small_alternating hr hs hμ hR hl)).mono hb
    · exact (HasFrameAt.of_two he hs (alternating_fixed_frame hr hμ hR hl)).mono hb

/-- Sharp local variation bound on the full solution field of the ordinary seed. -/
theorem ordinary_monodromy_iff (hr : 2 ≤ r) (he : 0 < e)
    (hμ : IsLeast {j | HasRationalOrderAtMost j (primary r)} n)
    {R : Fin (n+1) → QK} (hR : RationalOperatorAnnihilates R (primary r))
    (hl : R (Fin.last n) ≠ 0) :
    LocalMonodromyAt he (scalarOperatorConnection (differentialCoefficients R)) b ↔ r-1 ≤ b := by
  have := ((minimalDerivativeBasis hμ).map
    (minimalOperatorEquiv hμ hR hl).symm).finiteDimensional_of_finite
  exact ⟨fun h => (ordinary_frame_iff hr he hμ hR hl).mp h.hasFrameAt,
    fun h => ((ordinary_frame_iff hr he hμ hR hl).mpr h).localMonodromyAt⟩

/-- Sharp local variation bound on the full solution field of the alternating seed. -/
theorem alternating_monodromy_iff (hr : 2 ≤ r) (he : 0 < e)
    (hμ : IsLeast {j | HasRationalOrderAtMost j (signedPrimary r)} n)
    {R : Fin (n+1) → QK} (hR : RationalOperatorAnnihilates R (signedPrimary r))
    (hl : R (Fin.last n) ≠ 0) :
    LocalMonodromyAt he (scalarOperatorConnection (differentialCoefficients R)) b ↔
      (r ≤ 3 ∨ Even e) ∧ r-1 ≤ b := by
  have := ((minimalDerivativeBasis hμ).map
    (minimalOperatorEquiv hμ hR hl).symm).finiteDimensional_of_finite
  exact ⟨fun h => (alternating_frame_iff hr he hμ hR hl).mp h.hasFrameAt,
    fun h => ((alternating_frame_iff hr he hμ hR hl).mpr h).localMonodromyAt⟩

/-- For ordinary seeds every positive cover contains a full system,
regardless of whether any variation bound is specified. -/
theorem ordinary_full (hr : 2 ≤ r) (he : 0 < e)
    (hμ : IsLeast {j | HasRationalOrderAtMost j (primary r)} n)
    {R : Fin (n+1) → QK} (hR : RationalOperatorAnnihilates R (primary r))
    (hl : R (Fin.last n) ≠ 0) :
    FullAt he (scalarOperatorConnection (differentialCoefficients R)) :=
  ((ordinary_monodromy_iff hr he hμ hR hl).mpr (le_refl (r-1))).1

/-- For signed seeds the parity obstruction is necessary even if no bound
on logarithmic variation is assumed in the definition of a full system. -/
theorem alternating_full_iff (hr : 2 ≤ r) (he : 0 < e)
    (hμ : IsLeast {j | HasRationalOrderAtMost j (signedPrimary r)} n)
    {R : Fin (n+1) → QK} (hR : RationalOperatorAnnihilates R (signedPrimary r))
    (hl : R (Fin.last n) ≠ 0) :
    FullAt he (scalarOperatorConnection (differentialCoefficients R)) ↔ r ≤ 3 ∨ Even e := by
  have := ((minimalDerivativeBasis hμ).map
    (minimalOperatorEquiv hμ hR hl).symm).finiteDimensional_of_finite
  exact ⟨fun h => ((alternating_monodromy_iff hr he hμ hR hl).mp (fullAt_iff.mp h)).1,
    fun h => ((alternating_monodromy_iff hr he hμ hR hl).mpr ⟨h,le_refl (r-1)⟩).1⟩

end
end BinomialPowerSums.GeometricObstruction.Ramified
