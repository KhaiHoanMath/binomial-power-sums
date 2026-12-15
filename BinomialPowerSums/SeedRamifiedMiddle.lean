import BinomialPowerSums.SeedRamifiedField
import BinomialPowerSums.SeedSharpMiddle

/-! # A formal local monodromy criterion for the sharp middle degree

Each smooth model may use its own cyclic cover. In degree `j` it is
enough that the full local solution space after that pullback have
variation index at most `j+1`. The theorem does not assume an ascent
of a given lattice, or compatibility between fields for distinct models.

The geometric input is stated explicitly. This file does not prove
the geometric monodromy theorem for all smooth models.
-/

namespace BinomialPowerSums.GeometricObstruction.Ramified

open PeriodSubquotient DifferentialBound DifferentialEquation HarmonicPeriods
open AlgebraicGeometry CategoryTheory RelativePeriodAlgebra ParameterCotangent
open scoped RatFunc PowerSeries
noncomputable section
local notation "QK" => RatFunc ℚ
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] rationalParameter HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

/-- The local comparison in the ramified logarithmic lattice formulation. -/
def FrameBoundBelow (q : ℕ) : Prop :=
  ∀ j : ℕ, 0 < j → j < q → ∀ (X : Scheme.{0}) (p : X ⟶ Spec (.of QK)) [Smooth p]
    [IsSeparated p] [QuasiCompact p],
    HasFrame (gaussManinConnection p j) (j+1)

/-- Local monodromy for the actual positive-degree Gauss–Manin connections
in the range of the lower-bound argument. -/
def MonodromyBelow (q : ℕ) : Prop :=
  ∀ j : ℕ, 0 < j → j < q → ∀ (X : Scheme.{0}) (p : X ⟶ Spec (.of QK)) [Smooth p]
    [IsSeparated p] [QuasiCompact p],
    (fun {V : Type} [AddCommGroup V] [Module QK V] (D : Connection QK V) =>
      FiniteDimensional QK V ∧ LocalMonodromy D (j+1)) (gaussManinConnection p j)

theorem MonodromyBelow.frame {q : ℕ} (h : MonodromyBelow q) : FrameBoundBelow q := by
  intro j hj hjq X p hs hs' hqc
  obtain ⟨hfin,hm⟩ := h j hj hjq X p
  exact hm.hasFrame

theorem FrameBoundBelow.residue {q : ℕ} (h : FrameBoundBelow q) :
    PositiveResidueBoundBelow q := by
  intro j hj hjq X p hs hs' hqc
  exact ⟨j+1,le_rfl,(h j hj hjq X p).residueBound⟩

theorem MonodromyBelow.residue {q : ℕ} (h : MonodromyBelow q) :
    PositiveResidueBoundBelow q := h.frame.residue

/-- Both signs, allowing each hypothetical lower-degree realization its own
field, ramification index and power of the logarithmic turn. -/
theorem seed_sharp_of_local_monodromy {r : ℕ} (hr : 2 ≤ r)
    {u : ℕ → ℚ}
    (hu : u ∈ ({fun k => (ordinary r k : ℚ), fun k => (alternating r k : ℚ)} :
      Set (ℕ → ℚ)))
    {μ : ℕ} (hμ : IsLeast {j | HasRationalOrderAtMost j (PowerSeries.mk u)} μ)
    {M : Fin (μ+1) → QK} (hM : RationalOperatorAnnihilates M (PowerSeries.mk u))
    (hl : M (Fin.last μ) ≠ 0)
    (hp : ProjectiveDegreeAtMost (r-2) (scalarOperatorConnection (differentialCoefficients M)))
    (hb : MonodromyBelow (r-2)) :
    ProjectiveDegree (r-2) (scalarOperatorConnection (differentialCoefficients M)) ∧
    IsLeast {j | SmoothDegree j (scalarOperatorConnection (differentialCoefficients M))}
      (r-2) :=
  seed_sharp_of_residue_bound hr hu hμ hM hl hp hb.residue

end
end BinomialPowerSums.GeometricObstruction.Ramified
