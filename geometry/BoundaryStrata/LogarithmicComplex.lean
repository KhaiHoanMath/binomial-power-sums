import BoundaryStrata.PeriodOpen
import BinomialPowerSums.DivisorialLogSheaf

/-! # The logarithmic filtration on the original period compactification -/
namespace BinomialPowerSums.BoundaryResolution.ResolvedOpen
open AlgebraicGeometry CategoryTheory TopologicalSpace DivisorialLog
noncomputable section
variable {k : Type} [Field k] [CharZero k] {V X : Scheme}
variable {j : V ⟶ X} [IsOpenImmersion j] {f : X ⟶ Spec (.of k)} (R : ResolvedOpen j f)

/-- The divisorial logarithmic filtration is constructed on the actual resolved
scheme from its entire original complement, with no global boundary equations. -/
abbrev logWeight (w : ℕ) := DivisorialLog.weightComplex R.toBase R.boundary.support.compl w

/-- Its morphism into the forms on the resolved boundary complement. -/
abbrev logInclusion (w : ℕ) := DivisorialLog.inclusion R.toBase R.boundary.support.compl w

theorem logInclusion_mono (w n : ℕ) : Mono ((logInclusion R w).f n) :=
  GeneratedFormSheaf.inclusion_mono _ _ _ n

/-- The comparison maps at two weights agree on their common subcomplex. -/
theorem logWeight_compare {v w : ℕ} (h : v ≤ w) :
    DivisorialLog.transition R.toBase R.boundary.support.compl h ≫ logInclusion R w = logInclusion R v :=
  DivisorialLog.transition_inclusion _ _ h

end
end BinomialPowerSums.BoundaryResolution.ResolvedOpen
