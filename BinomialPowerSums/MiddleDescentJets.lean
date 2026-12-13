import BinomialPowerSums.MiddleDescentPeriod
import BinomialPowerSums.CanonicalLaurentPeriods

/-! # Independent cohomology classes above a period

A lift of the period class has at least as many independent iterated
derivatives as its expansion does. This assertion concerns the lift
itself, before passing to the horizontal quotient.
-/
namespace BinomialPowerSums.MiddleDescent
open PeriodSubquotient RelativePeriodAlgebra CentralBinomialGeometry DifferentialBound
noncomputable section
attribute [local instance] rationalParameter
attribute [local instance 2500] algBaseExpansion
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000
local notation "K" => RatFunc ℚ
variable {U V W : Type} [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
    [Module K U] [Module K V] [Module K W]
    {D : Connection K U} {E : Connection K V} {F : Connection K W}

private theorem commute (r : U →ₗ[K] W) (hr : D.Horizontal F r) (x : U) (n : ℕ) :
    r ((D.deriv^[n]) x) = (F.deriv^[n]) (r x) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply',hr,ih]

theorem independent_jets_of_lift
    (r : U →ₗ[K] W) (hr : D.Horizontal F r)
    (f : V →ₗ[K] W) (hf : E.Horizontal F f)
    (g : V →ₗ[K] Expansion) (hg : E.Horizontal expansionConnection g)
    (hk : LinearMap.ker f ≤ LinearMap.ker g)
    (v : V) (x : U) (hv : r x = f v)
    {s : PowerSeries ℚ} (hs : g v = HahnSeries.ofPowerSeries ℤ ℚ s)
    {μ : ℕ} (hμ : IsLeast {n | HasRationalOrderAtMost n s} μ) :
    LinearIndependent K (fun i : Fin μ => (D.deriv^[i.val]) x) := by
  apply Fintype.linearIndependent_iff.mpr
  intro a ha
  let y := ∑ i : Fin μ, a i • (E.deriv^[i.val]) v
  have hy : f y = 0 := by
    have h := congrArg r ha
    simp only [map_sum,map_smul,commute r hr,hv,map_zero] at h
    simpa only [y,map_sum,map_smul,commute f hf] using h
  have hh : g y = 0 := hk hy
  simp only [y,map_sum,map_smul,commute g hg,hs,expansionConnection_iterate_ofPowerSeries] at hh
  exact Fintype.linearIndependent_iff.mp (independent_jets_of_least hμ) a hh

end
end BinomialPowerSums.MiddleDescent
