import BinomialPowerSums.DixonCechPeriod
import BinomialPowerSums.ExponentOneGeometry
import BinomialPowerSums.PeriodLinearCombinations

/-! # Finite changes of the alternating cubic period

In a rational representative of a least alternating cubic recurrence the
initial coefficients may be changed arbitrarily. Their polynomial correction
comes from the proper base point in degree zero. Together with the elliptic
invariant class this realizes the whole representative as a horizontal period
of the direct sum with the two-chart elliptic Čech–de Rham module.
-/
namespace BinomialPowerSums.DixonElliptic.ProperCech
open CentralBinomialGeometry ExponentOneGeometry RelativePeriodAlgebra PeriodSubquotient
open scoped KaehlerDifferential Differential
noncomputable section
attribute [local instance] rationalParameter
attribute [local instance 2500] algBaseExpansion

def correctedPeriod : (affineDeRhamH0 K K × ČechH1) →ₗ[K] FormalResidue.L :=
  pointExpansion.coprod period

def correctedConnection := pointConnection.prod connection

theorem correctedPeriod_horizontal : correctedConnection.Horizontal expansionConnection correctedPeriod := by
  rintro ⟨p,w⟩
  change pointExpansion (pointConnection.deriv p) + period (connection.deriv w) =
    expansionConnection.deriv (pointExpansion p + period w)
  rw [map_add,pointExpansion_injective_horizontal.2 p,period_horizontal w]

open FactorCriterion in
/-- Every rational representative is an actual period, with its entire
cyclic differential span given by a horizontal image of the two classes. -/
theorem rationalRepresentative {d : ℕ} (Q : Fin (d+1) → RatFunc ℂ)
    (hl : Q (Fin.last d) ≠ 0)
    (hm : HasLeastRecurrenceOrder (fun n ↦ (alternating 3 n : ℂ)) d)
    (hf : Ann Q (fun n ↦ (alternating 3 n : ℂ))) (u : ℕ → ℚ)
    (hu : Ann Q (fun n ↦ (u n : ℂ))) :
    ∃ (p : Polynomial ℚ) (c : ℚ),
      let a := ((affineDeRhamH0Equiv K K).symm (p : K),(RatFunc.C c) • invariantClass)
      correctedPeriod a = HahnSeries.ofPowerSeries ℤ ℚ (PowerSeries.mk u) ∧
        (correctedConnection.cyclic a).map correctedPeriod =
          expansionConnection.cyclic (HahnSeries.ofPowerSeries ℤ ℚ (PowerSeries.mk u)) := by
  obtain ⟨p,c,h⟩ := FormalResidue.minimal_alternating_three_pairing Q hl hm hf u hu
  refine ⟨p,c,?_⟩
  let a := ((affineDeRhamH0Equiv K K).symm (p : K),(RatFunc.C c) • invariantClass)
  have hp : algebraMap K FormalResidue.L (p : K) = HahnSeries.ofPowerSeries ℤ ℚ (p : Inner) :=
    (RatFunc.coe_coe p).symm
  have hc : algebraMap K FormalResidue.L (RatFunc.C c) = HahnSeries.C c := by
    rw [← RatFunc.algebraMap_C]
    calc
      _ = HahnSeries.ofPowerSeries ℤ ℚ ((Polynomial.C c : Polynomial ℚ) : Inner) := (RatFunc.coe_coe (Polynomial.C c)).symm
      _ = HahnSeries.C c := by rw [Polynomial.coe_C,HahnSeries.ofPowerSeries_C]
  have ha : correctedPeriod a = HahnSeries.ofPowerSeries ℤ ℚ (PowerSeries.mk u) := by
    change algebraMap K FormalResidue.L ((affineDeRhamH0Equiv K K) ((affineDeRhamH0Equiv K K).symm (p : K))) + period ((RatFunc.C c) • invariantClass) = _
    rw [LinearEquiv.apply_symm_apply,map_smul,Algebra.smul_def,hp,hc,period_invariantClass,h,FormalResidue.pairing_invariantClass]
  refine ⟨ha,?_⟩
  rw [← ha]
  exact cyclic_map _ _ _ correctedPeriod_horizontal a

end
end BinomialPowerSums.DixonElliptic.ProperCech
