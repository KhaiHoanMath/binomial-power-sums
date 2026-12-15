import Mathlib.Algebra.Module.LinearMap.Rat
import BinomialPowerSums.SignedFreedomGap

/-!
# Linear independence at all signed exponents

Clearing the denominators belonging to smaller exponents leaves the
largest odd series and its seed multiplied by functions converging past
their first common endpoint. The square-root moment obstruction excludes
this relation, regardless of the number or spacing of the exponents.
-/

namespace BinomialPowerSums.SignedFreedom

open Finset PowerSeries Spectra Coincident.SignedHarmonicDigits
open scoped PowerSeries
noncomputable section

def ratio (s : ℕ) := PowerSeries.map (Rat.castHom ℝ) (halfReduced s)

private theorem even_mul_ratio (s : ℕ) :
    evenSeries s * ratio s = C (1 / ((s : ℝ)+1)) * oddSeries s := by
  rw [evenSeries,ratio,halfReduced,←map_mul,mul_left_comm,half_seed_normalized,map_mul,
    map_C,oddSeries]
  simp

theorem ratio_independent {ι : Type*} (s : ι → ℕ) (hs : ∀ i, 3 ≤ s i)
    (hinj : Function.Injective s) :
    LinearIndependent ℝ (fun i => ratio (s i)) :=
  independent_of_endpoint ratio oddSeries (fun s => 1 / ((s : ℝ)+1))
    (fun _ => by positivity) even_mul_ratio (fun hs hR => (pair_converges hs hR).2)
    (fun h h₁ h₀ ha hb => ratio_obstruction h h₁ h₀ ha hb) s hs hinj

theorem reduced_independent {ι : Type*} (s : ι → ℕ) (hs : ∀ i, 3 ≤ s i)
    (hinj : Function.Injective s) :
    LinearIndependent ℚ (fun i => halfReduced (s i)) := by
  let φ := (PowerSeries.map (Rat.castHom ℝ)).toAddMonoidHom.toRatLinearMap
  apply LinearIndependent.of_comp φ
  exact (ratio_independent s hs hinj).restrict_scalars' ℚ

end
end BinomialPowerSums.SignedFreedom
