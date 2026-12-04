import BinomialPowerSums.OrdinaryCyclotomic
import BinomialPowerSums.TranslatedMoments
import BinomialPowerSums.OrdinaryMinimum
import BinomialPowerSums.MeasureRecurrences

/-! # The negative endpoint is a characteristic root of every ordinary recurrence -/

namespace BinomialPowerSums.Moment

open Filter Topology Polynomial Finset MeasureTheory TorusSymbol Spectra
open scoped BigOperators
noncomputable section

/-- Every top column of a complex polynomial recurrence for the ordinary
binomial sums vanishes at the negative endpoint of the torus symbol. -/
theorem ordinary_minimum_characteristic_root {r : ℕ} (hr : 3 ≤ r)
    {M D : ℕ} (p : Fin (M+1) → ℂ[X]) (hd : ∀ j, (p j).natDegree ≤ D)
    (hu : ∀ᶠ n : ℕ in atTop, ∑ j, (p j).eval (n:ℂ)*(ordinary r (n+j.val):ℂ) = 0) :
    (leadingColumn p D).IsRoot (ordinaryValue r 1 : ℂ) := by
  let ι := Fin (r-1)
  let c : ℝ := 2^r+1
  let v := ordinaryValue r 1
  let L := polynomialIntegral (ordinaryMeasure ι) ordinaryMeasure_compact
  have hcard : Fintype.card ι + 1 = r := by simp [ι]; omega
  have hc : (2:ℝ)^r < c := by simp [c]
  obtain ⟨hn,hratio⟩ := shifted_ordinary_moment_ratio hr hc
  let m := fun n : ℕ ↦ ∫ x : ι → UnitAddCircle, ((2*(torusProduct x).re-c : ℝ):ℂ)^n ∂torusHaar ι
  have hL (n : ℕ) : L ((X-C (c:ℂ))^n) = m n := by
    change (∫ t : ℝ, ((X-C (c:ℂ))^n : ℂ[X]).eval (t:ℂ) ∂(torusHaar ι).map _) = _
    rw [integral_map (by fun_prop) (by fun_prop)]
    simp [m]
  have hv : v ≠ 0 := ordinaryValue_ne_zero r ⟨1,by omega⟩
  have hvlt : v < c := by
    obtain ⟨x,hx⟩ := (ordinary_minimum r hr).2
    have hupper := ordinary_symbol_upper x
    rw [hcard] at hupper
    simpa only [v,← hx] using hupper.trans_lt hc
  obtain ⟨N,hN⟩ := eventually_atTop.mp hu
  have H := (ordinary_recurrence_iff_integral (ι:=ι) (M:=M) (N:=N) p).mp (by simpa [hcard] using hN)
  have hroot := leadingColumn_root_of_translated_moments L (c:ℂ) ((v-c:ℝ):ℂ)
    (Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hvlt.ne))
    (by simpa using hv) (fun n => (hL n) ▸ hn n)
    (by simpa only [hL] using hratio) p hd H
  simpa [v] using hroot

end
end BinomialPowerSums.Moment


namespace BinomialPowerSums

/-- For every prime exponent, the ordinary binomial power sum has the full
predicted least order over complex polynomial coefficients. -/
theorem ordinary_prime_least_order (r : ℕ) (hp : r.Prime) :
    HasLeastRecurrenceOrder (fun n => (ordinary r n : ℂ)) ((r+1)/2) := by
  by_cases h : r=2
  · subst r
    exact ordinary_two_least_order
  have hr : 3 ≤ r := by have := hp.two_le; omega
  exact ordinary_prime_least_of_endpoint r hp (fun p hd hu => Moment.ordinary_minimum_characteristic_root hr p hd hu)

end BinomialPowerSums
