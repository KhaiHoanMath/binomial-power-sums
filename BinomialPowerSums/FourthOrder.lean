import BinomialPowerSums.UpperBounds
import BinomialPowerSums.EvenOrders

/-! # Exact recurrence order of the fourth ordinary binomial sum -/

namespace BinomialPowerSums

/-- The universal telescoper gives width at most two, and the prime-row
obstruction rules out width one even with complex coefficients. -/
theorem ordinary_four_least_order :
    HasLeastRecurrenceOrder (fun n => (ordinary 4 n : ℂ)) 2 := by
  have hzero := no_order_zero (K := ℂ) (u := fun n => (ordinary 4 n : ℂ))
    (fun n => by exact_mod_cast (ordinary_pos 4 n).ne')
  have hone := ordinary_no_order_one (r := 4) (by decide)
  have hlo (d : ℕ) (h : HasPolynomialRecurrence (fun n => (ordinary 4 n : ℂ)) d) : 2 ≤ d := by
    by_contra! hd
    interval_cases d
    · exact hzero h
    · exact hone h
  obtain ⟨d,hd,hrec⟩ := ordinary_order_upper_bound (r := 4) (by decide)
  have hc : HasPolynomialRecurrence (fun n => (ordinary 4 n : ℂ)) d := by
    simpa only [Rat.cast_natCast] using (hrec.of_rational (K := ℂ))
  have hle : d ≤ 2 := hd
  exact ⟨le_antisymm hle (hlo d hc) ▸ hc, fun d h => hlo d h⟩

end BinomialPowerSums
