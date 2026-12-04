import BinomialPowerSums.OddQuadraticOrders
import BinomialPowerSums.FifthPowers

/-! # Exact complex polynomial recurrence order at exponent five -/

namespace BinomialPowerSums

/-- The quadratic prime-row obstruction specializes to the fifth ordinary power. -/
theorem ordinary_five_no_order_two : ¬ HasPolynomialRecurrence (fun n => (ordinary 5 n : ℂ)) 2 :=
  ordinary_odd_no_order_two (by decide) (by decide)

/-- The least order of a complex polynomial recurrence for the fifth ordinary sum is three. -/
theorem ordinary_five_least_order : HasLeastRecurrenceOrder (fun n => (ordinary 5 n : ℂ)) 3 := by
  have hzero := no_order_zero (K := ℂ) (u := fun n => (ordinary 5 n : ℂ))
    (fun n => by exact_mod_cast (ordinary_pos 5 n).ne')
  have hlo (d : ℕ) (h : HasPolynomialRecurrence (fun n => (ordinary 5 n : ℂ)) d) : 3 ≤ d := by
    by_contra! hd
    interval_cases d
    · exact hzero h
    · exact ordinary_no_order_one (by decide : 3 ≤ 5) h
    · exact ordinary_five_no_order_two h
  obtain ⟨d,hd,hrec⟩ := ordinary_order_upper_bound (r := 5) (by decide)
  have hc : HasPolynomialRecurrence (fun n => (ordinary 5 n : ℂ)) d := by
    simpa only [Rat.cast_natCast] using (hrec.of_rational (K := ℂ))
  have hle : d ≤ 3 := hd
  exact ⟨le_antisymm hle (hlo d hc) ▸ hc, fun d h => hlo d h⟩

end BinomialPowerSums
