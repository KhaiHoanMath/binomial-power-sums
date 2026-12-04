import BinomialPowerSums.Basic

/-! # Integral forms of the binomial shift identities -/

namespace BinomialPowerSums

/-- Shift the column by one, retaining integral polynomial factors. -/
theorem choose_shift_column (m k : ℕ) (hk : k ≤ m) :
    (m.choose (k+1) : ℤ) * ((k : ℤ)+1) = (m.choose k : ℤ) * ((m : ℤ)-k) := by
  have he := congrArg (fun t : ℕ => (t : ℤ)) (Nat.choose_succ_right_eq m k)
  push_cast [Nat.cast_sub hk] at he
  exact he

/-- Shift the row by one, also for columns beyond the support. -/
theorem choose_shift_row (m k : ℕ) :
    (m.choose k : ℤ) * ((m : ℤ)+1) = ((m+1).choose k : ℤ) * ((m : ℤ)+1-k) := by
  by_cases hk : k ≤ m+1
  · have he := congrArg (fun t : ℕ => (t : ℤ)) (Nat.choose_mul_succ_eq m k)
    push_cast [Nat.cast_sub hk] at he
    exact he
  · simp [Nat.choose_eq_zero_of_lt (show m < k by omega),
      Nat.choose_eq_zero_of_lt (show m+1 < k by omega)]

/-- Shift the row by two. The identity remains valid at both endpoints. -/
theorem choose_shift_two_rows (m k : ℕ) :
    (((m : ℤ)+2)*((m : ℤ)+1)) * (m.choose k : ℤ) =
    (((m : ℤ)+2-k)*((m : ℤ)+1-k)) * ((m+2).choose k : ℤ) := by
  have ha := choose_shift_row m k
  have hb := choose_shift_row (m+1) k
  push_cast at hb
  linear_combination ((m : ℤ)+2)*ha + ((m : ℤ)+1-k)*hb

end BinomialPowerSums
