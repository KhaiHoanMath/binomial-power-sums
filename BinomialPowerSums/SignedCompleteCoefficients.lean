import BinomialPowerSums.SignedCompletePairs

/-!
# Binomial formulas for the signed Jacobian

The marked amplitude is a difference of two adjacent binomial
coefficients. We use the elementary ratio of consecutive terms to
compare the amplitude with the first seed coefficient.
-/

namespace BinomialPowerSums.SignedComplete

open Companions
noncomputable section

def choose (s k : ℕ) : ℚ := (s+k).choose k

theorem choose_succ (s k : ℕ) :
    choose s (k+1) = ((s:ℚ)+k+1) * choose s k / (k+1:ℚ) := by
  rw [eq_div_iff (by positivity)]
  unfold choose
  rw [← Nat.add_assoc]
  exact_mod_cast (Nat.add_one_mul_choose_eq (s+k) k).symm

theorem marked_coeff (s j : ℕ) (hj : 0 < j) :
    (halfPrimeCoefficient s j:ℚ) = 2 * (choose s (2*j) - 2*choose s (2*j-1)) := by
  rw [halfPrimeCoefficient,if_neg hj.ne',show s+2*j-1 = s+(2*j-1) by omega]
  simp only [choose,Nat.choose_symm_of_eq_add (a:=s) (b:=2*j) rfl,
    Nat.choose_symm_of_eq_add (a:=s) (b:=2*j-1) rfl,Int.cast_mul,Int.cast_ofNat,
    Int.cast_sub,Int.cast_natCast]

end
end BinomialPowerSums.SignedComplete
