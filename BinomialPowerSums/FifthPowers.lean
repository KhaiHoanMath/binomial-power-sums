import BinomialPowerSums.QuadraticRows

/-! # Prime-cube expansion and finite sample independence at exponent five -/

namespace BinomialPowerSums

/-- Exact second-order expansion for both surviving fifth-power columns. -/
theorem consecutive_fifths_mod_cube (p a j : ℕ) :
    (((p*a+1).choose (p*j) : ZMod (p^3))^5 + ((p*a+1).choose (p*j+1) : ZMod (p^3))^5) =
    ((p*a).choose (p*j) : ZMod (p^3))^5 *
      (2 + 5*(p : ZMod (p^3))*a + (p : ZMod (p^3))^2 * (10*(a : ZMod (p^3))^2-30*j*(a-j))) := by
  simpa only [show Nat.choose 5 2 = 10 by decide, Nat.cast_ofNat,
    show (2*(10 : ZMod (p^3))+2*5) = 30 by ring] using consecutive_powers_mod_cube 5 p a j

/-- The quadratic moment of the fifth-power binomial distribution. -/
abbrev fifthMoment := quadraticMoment 5

/-- The neighboring fifth-power row through second order in the prime. -/
theorem ordinary_fifth_mod_cube {p : ℕ} (hp : p.Prime) (a : ℕ) :
    (ordinary 5 (p*a+1) : ZMod (p^3)) - (2+5*(p : ZMod (p^3))*a)*(ordinary 5 (p*a) : ZMod (p^3)) =
    (p : ZMod (p^3))^2*(10*(a : ZMod (p^3))^2*(ordinary 5 a : ZMod (p^3))-30*(fifthMoment a : ZMod (p^3))) := by
  simpa only [show Nat.choose 5 2 = 10 by decide, Nat.cast_ofNat,
    show (2*(10 : ZMod (p^3))+2*5) = 30 by ring] using ordinary_power_mod_cube (r := 5) (by decide) hp a

/-- The three finite moment samples needed to distinguish a width-two
relation at exponent five have nonzero determinant. -/
theorem fifth_moment_samples_independent {x y z : ℂ}
    (h1 : x+2*y=0) (h2 : 2*x+34*y+8*z=0) (h3 : 34*x+488*y+108*z=0) :
    x=0 ∧ y=0 ∧ z=0 := by
  constructor
  · linear_combination (29/15:ℂ) * h1 + (9/5:ℂ) * h2 + (-2/15:ℂ) * h3
  constructor
  · linear_combination (-7/15:ℂ) * h1 + (-9/10:ℂ) * h2 + (1/15:ℂ) * h3
  · linear_combination (3/2:ℂ) * h1 + (7/2:ℂ) * h2 + (-1/4:ℂ) * h3

end BinomialPowerSums
