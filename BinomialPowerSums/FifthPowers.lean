import BinomialPowerSums.Pascal
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Complex.Basic

/-! # Two neighboring columns in a shifted row of fifth powers

The two columns congruent to zero and one modulo `p` survive modulo `p³`.
Their second-order term records the quadratic weight `j*(a-j)`.
-/

namespace BinomialPowerSums

private theorem neighbor_fifth {R : Type*} [CommRing R] {P : R} (hn : P^3=0) (a i b u : R)
    (h : u*(1+P*i) = b*(1+P*a)) :
    u^5 = b^5 * (1+5*P*(a-i) + P^2*(10*(a-i)^2 - 5*i*(a-i))) := by
  have hinv : (1+P*i)*(1-P*i+(P*i)^2) = 1 := by linear_combination i^3*hn
  have hu : u = b*(1+P*(a-i)-P^2*i*(a-i)) := by
    calc
      _ = u*((1+P*i)*(1-P*i+(P*i)^2)) := by rw [hinv, mul_one]
      _ = b*(1+P*a)*(1-P*i+(P*i)^2) := by rw [← mul_assoc,h]
      _ = _ := by linear_combination b*a*i^2*hn
  rw [hu,mul_pow]
  congr 1
  let z := P*((a-i)-P*i*(a-i))
  have hz : z^3 = 0 := by dsimp [z]; rw [mul_pow,hn,zero_mul]
  have hz2 : z^2 = P^2*(a-i)^2 := by
    dsimp [z]
    linear_combination (P*i^2*(a-i)^2 - 2*i*(a-i)^2) * hn
  have h5 : (1+z)^5 = 1+5*z+10*z^2 := by
    linear_combination (z^2+5*z+10)*hz
  rw [show 1+P*(a-i)-P^2*i*(a-i)=1+z by dsimp [z]; ring, h5, hz2]
  dsimp [z]
  ring

/-- Exact second-order expansion for both surviving columns, over `ℤ/p³ℤ`. -/
theorem consecutive_fifths_mod_cube (p a j : ℕ) :
    (((p*a+1).choose (p*j) : ZMod (p^3))^5 + ((p*a+1).choose (p*j+1) : ZMod (p^3))^5) =
    ((p*a).choose (p*j) : ZMod (p^3))^5 *
      (2 + 5*(p : ZMod (p^3))*a + (p : ZMod (p^3))^2 * (10*(a : ZMod (p^3))^2-30*j*(a-j))) := by
  let B : ZMod (p^3) := (p*a).choose (p*j)
  have hn : (p : ZMod (p^3))^3 = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
  have h1 := congrArg (fun z : ℤ => (z : ZMod (p^3))) (choose_shift_row (p*a) (p*j))
  have h2 := congrArg (fun z : ℕ => (z : ZMod (p^3))) (Nat.add_one_mul_choose_eq (p*a) (p*j))
  push_cast at h1 h2
  have H1 := neighbor_fifth hn (a : ZMod (p^3)) ((a : ZMod (p^3))-j) B
    ((p*a+1).choose (p*j) : ZMod (p^3)) (by dsimp [B]; linear_combination -h1)
  have H2 := neighbor_fifth hn (a : ZMod (p^3)) (j : ZMod (p^3)) B
    ((p*a+1).choose (p*j+1) : ZMod (p^3)) (by dsimp [B]; linear_combination -h2)
  rw [H1,H2]
  dsimp [B]
  ring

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
