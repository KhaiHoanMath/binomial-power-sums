import BinomialPowerSums.Babbage
import BinomialPowerSums.CoincidentOrdinarySquare

/-!
# Two-digit binomial coefficients modulo a prime square

Start with Babbage's congruence at the lower-left corner of the
block. Each of the three rising factorials needed to move to an
arbitrary carry-free entry has a first-order harmonic correction.
The combined correction is affine in the two high digits.
-/

namespace BinomialPowerSums.Coincident.OrdinarySquare

open Finset Companions Companions.OddBlocks

noncomputable section
variable {p a b c k : ℕ}

private theorem factorial_unit (hp : p.Prime) (hb : b < p) : IsUnit (b.factorial : R p) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.factorial_succ, Nat.cast_mul]
    exact (unit hp (Nat.succ_pos b) hb).mul (ih (by omega))

private theorem asc (hp : p.Prime) (hb : b < p) (a : ℕ) :
    ((p*a+1).ascFactorial b : R p) =
      (b.factorial : R p) * (1 + (p : R p) * a * H p b) := by
  induction b with
  | zero => simp [H]
  | succ b ih =>
    have hu : ((b+1:ℕ):R p) * inv p b = 1 :=
      ZMod.mul_inv_of_unit _ (unit hp (Nat.succ_pos b) hb)
    have hs : H p (b+1) = H p b + inv p b := Finset.sum_range_succ _ _
    rw [Nat.ascFactorial_succ, show p*a+1+b = p*a+(b+1) by omega, Nat.cast_mul,
      Nat.cast_add, Nat.cast_mul, ih (by omega), Nat.factorial_succ, Nat.cast_mul, hs]
    linear_combination
      (b.factorial:R p) * (a:R p)^2 * H p b * nil p -
      (p:R p) * a * b.factorial * hu

private theorem choose_asc (hc : c ≤ a) (hk : k ≤ b) :
    (a+b).choose (c+k) * (c+1).ascFactorial k * (a-c+1).ascFactorial (b-k) =
      a.choose c * (a+1).ascFactorial b := by
  apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (Nat.factorial_pos c) (Nat.factorial_pos (a-c)))
  calc
    _ = (a+b).choose (c+k) * (c.factorial * (c+1).ascFactorial k) *
        ((a-c).factorial * (a-c+1).ascFactorial (b-k)) := by ring
    _ = (a+b).factorial := by
      rw [Nat.factorial_mul_ascFactorial, Nat.factorial_mul_ascFactorial,
        show a-c+(b-k)=a+b-(c+k) by omega, Nat.choose_mul_factorial_mul_factorial (by omega)]
    _ = (a.choose c * c.factorial * (a-c).factorial) * (a+1).ascFactorial b := by
      rw [Nat.choose_mul_factorial_mul_factorial hc, Nat.factorial_mul_ascFactorial]
    _ = _ := by ring

private theorem infinitesimal_mul (p : ℕ) (u v : R p) :
    (1 + (p:R p)*u) * (1 + (p:R p)*v) = 1 + (p:R p)*(u+v) := by
  linear_combination (u*v) * nil p

/-- Binomial lift before taking the power. Both high digits are arbitrary. -/
theorem choose_digits (hp : p.Prime) (hb : b < p) (hc : c ≤ a) (hk : k ≤ b) :
    ((p*a+b).choose (p*c+k) : R p) =
      (a.choose c:R p) * (b.choose k:R p) *
        (1 + (p:R p) * (a * (H p b - H p (b-k)) - c * (H p k - H p (b-k)))) := by
  have hc' := Nat.mul_le_mul_left p hc
  have hd := congrArg (Nat.cast : ℕ → R p) (choose_asc hc' hk)
  rw [← Nat.mul_sub_left_distrib] at hd
  simp only [Nat.cast_mul, asc hp (hk.trans_lt hb), asc hp ((Nat.sub_le b k).trans_lt hb),
    asc hp hb, (ZMod.natCast_eq_natCast_iff _ _ _).mpr (choose_prime_mul_mod_sq hp a c)] at hd
  have hf : (b.factorial : R p) = (b.choose k:R p) * k.factorial * (b-k).factorial := by
    rw [← Nat.cast_mul, ← Nat.cast_mul, Nat.choose_mul_factorial_mul_factorial hk]
  let x := (c:R p)*H p k
  let y := ((a-c:ℕ):R p)*H p (b-k)
  let z := (a:R p)*H p b
  have h :
      ((p*a+b).choose (p*c+k):R p) * (1+p*(x+y)) =
        (a.choose c:R p) * (b.choose k:R p) * (1+p*z) := by
    apply (factorial_unit hp (hk.trans_lt hb)).mul_left_cancel
    apply (factorial_unit hp ((Nat.sub_le b k).trans_lt hb)).mul_left_cancel
    rw [← infinitesimal_mul]
    dsimp only [x,y,z]
    rw [hf] at hd
    linear_combination hd
  have he : (a:R p) * (H p b - H p (b-k)) - c * (H p k - H p (b-k)) =
      z + -(x+y) := by
    dsimp only [x,y,z]
    rw [Nat.cast_sub hc]
    ring
  have hi := congrArg (fun q ↦ q*(1+(p:R p)*(-(x+y)))) h
  rw [mul_assoc, infinitesimal_mul, add_neg_cancel, mul_zero, add_zero, mul_one, mul_assoc, infinitesimal_mul] at hi
  rwa [he]

/-- The correction splits into the ordinary harmonic weight `B` and
the antisymmetric weight `T`. -/
theorem A_digits (hp : p.Prime) (hb : b < p) (hc : c ≤ a) (hk : k ≤ b) (r : ℕ) :
    A p r (p*a+b) (p*c+k) = A p r a c * A p r b k *
      (1 + (p:R p)*(a * B p r b k - c * T p r b k)) := by
  unfold A
  rw [choose_digits hp hb hc hk,mul_pow,mul_pow,nil_add_pow (by rw [mul_pow,nil,zero_mul])]
  unfold B T
  ring

end
end BinomialPowerSums.Coincident.OrdinarySquare
