import BinomialPowerSums.AlternatingLattice
import Mathlib.Data.Nat.Choose.Lucas

/-! # Lucas congruences for whole binomial power sums -/

namespace BinomialPowerSums

open Finset

/-- Partition a finite range into consecutive blocks of equal length. -/
theorem sum_blocks {R : Type*} [AddCommMonoid R] (f : ℕ → R) (p a : ℕ) :
    (∑ k ∈ range (p*a), f k) = ∑ i ∈ range a, ∑ j ∈ range p, f (p*i+j) := by
  induction a with
  | zero => simp
  | succ a ih => rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ]

/-- Pad a positive-power row with its zero coefficients past its endpoint. -/
theorem sum_choose_extended (r n t : ℕ) (hr : 0 < r) (ht : n+1 ≤ t)
    (p : ℕ) : (∑ k ∈ range t, (n.choose k : ZMod p)^r) = (ordinary r n : ZMod p) := by
  rw [show ((ordinary r n : ℕ) : ZMod p) = ∑ k ∈ range (n+1), (n.choose k : ZMod p)^r by
    simp [ordinary]]
  symm
  refine sum_subset (Finset.range_mono ht) ?_
  intro k _ h
  have hlt : n < k := by simpa using h
  simp [Nat.choose_eq_zero_of_lt hlt, hr.ne']

/-- The ordinary sum factors digit by digit modulo a prime. -/
theorem ordinary_lucas {p : ℕ} (hp : p.Prime) {r : ℕ} (hr : 0 < r)
    (a b : ℕ) (hb : b < p) :
    (ordinary r (p*a+b) : ZMod p) = (ordinary r a : ZMod p) * (ordinary r b : ZMod p) := by
  let : Fact p.Prime := ⟨hp⟩
  rw [← sum_choose_extended r (p*a+b) (p*(a+1)) hr (by rw [Nat.mul_succ]; omega) p,
      sum_blocks]
  calc
    _ = ∑ i ∈ range (a+1), ∑ j ∈ range p,
        (a.choose i : ZMod p)^r * (b.choose j : ZMod p)^r := by
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j hj
      have hj' := mem_range.mp hj
      have he := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := p*a+b) (k := p*i+j) (p := p)
      rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hj',
        Nat.mul_add_div hp.pos, Nat.mul_add_div hp.pos,
        Nat.div_eq_of_lt hb, Nat.div_eq_of_lt hj', Nat.add_zero, Nat.add_zero] at he
      have hc := (ZMod.natCast_eq_natCast_iff _ _ p).2 he
      rw [hc, Nat.cast_mul, mul_pow, mul_comm]
    _ = _ := by
      simp only [← Finset.mul_sum, ← Finset.sum_mul]
      rw [sum_choose_extended r a _ hr le_rfl, sum_choose_extended r b _ hr (by omega)]

/-- At the final single-digit row, odd powers preserve the alternating signs. -/
theorem ordinary_pred_prime_odd {p r : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hr : Odd r) :
    (ordinary r (p-1) : ZMod p) = 1 := by
  obtain ⟨t, ht⟩ := hp.odd_of_ne_two hp2
  have ha : p-1+1 = p := Nat.sub_add_cancel hp.pos
  rw [← sum_choose_extended r (p-1) p (by obtain ⟨b,hb⟩ := hr; omega) ha.le p]
  calc
    _ = ∑ k ∈ range p, (-1 : ZMod p)^k := by
      apply sum_congr rfl
      intro k hk
      have h := choose_primePower_sub_one hp 1 k (by simpa using mem_range.mp hk)
      rw [pow_one] at h
      rw [h, ← pow_mul, Nat.mul_comm k r, pow_mul, hr.neg_one_pow]
    _ = 1 := by rw [show p = 2*t+1 by omega]; exact sum_sign_even t

end BinomialPowerSums
