import BinomialPowerSums.Lucas
import BinomialPowerSums.Pascal

/-! # The first residue beyond Lucas for even ordinary powers -/

namespace BinomialPowerSums

open Finset

private theorem digit_sign {p : ℕ} (hp : p.Prime) (a k : ℕ) (hk : k < p) :
    ((p*a+(p-1)).choose k : ZMod p) = (-1)^k := by
  let : Fact p.Prime := ⟨hp⟩
  have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := p) (n := p*a+(p-1)) (k := k)
  have hpred : p-1 < p := by have := hp.pos; omega
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hpred, Nat.mod_eq_of_lt hk, Nat.mul_add_div hp.pos,
    Nat.div_eq_of_lt hpred, Nat.div_eq_of_lt hk, Nat.add_zero, Nat.choose_zero_right, Nat.mul_one] at h
  rw [(ZMod.natCast_eq_natCast_iff _ _ p).2 h]
  simpa using choose_primePower_sub_one hp 1 k (by simpa using hk)

private theorem square_linearize {p : ℕ} (r : ℕ) (x : ℤ) (hx : (x : ZMod p) = 1) :
    (x : ZMod (p^2))^r = 1 + (r : ZMod (p^2))*((x : ZMod (p^2))-1) := by
  have hdiv : (p : ℤ) ∣ x-1 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by simp [hx])
  obtain ⟨z,hz⟩ := hdiv
  have hxz : x = 1 + (p : ℤ)*z := by linarith
  let t : ZMod (p^2) := (p : ZMod (p^2)) * (z : ZMod (p^2))
  have ht : t^2 = 0 := by
    dsimp [t]
    rw [mul_pow, ← Nat.cast_pow, ZMod.natCast_self, zero_mul]
  have h : ∀ s : ℕ, (1+t)^s = 1+(s : ZMod (p^2))*t := by
    intro s
    induction s with
    | zero => simp
    | succ s ih =>
      rw [pow_succ (1+t) s, ih, Nat.cast_succ]
      linear_combination (s : ZMod (p^2)) * ht
  simpa [hxz, t] using h r

private theorem linearize_row {p r : ℕ} (hp : p.Prime) (hr : Even r) (a : ℕ) :
    ((∑ k ∈ range p, ((p*a+(p-1)).choose k)^r : ℕ) : ZMod (p^2)) =
    (p : ZMod (p^2))*(1-r) + (r : ZMod (p^2))*
      ((∑ k ∈ range p, (-1 : ℤ)^k * ((p*a+(p-1)).choose k : ℤ) : ℤ) : ZMod (p^2)) := by
  let d (k : ℕ) : ℤ := (-1 : ℤ)^k * ((p*a+(p-1)).choose k : ℤ)
  have hd (k : ℕ) (hk : k < p) : (d k : ZMod p) = 1 := by
    simp only [d, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast,
      digit_sign hp a k hk, ← mul_pow]
    norm_num
  have he (k : ℕ) : (d k)^r = ((p*a+(p-1)).choose k : ℤ)^r := by
    dsimp [d]
    rw [mul_pow, ← pow_mul, Nat.mul_comm k r, pow_mul, hr.neg_one_pow, one_pow, one_mul]
  push_cast
  calc
    _ = ∑ k ∈ range p, ((1-(r : ZMod (p^2))) + (r : ZMod (p^2))*(d k : ZMod (p^2))) := by
      apply sum_congr rfl
      intro k hk
      have hc := congrArg (fun x : ℤ => (x : ZMod (p^2))) (he k)
      push_cast at hc
      rw [← hc, square_linearize r (d k) (hd k (mem_range.mp hk))]
      ring
    _ = _ := by rw [sum_add_distrib, ← mul_sum]; simp [d]; ring

/-- An even power sum in row `p-1` is congruent to `p*(1-r)` modulo `p²`. -/
theorem ordinary_even_pred_prime {p r : ℕ} (hp : p.Prime) (hr : Even r) :
    (ordinary r (p-1) : ZMod (p^2)) = (p : ZMod (p^2))*(1-r) := by
  have hp1 : p-1+1 = p := Nat.sub_add_cancel hp.pos
  have hs := Int.alternating_sum_range_choose_of_ne (n := p-1) (by have := hp.two_le; omega)
  rw [hp1] at hs
  have h := linearize_row hp hr 0
  simpa only [Nat.mul_zero, Nat.zero_add, hs, Int.cast_zero, mul_zero, add_zero, ordinary, hp1] using h

private theorem middle_residue {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    ((2*p-2).choose (p-1) : ZMod (p^2)) = -(p : ZMod (p^2)) := by
  let c : ℤ := (2*p-2).choose (p-1)
  let b : ℤ := (2*p-1).choose (p-1)
  have hn : 2*p-2+1 = 2*p-1 := by have := hp.pos; omega
  have hcz (m : ℕ) (hm : m ≤ 2*p) : ((2*p-m : ℕ) : ℤ) = 2*(p : ℤ)-m := by
    rw [Nat.cast_sub hm]; push_cast; rfl
  have hrel : c * (2*(p : ℤ)-1) = b*p := by
    have h := choose_shift_row (2*p-2) (p-1)
    rw [hn, hcz 2 (by have := hp.pos; omega), Nat.cast_sub hp.pos, Nat.cast_one] at h
    dsimp [c,b]
    linear_combination h
  have hb : (b : ZMod p) = 1 := by
    have hd := digit_sign hp 1 (p-1) (by have := hp.pos; omega)
    have hrow : p*1+(p-1) = 2*p-1 := by have := hp.pos; omega
    have he : Even (p-1) := by obtain ⟨t,ht⟩ := hp.odd_of_ne_two hp2; exact ⟨t, by omega⟩
    rw [hrow, he.neg_one_pow] at hd
    simpa only [b, Int.cast_natCast] using hd
  have hc : (c : ZMod p) = 0 := by
    have h := congrArg (fun z : ℤ => (z : ZMod p)) hrel
    simpa using h
  have hd : (p : ℤ) ∣ 2*c-b+1 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by simp [hb,hc])
  obtain ⟨z,hz⟩ := hd
  have hdiv : ((p^2 : ℕ) : ℤ) ∣ c + p := by
    refine ⟨z, ?_⟩
    push_cast
    linear_combination -hrel + (p : ℤ)*hz
  have hzero := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hdiv
  apply eq_neg_of_add_eq_zero_left
  simpa [c] using hzero

private theorem ordinary_half_row (p r : ℕ) (hp : 0 < p) :
    ordinary r (2*p-1) = 2 * ∑ k ∈ range p, ((2*p-1).choose k)^r := by
  unfold ordinary
  rw [show 2*p-1+1 = p+p by omega, sum_range_add, two_mul (∑ k ∈ range p, ((2*p-1).choose k)^r)]
  congr 1
  rw [← sum_range_reflect (fun j : ℕ => ((2*p-1).choose (p+j))^r) p]
  apply sum_congr rfl
  intro k hk
  have hk' := mem_range.mp hk
  rw [show p+(p-1-k) = (2*p-1)-k by omega, Nat.choose_symm (by omega)]

/-- An even power sum in row `2p-1` is congruent to `2p*(1-2r)` modulo `p²`. -/
theorem ordinary_even_pred_twice_prime {p r : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hr : Even r) :
    (ordinary r (2*p-1) : ZMod (p^2)) = 2*(p : ZMod (p^2))*(1-2*r) := by
  have hrow : p*1+(p-1) = 2*p-1 := by have := hp.pos; omega
  have ha : 2*p-2+1 = 2*p-1 := by have := hp.pos; omega
  have he : Even (p-1) := by obtain ⟨t,ht⟩ := hp.odd_of_ne_two hp2; exact ⟨t, by omega⟩
  have hs := Int.alternating_sum_range_choose_eq_choose (n := 2*p-2) (m := p-1)
  rw [Nat.sub_add_cancel hp.pos, ha, he.neg_one_pow, one_mul] at hs
  have h := linearize_row hp hr 1
  rw [hrow, hs] at h
  rw [ordinary_half_row _ _ hp.pos, Nat.cast_mul, Nat.cast_ofNat, h]
  simp only [Int.cast_natCast, middle_residue hp hp2]
  ring

end BinomialPowerSums
