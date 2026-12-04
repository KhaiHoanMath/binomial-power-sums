import BinomialPowerSums.EvenRows

/-! # All prime-predecessor rows for the ordinary sums of even powers -/

namespace BinomialPowerSums

open Finset

private theorem offset_sign_sum (m k t : ℕ) :
    (∑ i ∈ range (t+1), (-1:ℤ)^i*((m+1).choose (k+i) : ℤ)) =
      ((m+1).choose k : ℤ) - (m.choose k : ℤ) + (-1:ℤ)^t*(m.choose (k+t) : ℤ) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [sum_range_succ,ih,pow_succ,← Nat.add_assoc, Nat.choose_succ_succ]
    push_cast
    ring

private theorem scaled_reduction {p : ℕ} {x y : ℕ} (h : (x : ZMod p) = (y : ZMod p)) :
    (p : ZMod (p^2))*(x : ZMod (p^2)) = (p : ZMod (p^2))*(y : ZMod (p^2)) := by
  have hd : (p : ℤ) ∣ (x : ℤ)-(y : ℤ) := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    simp [h]
  obtain ⟨d,hd⟩ := hd
  have he := congrArg (fun z : ℤ => (z : ZMod (p^2))) hd
  push_cast at he
  have hn : (p : ZMod (p^2))^2 = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
  linear_combination (p : ZMod (p^2))*he + (d : ZMod (p^2))*hn

private theorem digit_block {p : ℕ} (hp : p.Prime) (a j t : ℕ) (ht : t < p) :
    ((p*a+(p-1)).choose (p*j+t) : ZMod p) = (a.choose j : ZMod p)*(-1)^t := by
  let : Fact p.Prime := ⟨hp⟩
  have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p:=p) (n:=p*a+(p-1)) (k:=p*j+t)
  have hp' : p-1 < p := by have := hp.pos; omega
  rw [Nat.mul_add_mod,Nat.mul_add_mod,Nat.mod_eq_of_lt hp',Nat.mod_eq_of_lt ht,
    Nat.mul_add_div hp.pos,Nat.mul_add_div hp.pos,Nat.div_eq_of_lt hp',Nat.div_eq_of_lt ht,
    Nat.add_zero,Nat.add_zero] at h
  rw [(ZMod.natCast_eq_natCast_iff _ _ _).2 h,Nat.cast_mul,mul_comm]
  have ht' := choose_primePower_sub_one hp 1 t (by simpa using ht)
  simpa using congrArg (fun z : ZMod p => (a.choose j : ZMod p)*z) ht'

private theorem alternating_block {p : ℕ} (hp : p.Prime) (hp2 : p≠2) (a j : ℕ) :
    (∑ t ∈ range p, (-1 : ZMod (p^2))^t*((p*a+(p-1)).choose (p*j+t) : ZMod (p^2))) =
      -(p : ZMod (p^2))*a*(a.choose j : ZMod (p^2)) := by
  let m := p*a+(p-2)
  let k := p*j
  let e := k+(p-1)
  let s : ZMod (p^2) := ∑ t ∈ range p, (-1 : ZMod (p^2))^t*((m+1).choose (k+t) : ZMod (p^2))
  let b : ZMod (p^2) := a.choose j
  have hm : m+1=p*a+(p-1) := by dsimp [m]; have := hp.two_le; omega
  have hmz : (m : ZMod (p^2))+1=(p : ZMod (p^2))*(a+1)-1 := by
    dsimp [m]
    push_cast [Nat.cast_sub hp.two_le]
    ring
  have hpn : p-1+1 = p := Nat.sub_add_cancel hp.pos
  have heven : Even (p-1) := by obtain ⟨t,ht⟩ := hp.odd_of_ne_two hp2; exact ⟨t, by omega⟩
  have hS := congrArg (fun z : ℤ => (z : ZMod (p^2))) (offset_sign_sum m k (p-1))
  push_cast at hS
  rw [hpn, heven.neg_one_pow,one_mul] at hS
  change s = ((m+1).choose k : ZMod (p^2)) - (m.choose k : ZMod (p^2)) + (m.choose e : ZMod (p^2)) at hS
  have hleft := congrArg (fun z : ℤ => (z : ZMod (p^2))) (choose_shift_row m k)
  have hright := congrArg (fun z : ℤ => (z : ZMod (p^2))) (choose_shift_row m e)
  push_cast at hleft hright
  have hkz : (k : ZMod (p^2)) = (p : ZMod (p^2))*j := by simp [k]
  have hez : (e : ZMod (p^2)) = (p : ZMod (p^2))*j+p-1 := by simp [e,k,Nat.cast_sub hp.pos]; ring
  have he : ( (p : ZMod (p^2))*(a+1)-1)*s =
      (p : ZMod (p^2))*j*((m+1).choose k : ZMod (p^2))+
      (p : ZMod (p^2))*(a-j)*((m+1).choose e : ZMod (p^2)) := by
    rw [hmz,hkz] at hleft
    rw [hmz,hez] at hright
    linear_combination ((p : ZMod (p^2))*(a+1)-1)*hS - hleft + hright
  have h0 : (p : ZMod (p^2))*((m+1).choose k : ZMod (p^2))=(p : ZMod (p^2))*b := by
    apply scaled_reduction
    simpa [hm,k] using digit_block hp a j 0 hp.pos
  have h1 : (p : ZMod (p^2))*((m+1).choose e : ZMod (p^2))=(p : ZMod (p^2))*b := by
    apply scaled_reduction
    simpa [hm,e,k,heven.neg_one_pow] using digit_block hp a j (p-1) (by have := hp.pos; omega)
  have h : ((p : ZMod (p^2))*(a+1)-1)*s = (p : ZMod (p^2))*a*b := by
    linear_combination he + (j : ZMod (p^2))*h0 + ((a : ZMod (p^2))-j)*h1
  have hn : (p : ZMod (p^2))^2 = 0 := by rw [← Nat.cast_pow,ZMod.natCast_self]
  change _ = -(p : ZMod (p^2))*a*b
  rw [← hm]
  change s = _
  linear_combination -(1+(p : ZMod (p^2))*(a+1))*h + (((a : ZMod (p^2))+1)^2*s - a*(a+1)*b)*hn

private theorem one_step_power {R : Type*} [CommRing R] (b z : R) (hz : z^2=0) (r : ℕ) :
    (b+z)^(r+1) = b^(r+1)+(r+1 : R)*b^r*z := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ (b+z), ih]
    push_cast
    simp only [pow_succ]
    linear_combination ((r : R)+1)*b^r*hz

private theorem even_block_power {p : ℕ} (hp : p.Prime) (hp2 : p≠2) (a j r : ℕ) (hr : Even (r+1)) :
    ∑ t ∈ range p, ((p*a+(p-1)).choose (p*j+t) : ZMod (p^2))^(r+1) =
      (p : ZMod (p^2))*(1-((a : ZMod (p^2))+1)*(r+1))*(a.choose j : ZMod (p^2))^(r+1) := by
  let b : ZMod (p^2) := a.choose j
  let y (t : ℕ) : ℤ := (-1 : ℤ)^t*((p*a+(p-1)).choose (p*j+t) : ℤ)
  have H (t : ℕ) (ht : t<p) : ((y t : ZMod (p^2))-b)^2 = 0 := by
    have he : ((y t : ℤ) : ZMod p) = (a.choose j : ZMod p) := by
      simp only [y,Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,Int.cast_natCast,digit_block hp a j t ht]
      calc
        _ = (a.choose j : ZMod p)*(((-1 : ZMod p)*(-1))^t) := by rw [mul_pow]; ring
        _ = _ := by simp
    have hd : (p : ℤ) ∣ y t -(a.choose j : ℤ) := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      simp [he]
    obtain ⟨d,hd⟩ := hd
    have hred := congrArg (fun z : ℤ => (z : ZMod (p^2))) hd
    push_cast at hred
    dsimp [b]
    rw [hred,mul_pow,← Nat.cast_pow,ZMod.natCast_self,zero_mul]
  have hs : (∑ t ∈ range p, (y t : ZMod (p^2))) = -(p : ZMod (p^2))*a*b := by
    simpa [y,b] using alternating_block hp hp2 a j
  calc
    _ = ∑ t ∈ range p, (b^(r+1)+(r+1 : ZMod (p^2))*b^r*((y t : ZMod (p^2))-b)) := by
      apply sum_congr rfl
      intro t ht
      have he := one_step_power b ((y t : ZMod (p^2))-b) (H t (mem_range.mp ht)) r
      rw [add_sub_cancel] at he
      have hsign : (((-1 : ZMod (p^2))^t)^(r+1))=1 := by
        rw [← pow_mul,Nat.mul_comm t (r+1),pow_mul,hr.neg_one_pow,one_pow]
      simpa only [y, Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,Int.cast_natCast,
        mul_pow, hsign,one_mul] using he
    _ = _ := by
      rw [sum_add_distrib,← mul_sum,sum_sub_distrib,hs]
      simp [b,pow_succ]
      ring

/-- The first prime-adic correction on every predecessor row, including all
multi-digit quotients, for positive even exponents. -/
theorem ordinary_even_predecessor_mod_square {p r : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hr : 0 < r) (he : Even r) (a : ℕ) :
    (ordinary r (p*a+(p-1)) : ZMod (p^2)) =
      (p : ZMod (p^2))*(1-((a : ZMod (p^2))+1)*r)*(ordinary r a : ZMod (p^2)) := by
  obtain ⟨q,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  have hi : p*a+(p-1)+1 = p*(a+1) := by rw [Nat.mul_succ]; have := hp.pos; omega
  simp only [ordinary,Nat.cast_sum,Nat.cast_pow,hi]
  rw [sum_blocks, mul_sum]
  apply sum_congr rfl
  intro j _
  simpa using even_block_power hp hp2 a j q he

end BinomialPowerSums
