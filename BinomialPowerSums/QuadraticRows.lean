import BinomialPowerSums.Pascal
import BinomialPowerSums.Lucas
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Complex.Basic

/-! # Quadratic prime-row moments for arbitrary binomial powers

The two columns congruent to zero and one modulo `p` survive modulo `p³`.
Their second-order term records the quadratic weight `j*(a-j)`.
-/

namespace BinomialPowerSums

private theorem neighbor_power (r : ℕ) {R : Type*} [CommRing R] {P : R} (hn : P^3=0) (a i b u : R)
    (h : u*(1+P*i) = b*(1+P*a)) :
    u^r = b^r * (1+(r : R)*P*(a-i) + P^2*((r.choose 2 : R)*(a-i)^2 - r*i*(a-i))) := by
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
  have h5 (s : ℕ) : (1+z)^s = 1+(s : R)*z+(s.choose 2 : R)*z^2 := by
    induction s with
    | zero => simp
    | succ s ih =>
      rw [pow_succ, ih, Nat.choose_succ_succ, Nat.choose_one_right]
      push_cast
      linear_combination (s.choose 2 : R)*hz
  rw [show 1+P*(a-i)-P^2*i*(a-i)=1+z by dsimp [z]; ring, h5 r, hz2]
  dsimp [z]
  ring

/-- Exact second-order expansion for both surviving columns, over `ℤ/p³ℤ`. -/
theorem consecutive_powers_mod_cube (r p a j : ℕ) :
    (((p*a+1).choose (p*j) : ZMod (p^3))^r + ((p*a+1).choose (p*j+1) : ZMod (p^3))^r) =
    ((p*a).choose (p*j) : ZMod (p^3))^r *
      (2 + (r : ZMod (p^3))*(p : ZMod (p^3))*a + (p : ZMod (p^3))^2 * ((r.choose 2 : ZMod (p^3))*(a : ZMod (p^3))^2-(2*(r.choose 2 : ZMod (p^3)) + 2*r)*j*(a-j))) := by
  let B : ZMod (p^3) := (p*a).choose (p*j)
  have hn : (p : ZMod (p^3))^3 = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
  have h1 := congrArg (fun z : ℤ => (z : ZMod (p^3))) (choose_shift_row (p*a) (p*j))
  have h2 := congrArg (fun z : ℕ => (z : ZMod (p^3))) (Nat.add_one_mul_choose_eq (p*a) (p*j))
  push_cast at h1 h2
  have H1 := neighbor_power r hn (a : ZMod (p^3)) ((a : ZMod (p^3))-j) B
    ((p*a+1).choose (p*j) : ZMod (p^3)) (by dsimp [B]; linear_combination -h1)
  have H2 := neighbor_power r hn (a : ZMod (p^3)) (j : ZMod (p^3)) B
    ((p*a+1).choose (p*j+1) : ZMod (p^3)) (by dsimp [B]; linear_combination -h2)
  rw [H1,H2]
  dsimp [B]
  ring

open Finset

private theorem power_residue_columns {p r : ℕ} (hr : 3 ≤ r) (hp : p.Prime) (a b : ℕ) (hb : b < p) :
    (ordinary r (p*a+b) : ZMod (p^3)) =
    ∑ j ∈ range (a+1), ∑ t ∈ range (b+1), ((p*a+b).choose (p*j+t) : ZMod (p^3))^r := by
  let : Fact p.Prime := ⟨hp⟩
  rw [← sum_choose_extended r (p*a+b) (p*(a+1)) (by omega) (by rw [Nat.mul_succ]; omega),
    sum_blocks]
  apply sum_congr rfl
  intro j _
  symm
  apply sum_subset (range_mono (by omega))
  intro t ht hbt
  have ht' := mem_range.mp ht
  have hbt' : b < t := by simpa using hbt
  have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := p) (n := p*a+b) (k := p*j+t)
  rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt ht',
    Nat.choose_eq_zero_of_lt hbt', zero_mul] at h
  have hd := Nat.modEq_zero_iff_dvd.mp h
  have hd' : p^3 ∣ ((p*a+b).choose (p*j+t))^r :=
    (pow_dvd_pow p hr).trans (pow_dvd_pow_of_dvd hd _)
  simpa using (ZMod.natCast_eq_zero_iff _ _).2 hd'

/-- The quadratic moment of the binomial power distribution. -/
def quadraticMoment (r a : ℕ) : ℕ := ∑ j ∈ range (a+1), j*(a-j)*(a.choose j)^r

/-- The neighboring binomial-power row through second order in the prime. -/
theorem ordinary_power_mod_cube {p r : ℕ} (hr : 3 ≤ r) (hp : p.Prime) (a : ℕ) :
    (ordinary r (p*a+1) : ZMod (p^3)) - (2+(r : ZMod (p^3))*(p : ZMod (p^3))*a)*(ordinary r (p*a) : ZMod (p^3)) =
    (p : ZMod (p^3))^2*((r.choose 2 : ZMod (p^3))*(a : ZMod (p^3))^2*(ordinary r a : ZMod (p^3))-(2*(r.choose 2 : ZMod (p^3)) + 2*r)*(quadraticMoment r a : ZMod (p^3))) := by
  let : Fact p.Prime := ⟨hp⟩
  have h0 := power_residue_columns hr hp a 0 hp.pos
  have h1 := power_residue_columns hr hp a 1 hp.one_lt
  simp only [Nat.add_zero, zero_add, sum_range_one] at h0
  simp only [sum_range_succ, range_zero, sum_empty, Nat.add_zero, zero_add] at h1
  rw [← sum_range_succ] at h1
  rw [h0,h1]
  simp_rw [consecutive_powers_mod_cube]
  simp only [ordinary, quadraticMoment, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro j hj
  rw [Nat.cast_sub (mem_range_succ_iff.mp hj)]
  let B := ((p*a).choose (p*j))^r
  let C := (a.choose j)^r
  have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := p) (n := p*a) (k := p*j)
  have hb : B ≡ C [MOD p] := by
    apply Nat.ModEq.pow
    simpa [B,C,hp.pos] using h
  have hd : (p : ℤ) ∣ (B : ℤ)-(C : ℤ) := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    simp only [Int.cast_sub, Int.cast_natCast, sub_eq_zero]
    exact (ZMod.natCast_eq_natCast_iff _ _ _).2 hb
  obtain ⟨d,hd⟩ := hd
  have hred := congrArg (fun z : ℤ => (z : ZMod (p^3))) hd
  push_cast at hred
  have hnil : (p : ZMod (p^3))^3 = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
  have he : (p : ZMod (p^3))^2*((B : ZMod (p^3))-(C : ZMod (p^3)))=0 := by
    rw [hred]
    linear_combination (d : ZMod (p^3))*hnil
  dsimp [B,C] at he
  push_cast at he
  linear_combination ((r.choose 2 : ZMod (p^3))*(a : ZMod (p^3))^2-(2*(r.choose 2 : ZMod (p^3)) + 2*r)*j*(a-j))*he

end BinomialPowerSums
