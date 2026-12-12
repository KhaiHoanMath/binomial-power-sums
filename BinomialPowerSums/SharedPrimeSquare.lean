import BinomialPowerSums.SharedPrimeBlocks
import BinomialPowerSums.HalfPrimeValuation
import Mathlib.Data.Nat.Choose.Dvd

/-!
# An ordinary prime-block congruence modulo the square of a prime

Clear rows `p` and `p+1` with the same lcm. Four terms survive in the latter
row. Pairing the two terms on each side cancels the deformed boundary
weight to first order. The remaining scalar `2 + r*p` distinguishes
different exponents without needing a harmonic-sum congruence.
-/

namespace BinomialPowerSums.PrimeJet.SharedPrime

open Finset PowerSeries Companions

noncomputable section

private theorem add_one_nilpotent_pow {R : Type*} [CommRing R] {u : R} (hu : u^2 = 0) (r : ℕ) :
    (1 + u)^r = 1 + (r:R)*u := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ, ih, Nat.cast_succ]
    linear_combination (r : R)*hu

private theorem geometric_square_zero {R : Type*} [CommRing R] {u : R} (hu : u^2 = 0) :
    geometric u = 1 + C u * X := by
  ext n
  cases n with
  | zero => simp
  | succ n =>
    cases n with
    | zero => simp [PowerSeries.coeff_one]
    | succ n =>
      simp [PowerSeries.coeff_one, pow_add u n 2, hu]

private theorem geometric_nilpotent_pow {R : Type*} [CommRing R] {u : R} (hu : u^2 = 0)
    (r : ℕ) : geometric u ^ r = 1 + (r : PowerSeries R) * C u * X := by
  rw [geometric_square_zero hu, add_one_nilpotent_pow]
  · ring
  · rw [mul_pow, ← map_pow, hu, map_zero, zero_mul]

private theorem endpoint_row_four {p r : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hr : 2 ≤ r)
    (w : ℕ → ZMod (p^2)) :
    row 1 r (p+1) w =
      side (fun i => -w i) p ^ r *
        (geometric (-w p)^r + ((p+1 : ℕ) : PowerSeries (ZMod (p^2)))^r * geometric (w 0)^r) +
      side w p ^ r *
        (geometric (w p)^r + ((p+1 : ℕ) : PowerSeries (ZMod (p^2)))^r * geometric (-w 0)^r) := by
  let R := PowerSeries (ZMod (p^2))
  let f (k : ℕ) : R := ((p+1).choose k : R)^r *
    (side w k * side (fun i => -w i) (p+1-k))^r
  have hp3 : 2 < p := by have := hp.two_le; omega
  have hcut : ∑ k ∈ range (p+2), f k = ∑ k ∈ ({0,1,p,p+1} : Finset ℕ), f k := by
    symm
    apply sum_subset
    · intro k hk
      simp only [mem_insert, mem_singleton] at hk
      exact mem_range.mpr (by omega)
    · intro k hk hne
      simp only [mem_insert, mem_singleton, not_or] at hne
      have hlt := mem_range.mp hk
      have hc : p ∣ (p+1).choose k := hp.dvd_choose (by omega) (by omega) (by omega)
      have hc' : p^2 ∣ ((p+1).choose k)^r := (pow_dvd_pow p hr).trans (pow_dvd_pow_of_dvd hc r)
      have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hc'
      have hz' : (((p+1).choose k : ℕ) : R)^r = 0 := by
        simpa [R] using congrArg (C (R := ZMod (p^2))) hz
      simp [f, hz']
  have hside (v : ℕ → ZMod (p^2)) : side v (p+1) = side v p * geometric (v p) := by
    simp [side, prod_range_succ]
  have hside0 (v : ℕ → ZMod (p^2)) : side v 0 = 1 := by simp [side]
  have hside1 (v : ℕ → ZMod (p^2)) : side v 1 = geometric (v 0) := by simp [side]
  have hinit : row 1 r (p+1) w = ∑ k ∈ range (p+2), f k := by simp [row, f, R]
  rw [hinit]
  rw [hcut]
  simp [f, R, show 1 ≠ p by omega, show p ≠ 0 by omega, show 0 ≠ p by omega,
    hside0, hside1, hside, mul_pow]
  ring

private theorem endpoint_row_two {p r : ℕ} (hp : p.Prime) (hr : 2 ≤ r)
    (w : ℕ → ZMod (p^2)) :
    row 1 r p w = side (fun i => -w i) p ^ r + side w p ^ r := by
  let R := PowerSeries (ZMod (p^2))
  let f (k : ℕ) : R := (p.choose k : R)^r * (side w k * side (fun i => -w i) (p-k))^r
  have hcut : ∑ k ∈ range p, f k = f 0 := by
    apply Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr hp.pos)
    intro k hk hne
    have hc : p ∣ p.choose k := hp.dvd_choose_self hne (mem_range.mp hk)
    have hc' : p^2 ∣ (p.choose k)^r := (pow_dvd_pow p hr).trans (pow_dvd_pow_of_dvd hc r)
    have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hc'
    have hz' : ((p.choose k : ℕ) : R)^r = 0 := by
      simpa [R] using congrArg (C (R := ZMod (p^2))) hz
    simp [f, hz']
  have hsum : row 1 r p w = (∑ k ∈ range p, f k) + f p := by
    simp [row, sum_range_succ, f, R]
  rw [hsum, hcut]
  simp [f, R, side]

private theorem row_square {p r : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hr : 2 ≤ r)
    (w : ℕ → ZMod (p^2)) (D : ZMod (p^2))
    (w₀ : w 0 = (p : ZMod (p^2))*D) (wlast : w p = w 0) :
    row 1 r (p+1) w = C (2 + (r : ZMod (p^2)) * p) * row 1 r p w := by
  let R := PowerSeries (ZMod (p^2))
  have hnil : (p : ZMod (p^2)) ^ 2 = 0 := by
    rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
  have hP : (p : R)^2 = 0 := by
    simpa [R] using congrArg (C (R := ZMod (p^2))) hnil
  have hA : ((p+1 : ℕ) : R)^r = 1 + (r : R)*(p : R) := by
    simpa only [Nat.cast_add, Nat.cast_one, add_comm (p : R) 1] using add_one_nilpotent_pow hP r
  have hw : (w 0)^2 = 0 := by rw [w₀, mul_pow, hnil, zero_mul]
  have hpos := geometric_nilpotent_pow hw r
  have hneg := geometric_nilpotent_pow (u := -w 0) (by rwa [neg_sq]) r
  rw [endpoint_row_four hp hp2 hr, wlast, hA, hpos, hneg, w₀]
  rw [endpoint_row_two hp hr]
  simp only [map_neg, map_mul, map_natCast, map_add, map_ofNat]
  ring_nf
  simp [R] at hP
  simp only [hP, mul_zero, zero_mul, add_zero, sub_zero]

/-- Simultaneous clearing of the two consecutive ordinary rows. -/
theorem cleared_pair (p s j : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hs : 1 ≤ s) :
    let M := Nat.lcmUpto (p+1)
    ∃ a b : ℤ, (M:ℚ)^(2*j) * ordinaryCompanion (s+1) j p = a ∧
      (M:ℚ)^(2*j) * ordinaryCompanion (s+1) j (p+1) = b ∧
      (b : ZMod (p^2)) = (2 + ((s+1:ℕ) : ZMod (p^2)) * p) * (a : ZMod (p^2)) ∧
      (a : ZMod p) = ((2 * (s+2*j).choose s : ℕ) : ZMod p) *
        ((M / p : ℕ) : ZMod p)^(2*j) := by
  dsimp only
  let M := Nat.lcmUpto (p+1)
  let D : ZMod (p^2) := (M / p : ℕ)
  let w (i : ℕ) : ZMod (p^2) := (M / (i+1) : ℕ)
  have hd : p+1 ∣ M := succ_dvd_rowLCM (N := p+1) (i := p) (by omega)
  have hpM : p ∣ M := dvd_lcm (f := id)
    (mem_Icc.mpr ⟨hp.pos, by omega⟩ : p ∈ Icc 1 (p+1))
  have hD : w 0 = (p : ZMod (p^2)) * D := by
    simp only [w, D, zero_add, Nat.div_one, ← Nat.cast_mul, Nat.mul_div_cancel' hpM]
  have hlast : w p = w 0 := by
    have he : ((p:ZMod (p^2))+1) * w p = w 0 := by
      simp only [w, zero_add, Nat.div_one, ← Nat.cast_succ, ← Nat.cast_mul, Nat.mul_div_cancel' hd]
    have hnil : (p : ZMod (p^2))^2 = 0 := by rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
    rw [hD] at he ⊢
    linear_combination (1 - (p : ZMod (p^2))) * he + (w p - D) * hnil
  let a (n : ℕ) := row 1 (s+1) n (fun i => ((M / (i+1) : ℕ) : ℤ))
  have ha (n : ℕ) (hn : n ≤ p+1) :
      (M:ℚ)^(2*j) * ordinaryCompanion (s+1) j n = coeff (2*j) (a n) := by
    have h := rescale_row_eq_integer 1 (s+1) n M (fun _ hi => succ_dvd_rowLCM (hi.trans_le hn))
    simpa only [ordinaryCompanion, ordinarySeries, PowerSeries.coeff_rescale,
      PowerSeries.coeff_map, Int.coe_castRingHom, a] using congrArg (PowerSeries.coeff (2*j)) h
  refine ⟨_, _, ha p (by omega), ha (p+1) le_rfl, ?_, ?_⟩
  · have hmap (n : ℕ) : PowerSeries.map (Int.castRingHom (ZMod (p^2))) (a n) =
        row 1 (s+1) n w := by
      simp only [a, w, map_row, Int.coe_castRingHom, Int.cast_natCast]
    have h := row_square hp hp2 (show 2 ≤ s+1 by omega) w D hD hlast
    rw [← hmap, ← hmap] at h
    simpa only [coeff_map, Int.coe_castRingHom, coeff_C_mul] using congrArg (coeff (2*j)) h
  · let v (i : ℕ) : ZMod p := (M/(i+1) : ℕ)
    have hv : ∀ i < p*1, ¬p ∣ i+1 → v i = 0 := by
      intro i hi hn
      apply (ZMod.natCast_eq_zero_iff _ _).2
      exact primePower_lcm_weight_vanishes (a := 1) hp (by simp) (by omega) (by rwa [pow_one])
    have h := contracted_ordinary_row p 1 s hp v hv
    rw [mul_one] at h
    have hm : PowerSeries.map (Int.castRingHom (ZMod p)) (a p) = row 1 (s+1) p v := by
      simp only [a, v, map_row, Int.coe_castRingHom, Int.cast_natCast]
    have hr : PowerSeries.map (Int.castRingHom (ZMod p)) (a p) =
        geometric (-v (p-1)) ^ (s+1) + geometric (v (p-1)) ^ (s+1) := by
      rw [hm, h]
      simp [row, side, sum_range_succ]
    have hh := congrArg (coeff (2*j)) hr
    simp only [coeff_map, Int.coe_castRingHom, map_add, coeff_geometric_pow] at hh
    rw [hh]
    simp [v, Nat.sub_add_cancel hp.pos, pow_mul]
    ring

end

end BinomialPowerSums.PrimeJet.SharedPrime
