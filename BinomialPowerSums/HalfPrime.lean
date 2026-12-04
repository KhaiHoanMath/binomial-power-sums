import BinomialPowerSums.AlternatingIntervals
import BinomialPowerSums.SecondCoefficient
import BinomialPowerSums.HalfPrimeValuation
import Mathlib.Data.Nat.Choose.Dvd

/-! # The alternating row at the half-prime index

The four boundary terms of row `p+1` come in two adjacent pairs. In each
pair the common product can be retained intact while expanding its two
boundary weights to first order modulo `p²`.
-/

namespace BinomialPowerSums.Companions

open Finset PowerSeries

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
    row (-1) r (p+1) w =
      side (fun i => -w i) p ^ r *
        (geometric (-w p)^r - ((p+1 : ℕ) : PowerSeries (ZMod (p^2)))^r * geometric (w 0)^r) +
      side w p ^ r *
        (geometric (w p)^r - ((p+1 : ℕ) : PowerSeries (ZMod (p^2)))^r * geometric (-w 0)^r) := by
  let R := PowerSeries (ZMod (p^2))
  let f (k : ℕ) : R := (-1)^k * ((p+1).choose k : R)^r *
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
  have hinit : row (-1) r (p+1) w = ∑ k ∈ range (p+2), f k := by simp [row, f, R]
  rw [hinit]
  rw [hcut]
  simp [f, R, show 1 ≠ p by omega, show p ≠ 0 by omega, show 0 ≠ p by omega,
    hside0, hside1, hside, (hp.odd_of_ne_two hp2).neg_one_pow, pow_succ (-1 : R) p, mul_pow]
  ring

/-- The four boundary terms give their first-order expression modulo `p²`.
The side products on the right are required only modulo `p`. -/
theorem alternating_half_prime_row {p r : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hr : 2 ≤ r)
    (w : ℕ → ZMod (p^2)) (D : ZMod (p^2)) (w₀ : w 0 = (p : ZMod (p^2))*D) (wlast : w p = w 0) :
    row (-1) r (p+1) w = -(r : PowerSeries (ZMod (p^2))) * (p : PowerSeries (ZMod (p^2))) *
      (side (fun i => -w i) p ^ r * (1 + 2*C D*X) +
       side w p ^ r * (1 - 2*C D*X)) := by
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
  change _ = -(r : R) * (p:R) * _
  simp only [map_neg, map_mul, map_natCast]
  ring_nf
  simp only [hP, mul_zero, zero_mul, add_zero, sub_zero]
  ring

private abbrev reduceSq (p : ℕ) : ZMod (p^2) →+* ZMod p :=
  ZMod.castHom (dvd_pow_self p (by decide)) (ZMod p)

/-- Equal reductions modulo `p` become equal modulo `p²` after multiplying by `p`. -/
private theorem mul_prime_of_same_reduction (p : ℕ) (hp : p.Prime) {u v : PowerSeries (ZMod (p^2))}
    (h : PowerSeries.map (reduceSq p) u = PowerSeries.map (reduceSq p) v) :
    (p : PowerSeries (ZMod (p^2)))*u = (p : PowerSeries (ZMod (p^2)))*v := by
  let : NeZero (p^2) := ⟨pow_ne_zero _ hp.ne_zero⟩
  ext k
  have hc := congrArg (PowerSeries.coeff k) h
  simp only [PowerSeries.coeff_map] at hc
  let x := PowerSeries.coeff k u
  let y := PowerSeries.coeff k v
  have hh : (x.val : ZMod p) = (y.val : ZMod p) := by
    simpa only [← map_natCast (reduceSq p), ZMod.natCast_zmod_val] using hc
  have hmod := ((ZMod.natCast_eq_natCast_iff _ _ _).mp hh).mul_left' p
  have hv : ((p*x.val : ℕ) : ZMod (p^2)) = ↑(p*y.val) :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mpr (by simpa [sq] using hmod)
  rw [show (p : PowerSeries (ZMod (p^2))) = C (p : ZMod (p^2)) by simp,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul]
  simpa only [Nat.cast_mul, ZMod.natCast_zmod_val] using hv

/-- The complete endpoint congruence with the pole factors expressed by
geometric series. The integer `D` is the row lcm divided by `p`. -/
theorem alternating_half_prime_cleared {p r : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hr : 2 ≤ r) :
    let M := Nat.lcmUpto (p+1)
    let D := ((M / p : ℕ) : ZMod (p^2))
    let w (i : ℕ) : ZMod (p^2) := (M / (i+1) : ℕ)
    row (-1) r (p+1) w = -(r : PowerSeries (ZMod (p^2))) * (p : PowerSeries (ZMod (p^2))) *
      (geometric (-D)^r * (1 + 2*C D*X) + geometric D^r * (1 - 2*C D*X)) := by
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
    have hval : p ∣ M/(p+1) := by
      have hh : p ∣ (M/(p+1))*(p+1) := by rwa [Nat.div_mul_cancel hd]
      exact (hp.dvd_mul.mp hh).resolve_right (by
        intro h
        have := Nat.dvd_sub h (dvd_refl p)
        simp [hp.not_dvd_one] at this)
    obtain ⟨v, hv⟩ := hval
    have hM : M = p*v*(p+1) := by rw [← hv, Nat.div_mul_cancel hd]
    change ((M/(p+1) : ℕ) : ZMod (p^2)) = ((M/(0+1) : ℕ) : ZMod (p^2))
    simp only [zero_add, Nat.div_one, hv]
    rw [hM]
    push_cast
    have hnil : (p : ZMod (p^2))^2 = 0 := by rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
    linear_combination -(v : ZMod (p^2)) * hnil
  change row (-1) r (p+1) w = -(r : PowerSeries (ZMod (p^2))) * (p : PowerSeries (ZMod (p^2))) * _
  rw [alternating_half_prime_row hp hp2 hr w D hD hlast]
  simp only [mul_assoc (-(r : PowerSeries (ZMod (p^2)))) (p : PowerSeries (ZMod (p^2)))]
  apply congrArg (fun t => -(r : PowerSeries (ZMod (p^2))) * t)
  apply mul_prime_of_same_reduction p hp
  let v (i : ℕ) : ZMod p := (M/(i+1) : ℕ)
  have hw : ∀ i < p, i+1 ≠ p → v i = 0 := by
    intro i hi hn
    apply (ZMod.natCast_eq_zero_iff _ _).mpr
    have hd' := succ_dvd_rowLCM (N := p+1) (i := i) (by omega)
    have hh : p ∣ (M/(i+1))*(i+1) := by rwa [Nat.div_mul_cancel hd']
    exact (hp.dvd_mul.mp hh).resolve_right fun h => (by omega : ¬p ≤ i+1) (Nat.le_of_dvd (by omega) h)
  have hw' : ∀ i < p, i+1 ≠ p → -v i = 0 := fun i hi hn => by simp [hw i hi hn]
  have hlast' : v (p-1) = reduceSq p D := by simp [v, D, Nat.sub_add_cancel hp.pos]
  have hside : PowerSeries.map (reduceSq p) (side w p) =
      PowerSeries.map (reduceSq p) (geometric D) := by
    simp only [side, map_prod, map_geometric, w, map_natCast]
    simpa only [side, if_pos le_rfl, hlast'] using side_sparse hp.pos le_rfl v hw
  have hneg : PowerSeries.map (reduceSq p) (side (fun i => -w i) p) =
      PowerSeries.map (reduceSq p) (geometric (-D)) := by
    simp only [side, map_prod, map_geometric, w, map_natCast, map_neg]
    simpa only [side, if_pos le_rfl, hlast'] using side_sparse hp.pos le_rfl (fun i => -v i) hw'
  simp only [map_add, map_mul, map_sub, map_pow, hside, hneg]
  rfl

/-- The cleared numerator at `2n=p+1`, including the explicit nonzero residue
after removing one power of the prime. -/
theorem alternating_half_prime_numerator {p n s : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hn : 2*n = p+1) (hs : 0 < s) (j : ℕ) :
    let M := Nat.lcmUpto (p+1)
    let D := ((M/p : ℕ) : ZMod (p^2))
    ∃ z : ℤ, (M : ℚ)^(2*j) * alternatingCompanion (s+1) j n = z ∧
      (z : ZMod (p^2)) = (p : ZMod (p^2)) *
        (-((-1 : ZMod (p^2))^n) * ((s+1 : ℕ) : ZMod (p^2)) * D^(2*j) * (halfPrimeCoefficient s j : ZMod (p^2))) := by
  dsimp only
  let M := Nat.lcmUpto (p+1)
  let D : ZMod (p^2) := (M/p : ℕ)
  let w (i : ℕ) : ℤ := (M/(i+1) : ℕ)
  let v (i : ℕ) : ZMod (p^2) := (M/(i+1) : ℕ)
  let g := (-1 : PowerSeries ℤ)^n * row (-1) (s+1) (p+1) w
  let z := PowerSeries.coeff (2*j) g
  refine ⟨z, ?_, ?_⟩
  · have h := rescale_row_eq_integer (-1) (s+1) (p+1) M (fun _ hi => succ_dvd_rowLCM hi)
    have h' : PowerSeries.rescale (M : ℚ) (alternatingSeries (s+1) n) =
        PowerSeries.map (Int.castRingHom ℚ) g := by simp [alternatingSeries, g, h, w, hn]
    simpa only [alternatingCompanion, PowerSeries.coeff_rescale, PowerSeries.coeff_map,
      Int.coe_castRingHom] using congrArg (PowerSeries.coeff (2*j)) h'
  · let F := geometric (-D)^(s+1) * (1+2*C D*X) + geometric D^(s+1) * (1-2*C D*X)
    have hm : PowerSeries.map (Int.castRingHom (ZMod (p^2))) (row (-1) (s+1) (p+1) w) =
        row (-1) (s+1) (p+1) v := by
      simp only [map_row, w, v, Int.coe_castRingHom, Int.cast_natCast]
    have hseries : PowerSeries.map (Int.castRingHom (ZMod (p^2))) g =
        C ((-1 : ZMod (p^2))^n * (-((s+1 : ℕ) : ZMod (p^2))) * (p : ZMod (p^2))) * F := by
      have hrow := alternating_half_prime_cleared (r := s+1) hp hp2 (by omega)
      change row (-1) (s+1) (p+1) v = -((s+1 : ℕ) : PowerSeries (ZMod (p^2))) * (p : PowerSeries (ZMod (p^2))) * F at hrow
      simp only [g, map_mul, map_pow, map_neg, map_one, hm, hrow, map_natCast]
      ring
    have h := congrArg (PowerSeries.coeff (2*j)) hseries
    simp only [PowerSeries.coeff_map, Int.coe_castRingHom, PowerSeries.coeff_C_mul,
      F, coeff_halfPrime_series] at h
    change (z : ZMod (p^2)) = _
    rw [show (z : ZMod (p^2)) = _ from h]
    change _ = (p : ZMod (p^2)) * (-((-1 : ZMod (p^2))^n) * ((s+1 : ℕ) : ZMod (p^2)) * D^(2*j) * _)
    push_cast
    ring

/-- At the half-prime index the denominator loses exactly one power of the
prime in positive degree throughout the alternating recurrence range. -/
theorem alternatingCompanion_halfPrime_den (s j : ℕ) (hj : 2*j < s) (hj0 : 0 < j) :
    ∃ K, ∀ p > K, p.Prime →
      (alternatingCompanion (s+1) j ((p+1)/2)).den.factorization p = 2*j-1 := by
  let e := halfPrimeCoefficient s j
  refine ⟨e.natAbs + s + 3, fun p hh hp => ?_⟩
  let : Fact p.Prime := ⟨hp⟩
  let n := (p+1)/2
  let M := Nat.lcmUpto (p+1)
  have ho := hp.odd_of_ne_two (by omega)
  have hn : 2*n = p+1 := by obtain ⟨v, hv⟩ := ho; dsimp [n]; omega
  obtain ⟨z, hz, hr⟩ := alternating_half_prime_numerator hp (by omega) hn (by omega : 0 < s) j
  have hd : p ∣ M := dvd_lcm (f := id)
    (mem_Icc.mpr ⟨hp.pos, by omega⟩ : p ∈ Icc 1 (p+1))
  have hpos := Nat.div_pos (Nat.le_of_dvd (Nat.lcmUpto_pos _) hd) hp.pos
  have hlog : p.log (p+1) = 1 := Nat.log_eq_one_iff'.2 ⟨by omega, by nlinarith [hp.two_le]⟩
  have hMp : M.factorization p = 1 := by simp [M, Nat.factorization_lcmUpto _ hp, hlog]
  have hunit : ((M/p : ℕ) : ZMod p) ≠ 0 := by
    rw [ne_eq, ZMod.natCast_eq_zero_iff]
    intro habs
    have hpos' := hp.factorization_pos_of_dvd hpos.ne' habs
    change 0 < (M/p).factorization p at hpos'
    simp [Nat.factorization_div hd, hMp, hp.factorization] at hpos'
  have he : (e : ZMod p) ≠ 0 := by
    rw [ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd, Int.ofNat_dvd_left]
    have hep : 0 < e.natAbs := Int.natAbs_pos.mpr (halfPrimeCoefficient_pos s j hj).ne'
    intro h
    have := Nat.le_of_dvd hep h
    omega
  have hs : ((s+1 : ℕ) : ZMod p) ≠ 0 := by
    rw [ne_eq, ZMod.natCast_eq_zero_iff]
    intro h
    have := Nat.le_of_dvd (Nat.succ_pos s) h
    omega
  have hval := dvd_once_of_residue_square hp hr (by
    simp only [map_mul, map_pow, map_neg, map_one, map_natCast, map_intCast]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))) hs)
      (pow_ne_zero _ hunit)) he)
  exact den_factorization_of_scaled_once hp (Nat.lcmUpto_pos _) hMp (by omega) hz hval.1 hval.2

end

end BinomialPowerSums.Companions
