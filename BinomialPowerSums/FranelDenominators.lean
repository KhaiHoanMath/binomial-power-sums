import BinomialPowerSums.ClassicalFranel

/-! # Finite-prefix denominators of the classical Franel solutions

The coefficient of degree two in a cube is divisible by three after integral
rescaling. This controls the odd denominator from above. The Casoratian
at odd indices determines the matching lower bound, including at three.
For arbitrary rational initial values, a divisibility criterion reduces the
whole prefix to its two initial coordinates and the secondary denominator.
-/

namespace BinomialPowerSums.Franel

open Finset Companions PowerSeries

private theorem cube_quadratic_multiple (f : PowerSeries ℤ) : (3:ℤ) ∣ coeff 2 (f^3) := by
  have h2 (g h : PowerSeries ℤ) : coeff 2 (g*h) =
      constantCoeff g * coeff 2 h + coeff 1 g * coeff 1 h + coeff 2 g * constantCoeff h := by
    rw [coeff_mul, show antidiagonal 2 = {(0,2),(1,1),(2,0)} by decide]
    simp [coeff_zero_eq_constantCoeff]
    ring
  refine ⟨constantCoeff f * (constantCoeff f * coeff 2 f + (coeff 1 f)^2), ?_⟩
  rw [pow_succ, pow_two, h2, h2, coeff_one_mul, map_mul]
  ring

/-- The quadratic coefficient of the rescaled cubic row carries a factor of
three, which cancels the odd factor in the normalization of the secondary. -/
theorem secondary_den_dvd (n : ℕ) : (secondary n).den ∣ 4 * Nat.lcmUpto n ^ 2 := by
  let L := Nat.lcmUpto n
  let w (i : ℕ) : ℤ := (L/(i+1) : ℕ)
  have hscaled : (L : ℚ)^2 * ordinaryCompanion 3 1 n = (coeff 2 (row 1 3 n w) : ℤ) := by
    have hr := rescale_row_eq_integer 1 3 n L (fun i hi => succ_dvd_rowLCM hi)
    simpa only [ordinaryCompanion, ordinarySeries, mul_one, coeff_map, coeff_rescale,
      Int.coe_castRingHom] using congrArg (coeff 2) hr
  have hd : (3:ℤ) ∣ coeff 2 (row 1 3 n w) := by
    simp only [row, map_sum, one_pow, one_mul]
    apply Finset.dvd_sum
    intro k _
    have hc : (((n.choose k : ℤ)^3 : ℤ) : PowerSeries ℤ) = C ((n.choose k : ℤ)^3) := by simp
    rw [hc,coeff_C_mul]
    exact dvd_mul_of_dvd_right (cube_quadratic_multiple _) _
  obtain ⟨z, hz⟩ := hd
  apply den_dvd_of_clear
  refine ⟨z, ?_⟩
  rw [hz, Int.cast_mul] at hscaled
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, secondary]
  change 4 * (L:ℚ)^2 * (ordinaryCompanion 3 1 n / 12) = _
  linear_combination hscaled / 3

/-- On any interval through N, the odd part of the common denominator
divides the square of lcm(1,…,N), including the prime three. -/
theorem secondary_commonDenominator_dvd (N₀ N : ℕ) :
    commonDenominator secondary N₀ N ∣ 4 * Nat.lcmUpto N ^ 2 := by
  apply Finset.lcm_dvd
  intro n hn
  exact (secondary_den_dvd n).trans (Nat.mul_dvd_mul_left 4
    (pow_dvd_pow_of_dvd (lcmUpto_dvd_of_le (Finset.mem_Icc.mp hn).2) 2))

/-- At any positive odd index, the reduced denominator of the Casoratian
is the square of the index. Both entries of this determinant occur in the
prefix through that index. -/
theorem odd_square_dvd_secondary_commonDenominator {m N : ℕ} (hm : Odd m) (hN : m ≤ N) :
    m^2 ∣ commonDenominator secondary 0 N := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n+1 := ⟨m-1, by have := hm.pos; omega⟩
  let W : ℚ := (ordinary 3 n : ℚ) * secondary (n+1) - (ordinary 3 (n+1) : ℚ) * secondary n
  have hcase : ((n:ℚ)+1)^2 * W = (-8:ℚ)^n := by
    simpa [W] using casoratian secondary secondary_step n
  have hrat : W = ((-8:ℤ)^n : ℤ) / (((n+1)^2 : ℕ) : ℚ) := by
    apply (eq_div_iff (by positivity)).2
    push_cast
    rw [mul_comm]
    exact hcase
  have hcop : Nat.Coprime (8^n) ((n+1)^2) := by
    rw [show (8:ℕ) = 2^3 by decide]
    exact (((Nat.coprime_two_left.mpr hm).pow_left 3).pow_left n).pow_right 2
  have hden : W.den = (n+1)^2 := by
    have h := Rat.den_div_eq_of_coprime (a := (-8:ℤ)^n) (b := (((n+1)^2 : ℕ):ℤ))
      (by positivity) (by simpa only [Int.natAbs_pow, Int.natAbs_natCast,
        show (-8:ℤ).natAbs = 8 by decide] using hcop)
    rw [hrat]
    exact_mod_cast h
  have hone (k j : ℕ) (hj : j ≤ N) :
      ((k:ℚ)*secondary j).den ∣ commonDenominator secondary 0 N := by
    have hd : (secondary j).den ∣ commonDenominator secondary 0 N :=
      Finset.dvd_lcm (f := fun i => (secondary i).den) (mem_Icc.mpr ⟨Nat.zero_le _,hj⟩)
    exact (by simpa using Rat.mul_den_dvd (k:ℚ) (secondary j) : ((k:ℚ)*secondary j).den ∣ (secondary j).den).trans hd
  rw [← hden]
  exact (Rat.sub_den_dvd_lcm _ _).trans (Nat.lcm_dvd (hone _ _ hN) (hone _ _ (by omega)))

/-- Every odd prime power in the prefix contributes twice its exponent
to the common denominator of the normalized secondary solution. -/
theorem odd_primePower_dvd_secondary_commonDenominator {p a N : ℕ}
    (hp : p.Prime) (ho : p ≠ 2) (hN : p^a ≤ N) :
    p^(2*a) ∣ commonDenominator secondary 0 N := by
  simpa [pow_mul, mul_comm] using
    odd_square_dvd_secondary_commonDenominator ((hp.odd_of_ne_two ho).pow (n := a)) hN

/-- For every odd prime, the common denominator of the normalized secondary
Franel solution through `N` has the same exponent as the square of the
least common multiple of the positive odd integers through `N`. -/
theorem secondary_commonDenominator_odd_exponent {p : ℕ} (hp : p.Prime) (ho : p ≠ 2) (N : ℕ) :
    (commonDenominator secondary 0 N).factorization p = 2 * p.log N := by
  have hD : commonDenominator secondary 0 N ≠ 0 :=
    Finset.lcm_ne_zero_iff.mpr (fun _ _ => Rat.den_nz _)
  have hM : Nat.lcmUpto N ^ 2 ≠ 0 := pow_ne_zero _ (Nat.lcmUpto_ne_zero _)
  have hp4 : ¬p ∣ 4 := by
    intro h
    have h2 := hp.dvd_of_dvd_pow (show p ∣ 2^2 by simpa using h)
    exact ho ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2)
  apply le_antisymm
  · have h := ord_mono hD (mul_ne_zero (by decide : (4:ℕ) ≠ 0) hM)
      (secondary_commonDenominator_dvd 0 N) p
    simpa [Nat.factorization_mul (by decide : (4:ℕ) ≠ 0) hM,
      Nat.factorization_eq_zero_of_not_dvd hp4, Nat.factorization_pow, Nat.factorization_lcmUpto _ hp] using h
  · by_cases hN : N = 0
    · simp [hN]
    exact (hp.pow_dvd_iff_le_factorization hD).mp
      (odd_primePower_dvd_secondary_commonDenominator hp ho (Nat.pow_log_le_self p hN))

private theorem den_dvd_iff_clear_nat (x : ℚ) (m : ℕ) :
    x.den ∣ m ↔ ∃ z : ℤ, (m : ℚ)*x = z := by
  rw [← Int.natCast_dvd_natCast, ← integral_mul_iff_den_dvd]
  simp only [Int.cast_natCast, mul_comm (x : ℚ)]

private theorem prefix_dvd_iff_clear (v : ℕ → ℚ) (N m : ℕ) :
    commonDenominator v 0 N ∣ m ↔ ∀ n ≤ N, ∃ z : ℤ, (m:ℚ)*v n = z := by
  simp [commonDenominator, Finset.lcm_dvd_iff, den_dvd_iff_clear_nat]

/-- Since the secondary sequence contains 1 at the first index, clearing every
value in a prefix by a rational scalar forces that scalar to be an integral
multiple of the common denominator. -/
private theorem clear_secondary_iff (y : ℚ) {N : ℕ} (hN : 1 ≤ N) :
    (∀ n ≤ N, ∃ z : ℤ, y*secondary n = z) ↔
    ∃ z : ℤ, y/(commonDenominator secondary 0 N : ℚ) = z := by
  let D := commonDenominator secondary 0 N
  have hd : D ≠ 0 := Finset.lcm_ne_zero_iff.mpr (fun _ _ => Rat.den_nz _)
  have hD : (D:ℚ) ≠ 0 := by exact_mod_cast hd
  constructor
  · intro h
    obtain ⟨c,hc⟩ := h 1 hN
    have hy : y = c := by simpa using hc
    have hdiv : D ∣ c.natAbs := by
      apply Finset.lcm_dvd
      intro n hn
      apply Int.ofNat_dvd_left.mp
      apply (integral_mul_iff_den_dvd _ _).mp
      simpa only [← hy, mul_comm (secondary n)] using h n (mem_Icc.mp hn).2
    obtain ⟨k,hk⟩ := Int.ofNat_dvd_left.mpr hdiv
    refine ⟨k,(div_eq_iff hD).2 ?_⟩
    rw [hy,hk,Int.cast_mul,Int.cast_natCast,mul_comm]
  · rintro ⟨k, hk⟩ n hn
    obtain ⟨z,hz⟩ := ((prefix_dvd_iff_clear secondary N D).mp dvd_rfl) n hn
    refine ⟨k*z,?_⟩
    rw [(div_eq_iff hD).mp hk,mul_assoc,hz,Int.cast_mul]

/-- For arbitrary rational initial values, the finite prefix denominator is
determined by the initial scalar, its discrepancy, and the corresponding
prefix denominator of the secondary solution. -/
theorem solution_commonDenominator (u : ℕ → ℚ)
    (hu : ∀ n : ℕ, ((n:ℚ)+2)^2*u (n+2) =
      (7*(n:ℚ)^2+21*n+16)*u (n+1) + 8*((n:ℚ)+1)^2*u n)
    {N : ℕ} (hN : 1 ≤ N) :
    commonDenominator u 0 N =
      Nat.lcm (u 0).den (((u 1-2*u 0)/(commonDenominator secondary 0 N : ℚ)).den) := by
  let D : ℚ := commonDenominator secondary 0 N
  let a := u 0
  let b := u 1 - 2*u 0
  have hsol (n : ℕ) : u n = a*(ordinary 3 n : ℚ) + b*secondary n := solution_formula u hu n
  have hchar (m : ℕ) : commonDenominator u 0 N ∣ m ↔ a.den ∣ m ∧ (b/D).den ∣ m := by
    rw [prefix_dvd_iff_clear, den_dvd_iff_clear_nat, den_dvd_iff_clear_nat]
    constructor
    · intro h
      obtain ⟨A,hA⟩ := h 0 (Nat.zero_le N)
      change (m:ℚ)*a = A at hA
      refine ⟨⟨A,hA⟩,?_⟩
      rw [← mul_div_assoc]
      apply (clear_secondary_iff _ hN).mp
      intro n hn
      obtain ⟨z,hz⟩ := h n hn
      refine ⟨z-A*(ordinary 3 n : ℤ),?_⟩
      rw [hsol n, mul_add, ← mul_assoc, hA] at hz
      push_cast
      linear_combination hz
    · rintro ⟨⟨A,hA⟩,hb⟩ n hn
      rw [← mul_div_assoc] at hb
      obtain ⟨z,hz⟩ := (clear_secondary_iff _ hN).mpr hb n hn
      refine ⟨A*(ordinary 3 n : ℤ)+z,?_⟩
      rw [hsol n, mul_add, ← mul_assoc, hA, ← mul_assoc, hz]
      push_cast
      ring
  exact Nat.dvd_antisymm ((hchar _).mpr ⟨Nat.dvd_lcm_left _ _,Nat.dvd_lcm_right _ _⟩)
    (Nat.lcm_dvd ((hchar _).mp dvd_rfl).1 ((hchar _).mp dvd_rfl).2)

end BinomialPowerSums.Franel
