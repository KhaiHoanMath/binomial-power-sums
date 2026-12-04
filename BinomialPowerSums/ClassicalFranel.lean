import BinomialPowerSums.SecondaryFranel
import BinomialPowerSums.FirstApery
import BinomialPowerSums.PiSquare
import BinomialPowerSums.OrdinaryGrowth

/-! # Arithmetic and Apéry limits for the classical Franel recurrence -/

namespace BinomialPowerSums.Franel

open Filter Topology Finset Companions

noncomputable section

/-- The Apéry limit of Zagier's normalized secondary solution. -/
theorem secondary_apery_limit :
    Tendsto (fun n : ℕ => (secondary n : ℝ)/(ordinary 3 n : ℝ)) atTop (𝓝 (Real.pi^2/24)) := by
  have h := (ordinary_first_apery_limit 2).div_const (12:ℝ)
  convert h using 1
  · funext n
    simp only [secondary, Rat.cast_div, Rat.cast_ofNat]
    ring
  · congr 1
    norm_num
    ring

/-- The secondary limit is irrational. -/
theorem irrational_secondary_limit : Irrational (Real.pi^2/24) := by
  exact Cartwright.irrational_pi_sq.div_natCast (m := 24) (by decide)

/-- The limit on a rational Franel solution is irrational exactly when its
secondary coefficient is nonzero. -/
theorem irrational_limit_iff (a b : ℚ) :
    Irrational ((a:ℝ) + (b:ℝ)*(Real.pi^2/24)) ↔ b ≠ 0 := by
  rw [irrational_ratCast_add_iff, irrational_ratCast_mul_iff]
  simp [irrational_secondary_limit]

/-- The limit of any rational solution is its initial scalar plus the
secondary limit times its second initial coordinate. -/
theorem solution_apery_limit (u : ℕ → ℚ)
    (h : ∀ n : ℕ, ((n:ℚ)+2)^2*u (n+2) = (7*(n:ℚ)^2+21*n+16)*u (n+1) + 8*((n:ℚ)+1)^2*u n) :
    Tendsto (fun n : ℕ => (u n : ℝ)/(ordinary 3 n : ℝ)) atTop
      (𝓝 ((u 0 : ℝ) + ((u 1-2*u 0 : ℚ):ℝ)*(Real.pi^2/24))) := by
  apply (tendsto_const_nhds.add (secondary_apery_limit.const_mul ((u 1-2*u 0 : ℚ):ℝ))).congr'
  filter_upwards with n
  rw [solution_formula u h n]
  push_cast
  have hn : (ordinary 3 n : ℝ) ≠ 0 := by exact_mod_cast (ordinary_pos 3 n).ne'
  field_simp

private def coordinates (a b : ℚ) (j : ℕ) : ℚ := if j = 0 then a else b/12

private theorem coordinates_eq (a b : ℚ) (n : ℕ) :
    (∑ j ∈ range (1+1), coordinates a b j * ordinaryCompanion 3 j n) =
      a*(ordinary 3 n : ℚ) + b*secondary n := by
  simp [sum_range_succ, coordinates, secondary]
  ring

/-- The exact logarithmic growth rate of the common denominator of the
secondary solution, for every choice of initial index. -/
theorem secondary_denominator_growth (N : ℕ) :
    Tendsto (fun n : ℕ => Real.log (commonDenominator secondary N n) / n) atTop (𝓝 2) := by
  have h := ordinary_denominator_growth 3 1 N (by decide) (coordinates 0 1) (by norm_num [coordinates])
  simpa [coordinates_eq] using h

/-- Tonien's Casoratian identity (proof of Theorem 6), with the initial
determinant left arbitrary and the index denominator cleared. -/
theorem casoratian {R : Type*} [CommRing R] (u : ℕ → R)
    (hu : ∀ n : ℕ, ((n : R) + 2)^2 * u (n + 2) =
      (7 * (n : R)^2 + 21 * n + 16) * u (n + 1) + 8 * ((n : R) + 1)^2 * u n) (n : ℕ) :
    ((n : R) + 1)^2 * ((ordinary 3 n : R) * u (n + 1) - (ordinary 3 (n + 1) : R) * u n) =
      (-8 : R)^n * (u 1 - 2 * u 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hf := congrArg (Int.castRingHom R) (ordinary_three_step n)
    simp only [map_mul, map_add, map_pow, map_natCast, map_ofNat, map_one] at hf
    push_cast
    rw [pow_succ]
    linear_combination (ordinary 3 (n + 1) : R) * hu n - u (n + 1) * hf - 8 * ih

/-- Integrality forces every odd prime to divide the initial discrepancy. -/
private theorem initial_discrepancy_zero (u : ℕ → ℤ)
    (hu : ∀ n : ℕ, ((n : ℤ) + 2)^2 * u (n + 2) =
      (7 * (n : ℤ)^2 + 21 * n + 16) * u (n + 1) + 8 * ((n : ℤ) + 1)^2 * u n) :
    u 1 - 2 * u 0 = 0 := by
  let b := u 1 - 2 * u 0
  change b = 0
  by_contra hb
  obtain ⟨p, hlarge, hp⟩ := Nat.exists_infinite_primes (b.natAbs + 9)
  have hpos : 0 < p := hp.pos
  have hexact : (((p - 1 : ℕ) : ℤ) + 1) = p := by
    exact_mod_cast Nat.sub_add_cancel hpos
  have h := casoratian u hu (p - 1)
  rw [hexact] at h
  have hd : (p : ℤ) ∣ (-8 : ℤ)^(p - 1) * b := by
    change (p : ℤ) ∣ (-8 : ℤ)^(p - 1) * (u 1 - 2 * u 0)
    rw [← h, pow_two, mul_assoc]
    exact dvd_mul_right _ _
  rw [Int.ofNat_dvd_left, Int.natAbs_mul, Int.natAbs_pow] at hd
  rcases hp.dvd_mul.mp hd with h8 | hb'
  · have h8' : p ∣ 8 := hp.dvd_of_dvd_pow h8
    have := Nat.le_of_dvd (by decide : 0 < 8) h8'
    omega
  · have := Nat.le_of_dvd (Int.natAbs_pos.mpr hb) hb'
    omega

/-- An integer sequence satisfies Franel's recurrence from the first
admissible index precisely when it is an integral multiple of the binomial
sum of cubes. -/
theorem integer_solutions_iff (u : ℕ → ℤ) :
    (∀ n : ℕ, ((n:ℤ)+2)^2*u (n+2) = (7*(n:ℤ)^2+21*n+16)*u (n+1) + 8*((n:ℤ)+1)^2*u n) ↔
      ∃ c : ℤ, ∀ n, u n = c * (ordinary 3 n : ℤ) := by
  constructor
  · intro h
    have hb := sub_eq_zero.mp (initial_discrepancy_zero u h)
    refine ⟨u 0, fun n ↦ ?_⟩
    induction n using Nat.twoStepInduction with
    | zero => simp
    | one => simpa [mul_comm] using hb
    | more n h₀ h₁ =>
      apply mul_left_cancel₀ (by positivity : ((n : ℤ) + 2)^2 ≠ 0)
      rw [h n, h₀, h₁]
      linear_combination -(u 0) * ordinary_three_step n
  · rintro ⟨c,h⟩ n
    simp only [h]
    linear_combination c * ordinary_three_step n

end

end BinomialPowerSums.Franel
