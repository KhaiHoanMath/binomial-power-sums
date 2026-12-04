import BinomialPowerSums.SecondaryFranel
import BinomialPowerSums.FirstApery
import BinomialPowerSums.PiSquare
import BinomialPowerSums.OrdinaryGrowth
import BinomialPowerSums.BoundedDenominators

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

/-- An integer sequence satisfies Franel's recurrence from the first
admissible index precisely when it is an integral multiple of the binomial
sum of cubes. -/
theorem integer_solutions_iff (u : ℕ → ℤ) :
    (∀ n : ℕ, ((n:ℤ)+2)^2*u (n+2) = (7*(n:ℤ)^2+21*n+16)*u (n+1) + 8*((n:ℤ)+1)^2*u n) ↔
      ∃ c : ℤ, ∀ n, u n = c * (ordinary 3 n : ℤ) := by
  constructor
  · intro h
    let v : ℕ → ℚ := fun n => u n
    have hv (n : ℕ) : ((n:ℚ)+2)^2*v (n+2) =
        (7*(n:ℚ)^2+21*n+16)*v (n+1) + 8*((n:ℚ)+1)^2*v n := by
      dsimp [v]; exact_mod_cast h n
    let b := v 1-2*v 0
    have hform (n : ℕ) : v n = v 0*(ordinary 3 n : ℚ) + b*secondary n := solution_formula v hv n
    have hb : b = 0 := by
      by_contra hne
      have hc : coordinates (v 0) b 1 ≠ 0 := by simp [coordinates, hne]
      have hh := (ordinary_bounded_denominators_iff 3 1 (by decide)
        (coordinates (v 0) b) hc v (N := 0) (fun n _ => by rw [coordinates_eq, hform n])).1
      exact (by decide : (1:ℕ) ≠ 0) (hh.mp ⟨1, fun n => by simp [v]⟩)
    refine ⟨u 0,fun n => ?_⟩
    have hh := hform n
    rw [hb,zero_mul,add_zero] at hh
    dsimp [v] at hh
    exact_mod_cast hh
  · rintro ⟨c,h⟩ n
    simp only [h]
    linear_combination c * ordinary_three_step n

end

end BinomialPowerSums.Franel
