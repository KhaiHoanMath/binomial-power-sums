import BinomialPowerSums.CoincidentHarmonicLimit
import BinomialPowerSums.CoincidentBoundaryHarmonic
import BinomialPowerSums.PowerSeriesBoundaryQuotient

/-! # Nonextension of the actual ordinary harmonic quotient

The coefficient ratio tends to `log 2`, whereas the convergent boundary
values have a strictly smaller ratio. A sufficiently high derivative of
the positive seed diverges at that boundary. The general quotient
obstruction therefore applies to every actual ordinary exponent at least
five, with no choice of a subsequence of exponents.
-/

namespace BinomialPowerSums.Coincident.HarmonicRank
open Filter Topology Finset
open PositiveSeriesBoundary ScalarSeriesDerivatives PowerSeriesBoundaryQuotient
noncomputable section

theorem seed_derivative_boundary_lower (r n : ℕ) :
    (1/((r:ℝ)+1))^r ≤ coefficients
      (fun n ↦ (ordinary r n:ℝ)/((2:ℝ)^r)^n) r n := by
  have hD : ((n:ℝ)+1)^r ≤ ((n+r).descFactorial r:ℝ) := by
    have h := Nat.pow_sub_le_descFactorial (n+r) r
    rw [show n+r+1-r=n+1 by omega] at h
    exact_mod_cast h
  have hB : 1/((r:ℝ)+1) ≤ ((n:ℝ)+1)/((n:ℝ)+r+1) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith [Nat.cast_nonneg (α := ℝ) n,Nat.cast_nonneg (α := ℝ) r]
  have hS : 1/((n:ℝ)+r+1)^r ≤
      (ordinary r (n+r):ℝ)/((2:ℝ)^r)^(n+r) := by
    simpa only [Nat.cast_add] using seed_boundary_lower r (n+r)
  calc
    (1/((r:ℝ)+1))^r ≤ (((n:ℝ)+1)/((n:ℝ)+r+1))^r :=
      pow_le_pow_left₀ (by positivity) hB r
    _ = ((n:ℝ)+1)^r*(1/((n:ℝ)+r+1)^r) := by rw [div_pow]; ring
    _ ≤ ((n+r).descFactorial r:ℝ)*
        ((ordinary r (n+r):ℝ)/((2:ℝ)^r)^(n+r)) :=
      mul_le_mul hD hS (by positivity) (Nat.cast_nonneg _)
    _ = _ := rfl

theorem seed_derivative_boundary_not_summable (r : ℕ) :
    ¬Summable (coefficients (fun n ↦ (ordinary r n:ℝ)/((2:ℝ)^r)^n) r) := by
  intro hs
  have h : Summable (fun _n : ℕ ↦ (1/((r:ℝ)+1))^r) :=
    hs.of_nonneg_of_le (fun _ ↦ by positivity) (seed_derivative_boundary_lower r)
  have hp : (0:ℝ) < (1/((r:ℝ)+1))^r := by positivity
  simp only [summable_const_iff] at h
  exact hp.ne' h

/-- No function analytic at the actual positive boundary can multiply the
ordinary seed into its harmonic numerator on a left neighborhood. -/
theorem no_analytic_boundary_factor (r : ℕ) (hr : 5 ≤ r) :
    ¬∃ q : ℝ → ℝ,AnalyticAt ℝ q 1 ∧
      (fun x ↦ ∑' n,(raw r n:ℝ)/((2:ℝ)^r)^n*x^n) =ᶠ[𝓝[<] 1]
      (fun x ↦ q x*(∑' n,(ordinary r n:ℝ)/((2:ℝ)^r)^n*x^n)) := by
  let a (n : ℕ) : ℝ := (ordinary r n:ℝ)/((2:ℝ)^r)^n
  let b (n : ℕ) : ℝ := (raw r n:ℝ)/((2:ℝ)^r)^n
  have ha (n : ℕ) : 0 < a n := by
    exact div_pos (by exact_mod_cast ordinary_pos r n) (by positivity)
  have hba (n : ℕ) : |a n| ≤ 4 := by
    rw [abs_of_pos (ha n)]
    exact (seed_boundary_bound r n hr).trans
      (div_le_self (by norm_num) (one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])))
  have hb (n : ℕ) : 0 ≤ b n :=
    div_nonneg (by exact_mod_cast raw_nonneg r n) (by positivity)
  have hbb (n : ℕ) : |b n| ≤ Real.log 2*4 := by
    rw [abs_of_nonneg (hb n)]
    have hle : a n ≤ 4 := by simpa only [abs_of_pos (ha n)] using hba n
    exact (harmonic_boundary_term_lt r n (by omega)).le.trans
      (mul_le_mul_of_nonneg_left hle (Real.log_nonneg (by norm_num)))
  have hlim : Tendsto (fun n ↦ b n/a n) atTop (𝓝 (Real.log 2)) := by
    simpa only [a,b,div_div_div_cancel_right₀ (by positivity :
      ((2:ℝ)^r)^_ ≠ 0)] using raw_mean_limit r (by omega)
  have hgap : (∑' n,b n) ≠ Real.log 2*(∑' n,a n) := by
    have hp : 0 < ∑' n,a n :=
      lt_of_lt_of_le (by norm_num) (seed_boundary_sum_ge_one r hr)
    exact ((div_lt_iff₀ hp).mp (harmonic_boundary_ratio_lt_log_two r hr)).ne
  exact no_analytic_factor ha hba hbb (seed_boundary_summable r hr)
    (harmonic_boundary_summable r hr) ⟨r,seed_derivative_boundary_not_summable r⟩
    hlim hgap

end
end BinomialPowerSums.Coincident.HarmonicRank
