import BinomialPowerSums.CoincidentHarmonicLimit
import BinomialPowerSums.CoincidentRealEvaluation
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Data.Nat.Choose.Bounds

/-! # Actual harmonic values and analyticity at smaller seed radii

The variable is scaled by the radius of exponent `R`. At `x=1`, every
smaller positive exponent gives an analytic quotient with positive seed
denominator. No assertion about complex zeros of a seed is used.
-/
namespace BinomialPowerSums.Coincident.HarmonicRank
open Filter Topology Finset FormalMultilinearSeries PowerSeries RealEvaluation
open scoped PowerSeries NNReal ENNReal
noncomputable section
set_option backward.isDefEq.respectTransparency false

private theorem scalar_radius_bound (c : ℕ → ℝ) {B C : ℝ} (hB : 0 < B)
    (h : ∀ n, ‖c n‖ ≤ C*B^n) :
    ENNReal.ofNNReal ⟨B⁻¹,inv_nonneg.mpr hB.le⟩ ≤ (ofScalars ℝ c).radius := by
  apply le_radius_of_bound _ C
  intro n
  rw [ofScalars_norm]
  calc
    ‖c n‖*(B⁻¹)^n ≤ (C*B^n)*(B⁻¹)^n :=
      mul_le_mul_of_nonneg_right (h n) (pow_nonneg (inv_nonneg.mpr hB.le) _)
    _ = C := by rw [mul_assoc,← mul_pow,mul_inv_cancel₀ hB.ne',one_pow,mul_one]

private theorem scalar_mem_radius (c : ℕ → ℝ) {B C x : ℝ} (hB : 0 < B)
    (h : ∀ n, ‖c n‖ ≤ C*B^n) (hx : B*‖x‖ < 1) :
    x ∈ Metric.eball (0:ℝ) (ofScalars ℝ c).radius := by
  apply Metric.eball_subset_eball (scalar_radius_bound c hB h)
  rw [Metric.eball_coe,Metric.mem_ball,dist_zero_right]
  change ‖x‖ < B⁻¹
  rw [inv_eq_one_div,lt_div_iff₀ hB]
  simpa [mul_comm] using hx

private theorem scalar_analytic (c : ℕ → ℝ) {B C x : ℝ} (hB : 0 < B)
    (h : ∀ n, ‖c n‖ ≤ C*B^n) (hx : B*‖x‖ < 1) :
    AnalyticAt ℝ (fun x ↦ ∑' n,c n*x^n) x := by
  have hA := (ofScalars ℝ c).analyticOnNhd x (scalar_mem_radius c hB h hx)
  change AnalyticAt ℝ (ofScalarsSum c) x at hA
  simpa only [ofScalarsSum_eq_tsum,smul_eq_mul] using hA

private theorem scalar_hasSum (c : ℕ → ℝ) {B C x : ℝ} (hB : 0 < B)
    (h : ∀ n, ‖c n‖ ≤ C*B^n) (hx : B*‖x‖ < 1) :
    HasSum (fun n ↦ c n*x^n) (∑' n,c n*x^n) := by
  have hS := (ofScalars ℝ c).hasSum (scalar_mem_radius c hB h hx)
  have hS' : HasSum (fun n ↦ c n*x^n) ((ofScalars ℝ c).sum x) := by
    simpa only [ofScalars_apply_eq',smul_eq_mul] using hS
  exact hS'.summable.hasSum

def seedValue (r R : ℕ) (x : ℝ) : ℝ :=
  ∑' n,(ordinary r n:ℝ)/((2:ℝ)^R)^n*x^n

def rawValue (r R : ℕ) (x : ℝ) : ℝ :=
  ∑' n,(raw r n:ℝ)/((2:ℝ)^R)^n*x^n

def harmonicValue (r R : ℕ) (x : ℝ) : ℝ :=
  (r:ℝ)*rawValue r R x/seedValue r R x

private theorem ordinary_exponential_bound {r : ℕ} (hr : 0 < r) (n : ℕ) :
    ordinary r n ≤ (2^r)^n := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  calc
    _ ≤ ∑ k ∈ range (n+1),(2^n)^s*n.choose k := by
      apply sum_le_sum
      intro k _
      rw [pow_succ]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.choose_le_two_pow n k) s)
    _ = (2^n)^(s+1) := by rw [← mul_sum,Nat.sum_range_choose,pow_succ]
    _ = _ := by rw [← pow_mul,← pow_mul,Nat.mul_comm]

private theorem seed_coefficient_bound (r R n : ℕ) (hr : 1 ≤ r) :
    ‖(ordinary r n:ℝ)/((2:ℝ)^R)^n‖ ≤ ((2:ℝ)^r/2^R)^n := by
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity),div_pow]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have h := ordinary_exponential_bound (show 0 < r by omega) n
  exact_mod_cast h

private theorem raw_coefficient_bound (r R n : ℕ) (hr : 1 ≤ r) :
    ‖(raw r n:ℝ)/((2:ℝ)^R)^n‖ ≤ Real.log 2*((2:ℝ)^r/2^R)^n := by
  rw [Real.norm_eq_abs,abs_of_nonneg (by
    exact div_nonneg (by exact_mod_cast raw_nonneg r n) (by positivity))]
  have h := (div_lt_iff₀ (show (0:ℝ) < ordinary r n by exact_mod_cast ordinary_pos r n)).mp
    (raw_mean_lt_log_two r n hr)
  calc
    (raw r n:ℝ)/((2:ℝ)^R)^n ≤
        Real.log 2*((ordinary r n:ℝ)/((2:ℝ)^R)^n) := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right h.le (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_left (by
      simpa only [Real.norm_eq_abs,abs_of_nonneg (by positivity :
        (0:ℝ) ≤ (ordinary r n:ℝ)/((2:ℝ)^R)^n)] using seed_coefficient_bound r R n hr)
      (Real.log_nonneg (by norm_num))

theorem seedValue_hasSum (r R : ℕ) (hr : 1 ≤ r) {x : ℝ}
    (hx : ((2:ℝ)^r/2^R)*‖x‖ < 1) :
    HasSum (fun n ↦ (ordinary r n:ℝ)/((2:ℝ)^R)^n*x^n) (seedValue r R x) := by
  apply scalar_hasSum (fun n ↦ (ordinary r n:ℝ)/((2:ℝ)^R)^n)
    (B := (2:ℝ)^r/2^R) (C := 1) (by positivity)
  · intro n
    simpa only [one_mul] using seed_coefficient_bound r R n hr
  · exact hx

theorem rawValue_hasSum (r R : ℕ) (hr : 1 ≤ r) {x : ℝ}
    (hx : ((2:ℝ)^r/2^R)*‖x‖ < 1) :
    HasSum (fun n ↦ (raw r n:ℝ)/((2:ℝ)^R)^n*x^n) (rawValue r R x) :=
  scalar_hasSum _ (by positivity) (fun n ↦ raw_coefficient_bound r R n hr) hx

theorem seedValue_analytic (r R : ℕ) (hr : 1 ≤ r) {x : ℝ}
    (hx : ((2:ℝ)^r/2^R)*‖x‖ < 1) : AnalyticAt ℝ (seedValue r R) x := by
  apply scalar_analytic (fun n ↦ (ordinary r n:ℝ)/((2:ℝ)^R)^n)
    (B := (2:ℝ)^r/2^R) (C := 1) (by positivity)
  · intro n
    simpa only [one_mul] using seed_coefficient_bound r R n hr
  · exact hx

theorem rawValue_analytic (r R : ℕ) (hr : 1 ≤ r) {x : ℝ}
    (hx : ((2:ℝ)^r/2^R)*‖x‖ < 1) : AnalyticAt ℝ (rawValue r R) x :=
  scalar_analytic _ (by positivity) (fun n ↦ raw_coefficient_bound r R n hr) hx

theorem seedValue_ge_one (r R : ℕ) (hr : 1 ≤ r) {x : ℝ} (hx0 : 0 ≤ x)
    (hx : ((2:ℝ)^r/2^R)*‖x‖ < 1) : 1 ≤ seedValue r R x := by
  have h := (seedValue_hasSum r R hr hx).summable.le_tsum 0
    (fun n _ ↦ by positivity)
  simpa only [seedValue,ordinary_zero,Nat.cast_one,pow_zero,div_one,mul_one] using h

theorem harmonicValue_analytic (r R : ℕ) (hr : 1 ≤ r) {x : ℝ} (hx0 : 0 ≤ x)
    (hx : ((2:ℝ)^r/2^R)*‖x‖ < 1) : AnalyticAt ℝ (harmonicValue r R) x := by
  exact ((analyticAt_const).mul (rawValue_analytic r R hr hx)).div
    (seedValue_analytic r R hr hx) (ne_of_gt (lt_of_lt_of_le (by norm_num)
      (seedValue_ge_one r R hr hx0 hx)))

/-- At the larger exponent's positive boundary, every smaller positive
exponent has an analytic, finite harmonic quotient. -/
theorem smaller_harmonic_analytic (r R : ℕ) (hr : 1 ≤ r) (hrR : r < R) :
    AnalyticAt ℝ (harmonicValue r R) 1 := by
  apply harmonicValue_analytic r R hr (by norm_num)
  rw [norm_one,mul_one,div_lt_one (by positivity : (0:ℝ) < 2^R)]
  exact pow_lt_pow_right₀ (by norm_num) hrR

theorem seed_hasValue (r R : ℕ) (hr : 1 ≤ r) {x : ℝ}
    (hx : ((2:ℝ)^r/2^R)*‖x‖ < 1) :
    HasValue (x/2^R) (HarmonicDigits.seed r) (seedValue r R x) := by
  unfold HasValue
  apply (seedValue_hasSum r R hr hx).congr_fun
  intro n
  simp only [HarmonicDigits.coeff_seed,Rat.cast_natCast,div_pow]
  ring

theorem harmonic_hasValue (r R : ℕ) (hr : 1 ≤ r) {x : ℝ}
    (hx : ((2:ℝ)^r/2^R)*‖x‖ < 1) :
    HasValue (x/2^R) (HarmonicDigits.harmonic r) ((r:ℝ)*rawValue r R x) := by
  unfold HasValue
  rw [harmonic_eq]
  apply ((rawValue_hasSum r R hr hx).mul_left (r:ℝ)).congr_fun
  intro n
  rw [coeff_C_mul,coeff_mk,Rat.cast_mul,Rat.cast_natCast,div_pow]
  ring

end
end BinomialPowerSums.Coincident.HarmonicRank
