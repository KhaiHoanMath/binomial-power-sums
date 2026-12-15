import BinomialPowerSums.SeedMixtureOddBounds
import BinomialPowerSums.PrimeJetAnalyticField

/-!
# Radial estimates for odd ordinary seeds

The weighted series diverges logarithmically. The unweighted series
is bounded and at least one at every positive interior point. We
rescale the independent variable to use the same separating disk for
every exponent.
-/

namespace BinomialPowerSums.SeedMixture.OddSeeds

open Coincident.HarmonicRank PrimeJet Filter Topology
open scoped PowerSeries LaurentSeries
noncomputable section
set_option maxHeartbeats 550000

def val (r m : ℕ) (t : ℝ) : ℝ := ∑' n, weighted r m n * radius t ^ n

def euler (r m : ℕ) : ℂ⟦X⟧ :=
  PowerSeries.mk fun n => ((n:ℂ)+1)^m * (ordinary r n:ℂ)

def scale (r : ℕ) : ℂ := 28 / 2^r

def path (t : ℝ) : ℂ := (radius t:ℂ) / 28

private theorem value_of_summable {r m : ℕ} {t : ℝ}
    (hs : Summable (fun n => weighted r m n * radius t ^ n)) :
    Value (path t) (PowerSeries.rescale (scale r) (euler r m)) (val r m t : ℂ) := by
  have h := Complex.ofRealCLM.hasSum hs.hasSum
  unfold Value val
  convert! h using 1
  ext n
  change _ = ((weighted r m n * radius t ^ n : ℝ) : ℂ)
  simp only [PowerSeries.coeff_rescale,euler,PowerSeries.coeff_mk,path,scale,weighted,mass]
  push_cast
  rw [div_pow,div_pow]
  field_simp

private theorem interior : ∀ᶠ t in atTop, 1/2 < radius t ∧ radius t < 1 := by
  filter_upwards [radius_limit.eventually (lt_mem_nhds (by norm_num : (1:ℝ)/2 < 1))]
    with t ht
  exact ⟨ht,sub_lt_self _ (Real.exp_pos _)⟩

theorem denominator (r : ℕ) (hr : 5 ≤ r) :
    ∀ᶠ t in atTop, Value (path t) (PowerSeries.rescale (scale r) (euler r 0)) (val r 0 t:ℂ) ∧
      1 ≤ val r 0 t ∧ val r 0 t ≤ ∑' n, mass r n := by
  filter_upwards [interior] with t ht
  have hp : 0 < radius t := by linarith [ht.1]
  have hpos (n : ℕ) : 0 ≤ weighted r 0 n * radius t^n := by
    unfold weighted mass
    positivity
  have hle (n : ℕ) : weighted r 0 n * radius t^n ≤ mass r n := by
    simp only [weighted,pow_zero,one_mul]
    exact mul_le_of_le_one_right (by unfold mass; positivity) (pow_le_one₀ hp.le ht.2.le)
  have hsum : Summable (mass r) := seed_boundary_summable r hr
  have hs := hsum.of_nonneg_of_le hpos hle
  refine ⟨value_of_summable hs,?_,hs.tsum_le_tsum hle hsum⟩
  have h := hs.le_tsum 0 (fun n _ => hpos n)
  simpa only [val,weighted,mass,pow_zero,one_mul,mul_one,ordinary_zero,Nat.cast_one,div_one]
    using h

theorem numerator (m : ℕ) :
    ∀ᶠ t in atTop,
      Value (path t) (PowerSeries.rescale (scale (2*m+3)) (euler (2*m+3) m))
        (val (2*m+3) m t:ℂ) ∧
      (1/4:ℝ)^(m+1) * t ≤ val (2*m+3) m t ∧ val (2*m+3) m t ≤ 2^(m+2) * t := by
  filter_upwards [interior,eventually_gt_atTop 0] with t ht ht0
  have hp : 0 < radius t := by linarith [ht.1]
  have hl : |radius t| < 1 := by rw [abs_of_pos hp]; exact ht.2
  have hlog : HasSum (fun n : ℕ => radius t^(n+1) / ((n:ℝ)+1)) t := by
    simpa [radius] using Real.hasSum_pow_div_log_of_abs_lt_one hl
  have hmain : HasSum (fun n : ℕ => radius t^n / ((n:ℝ)+1)) (t / radius t) := by
    convert! hlog.mul_right (radius t)⁻¹ using 1
    ext n
    rw [pow_succ]
    field_simp
  have hpos (n : ℕ) : 0 ≤ weighted (2*m+3) m n * radius t^n := by
    unfold weighted mass
    positivity
  have hle (n : ℕ) : weighted (2*m+3) m n * radius t^n ≤
      2^(m+1) * (radius t^n / ((n:ℝ)+1)) := by
    exact (mul_le_mul_of_nonneg_right (weighted_bounds m n).2 (pow_pos hp n).le).trans_eq
      (by ring)
  have hs := (hmain.mul_left (2^(m+1))).summable.of_nonneg_of_le hpos hle
  refine ⟨value_of_summable hs,?_,?_⟩
  · refine le_trans (mul_le_mul_of_nonneg_left
      (le_div_self ht0.le hp ht.2.le) (by positivity : (0:ℝ) ≤ (1/4)^(m+1))) ?_
    apply hasSum_le _ (hmain.mul_left ((1/4:ℝ)^(m+1))) hs.hasSum
    intro n
    exact le_trans (le_of_eq (by ring))
      (mul_le_mul_of_nonneg_right (weighted_bounds m n).1 (pow_pos hp n).le)
  · refine (hasSum_le hle hs.hasSum (hmain.mul_left (2^(m+1)))).trans ?_
    have h : t/radius t ≤ 2*t := by
      rw [div_le_iff₀ hp]
      nlinarith [ht.1]
    exact (mul_le_mul_of_nonneg_left h (by positivity : (0:ℝ) ≤ 2^(m+1))).trans_eq
      (by rw [pow_succ _ (m+1)]; ring)

theorem numerator_limit (m : ℕ) : Tendsto (val (2*m+3) m) atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [numerator m,eventually_ge_atTop (b / (1/4:ℝ)^(m+1))] with t h ht
  rw [div_le_iff₀ (by positivity),mul_comm] at ht
  exact ht.trans h.2.1

end
end BinomialPowerSums.SeedMixture.OddSeeds
