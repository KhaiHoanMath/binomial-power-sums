import BinomialPowerSums.SignedComplete
import BinomialPowerSums.TorusMoments
import BinomialPowerSums.LucasFamilySeries

/-!
# Endpoint obstructions for the two logarithmic corrections

We use a common formal quotient criterion. Its analytic multiplier is a
product of normalized seed series, so it is nonzero on the positive
radius. For the ordinary rows the positive real boundary theorem applies
to this multiplier. For the alternating rows one shift of the numerator
gives the logarithmic moment obstruction.
-/

namespace BinomialPowerSums.CompleteMixed

open Filter Topology Finset FormalMultilinearSeries PowerSeries Coincident HarmonicRank
  HarmonicDigits SignedFreedom SignedFreedom.Digits Spectra
open LucasRelations (Normalized realValue realValue_mul)
open scoped PowerSeries NNReal ENNReal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

def toReal (q : ℚ⟦X⟧) := PowerSeries.map (Rat.castHom ℝ) q

variable {R x : ℝ} {A B : ℝ⟦X⟧} {r : ℕ}

private theorem inside (hR : 0 < R) (hf : Converges R A) (hx : R * ‖x‖ < 1) :
    LucasRelations.Converges A x ∧ AnalyticAt ℝ (realValue A) x := by
  let c := fun n ↦ coeff n A
  have h : ENNReal.ofNNReal ⟨R⁻¹, inv_nonneg.mpr hR.le⟩ ≤ (ofScalars ℝ c).radius := by
    apply le_radius_of_bound _ (mass R A)
    intro n
    rw [ofScalars_norm,Real.norm_eq_abs]
    calc
      _ ≤ (mass R A * R^n) * (R⁻¹)^n := mul_le_mul_of_nonneg_right (hf.bound hR n)
        (by positivity)
      _ = _ := by rw [mul_assoc,← mul_pow,mul_inv_cancel₀ hR.ne',one_pow,mul_one]
  have hm : x ∈ Metric.eball (0:ℝ) (ofScalars ℝ c).radius := by
    apply Metric.eball_subset_eball h
    rw [Metric.eball_coe,Metric.mem_ball,dist_zero_right]
    change ‖x‖ < R⁻¹
    rwa [inv_eq_one_div,lt_div_iff₀ hR,mul_comm]
  constructor
  · have hs : HasSum (fun n ↦ c n*x^n) ((ofScalars ℝ c).sum x) := by
      simpa only [ofScalars_apply_eq',smul_eq_mul] using (ofScalars ℝ c).hasSum hm
    exact hs.summable
  · have ha := (ofScalars ℝ c).analyticOnNhd x hm
    change AnalyticAt ℝ (ofScalarsSum c) x at ha
    change AnalyticAt ℝ (fun x ↦ ∑' n,c n*x^n) x
    simpa only [ofScalarsSum_eq_tsum,smul_eq_mul] using ha

private theorem hasReal {q : ℚ⟦X⟧} {y : ℝ} (h : RealEvaluation.HasValue x q y) :
    LucasRelations.Converges (toReal q) x ∧ realValue (toReal q) x = y := by
  have h' : HasSum (fun n ↦ coeff n (toReal q) * x^n) y := by
    simpa only [RealEvaluation.HasValue,toReal,coeff_map,Rat.coe_castHom] using h
  exact ⟨h'.summable,h'.tsum_eq⟩

theorem ordinary_obstruction (hr : 5 ≤ r) (hp : 0 < R) (hR : R < (2:ℝ)^r)
    (ha : Converges R A) (hb : Converges R B) (hn : Normalized A) (c : ℝ) (hc : c ≠ 0) :
    C c * A * toReal (HarmonicDigits.harmonic r) + B * toReal (seed r) ≠ 0 := by
  intro he
  let z := fun x : ℝ ↦ x / (2:ℝ)^r
  have hz : AnalyticAt ℝ z 1 := analyticAt_id.div_const
  have hsmall (x : ℝ) (h₀ : 0 < x) (h₁ : x ≤ 1) : R * ‖z x‖ < 1 := by
    have hu : 0 < z x := div_pos h₀ (by positivity)
    rw [Real.norm_eq_abs,abs_of_pos hu]
    unfold z
    rw [← mul_div_assoc,div_lt_one (by positivity : 0 < (2:ℝ)^r)]
    exact (mul_le_of_le_one_right hp.le h₁).trans_lt hR
  have hne (x : ℝ) (h₀ : 0 < x) (h₁ : x ≤ 1) : realValue A (z x) ≠ 0 :=
    ne_of_gt (zero_lt_one.trans_le (hn.value_ge (div_nonneg h₀.le (by positivity))
      (inside hp ha (hsmall x h₀ h₁)).1))
  have hr' : (r:ℝ) ≠ 0 := by exact_mod_cast (show r ≠ 0 by omega)
  apply OrdinaryPrescribedComplete.boundary_nonextension r hr
  refine ⟨fun x ↦ -realValue B (z x) / (c * realValue A (z x) * r),?_,?_⟩
  · have hA := (inside hp ha (hsmall 1 zero_lt_one le_rfl)).2.comp hz
    have hB := (inside hp hb (hsmall 1 zero_lt_one le_rfl)).2.comp hz
    exact hB.neg.div ((analyticAt_const.mul hA).mul analyticAt_const)
      (mul_ne_zero (mul_ne_zero hc (hne 1 zero_lt_one le_rfl)) hr')
  filter_upwards [self_mem_nhdsWithin,
    (eventually_gt_nhds (show (0:ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds]
    with x hx1 hx0
  have hx1' : x < 1 := hx1
  have hA := (inside hp ha (hsmall x hx0 hx1'.le)).1
  have hB := (inside hp hb (hsmall x hx0 hx1'.le)).1
  have hs := scaled_interior (le_refl r) hx0.le hx1'
  obtain ⟨hD,hvD⟩ := hasReal (seed_hasValue r r (by omega) hs)
  obtain ⟨hN,hvN⟩ := hasReal (harmonic_hasValue r r (by omega) hs)
  have hC : HasSum (fun n ↦ coeff n (C c) * (z x)^n) c := by
    simpa using LucasRelations.polynomial_sum (Polynomial.C c) (z x)
  have hCA := realValue_mul hC.summable hA
  have h1 := realValue_mul (G:=toReal (HarmonicDigits.harmonic r))
    (LucasRelations.Converges.mul hC.summable hA) hN
  have h2 := realValue_mul hB hD
  rw [eq_neg_of_add_eq_zero_left he] at h1
  rw [show realValue (-(B * toReal (seed r))) (z x) =
      -realValue (B * toReal (seed r)) (z x) by simp [realValue,tsum_neg],
    hCA, h2, show realValue (C c) (z x) = c from hC.tsum_eq] at h1
  dsimp only [z] at h1
  rw [hvN,hvD] at h1
  change rawValue r r x = -realValue B (z x) / (c * realValue A (z x) * r) * seedValue r r x
  rw [div_mul_eq_mul_div,eq_div_iff (mul_ne_zero (mul_ne_zero hc (hne x hx0 hx1'.le)) hr')]
  dsimp only [z]
  linear_combination -h1

private theorem shift_converges (hR : 0 < R) (hb : Converges R B) :
    Converges R (mk (fun n ↦ coeff (n+1) B)) := by
  have h := ((summable_nat_add_iff 1).mpr hb).mul_right R
  apply h.congr
  intro i
  rw [coeff_mk,pow_succ]
  field_simp

theorem log_eq (s : ℕ) : toReal (logSeries s) = X * logRow s := by
  have he : logSeries s = X * logShift s := by
    ext n
    cases n with
    | zero => simp [logSeries,evenH,Digits.harmonic]
    | succ n =>
      rw [← pow_one (X : ℚ⟦X⟧),coeff_X_pow_mul]
      simp only [logSeries,logShift,coeff_mk]
  rw [he,toReal,map_mul,map_X,logRow]

theorem signed_obstruction (hs : 3 ≤ r) (hp : 0 < R)
    (h₁ : alternatingValue (r+1) 1 < R) (h₀ : R < alternatingValue (r+1) 0)
    (ha : Converges R A) (hb : Converges R B) (hn : Normalized A) (c : ℝ) (hc : c ≠ 0) :
    C c * A * toReal (logSeries r) + B * evenSeries r ≠ 0 := by
  intro he
  rw [log_eq] at he
  have hB0 : constantCoeff B = 0 := by
    simpa using congrArg constantCoeff he
  let B' := mk fun n ↦ coeff (n+1) B
  have hB : B = X * B' := by
    ext n
    cases n with
    | zero => simp [hB0]
    | succ n => rw [← pow_one (X:ℝ⟦X⟧),coeff_X_pow_mul]; simp [B']
  apply log_ratio_obstruction hs h₁ h₀ ((Converges.const _ c).mul ha hp) (shift_converges hp hb)
    (by rw [map_mul,constantCoeff_C,←coeff_zero_eq_constantCoeff_apply,hn.first,mul_one]; exact hc)
  apply mul_left_cancel₀ (X_ne_zero (R:=ℝ))
  rw [mul_zero]
  rw [hB] at he
  change X * (C c * A * logRow r + B' * evenSeries r) = _
  linear_combination he

end
end BinomialPowerSums.CompleteMixed
