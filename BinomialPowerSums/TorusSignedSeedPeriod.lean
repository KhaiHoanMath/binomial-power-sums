import BinomialPowerSums.TorusSeedPeriod

/-! # The alternating seed on its literal polar complement

The numerator is one and the denominator is `1+z(U-W)^2`. There are no
interval coordinates. The proof integrates the convergent geometric
series of the actual signed torus symbol in the original parameter.
-/
namespace BinomialPowerSums.TorusSeedPeriod
open PowerSeries Filter Finset MeasureTheory TorusSymbol HarmonicPeriods
open SignedBlockCoordinates RelativeTopDeRham RelativePeriodAlgebra PeriodSubquotient
open scoped Topology LaurentSeries RatFunc HahnSeries
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] rationalParameter
local notation "e₀" => (0 : (Bool × ℕ) →₀ ℕ)

/-- The literal signed polar denominator in the original generating variable. -/
def alternatingDenominator (e : (Bool × ℕ) →₀ ℕ) : BlockPolynomial e :=
  1+Polynomial.X*Polynomial.C
    ((MvPolynomial.X (.inr false)-MvPolynomial.X (.inr true))^2)

@[simp] theorem alternatingDenominator_value (d : ℕ) (z : ℂ)
    (x : RationalBlockPoint d e₀) :
    evaluateOnChain d e₀ (alternatingDenominator e₀) z x =
      1+z*(torusProduct x.1-starRingEnd ℂ (torusProduct x.1))^2 := by
  simp [evaluateOnChain,alternatingDenominator,signedEval,Polynomial.eval₂_pow]

def signedSymbol (d : ℕ) (x : Fin d → UnitAddCircle) : ℂ :=
  -(torusProduct x-starRingEnd ℂ (torusProduct x))^2

@[fun_prop] theorem signedSymbol_continuous (d : ℕ) : Continuous (signedSymbol d) := by
  unfold signedSymbol
  fun_prop

theorem signedSymbol_eq (d : ℕ) (x : Fin d → UnitAddCircle) :
    signedSymbol d x = TorusSymbol.alternatingSymbol (circleCoord ∘ x) := by
  rw [TorusSymbol.alternating_symbol_real]
  unfold signedSymbol
  rw [Complex.sub_conj,mul_pow,Complex.I_sq,mul_neg_one,neg_neg,Complex.ofReal_pow]

theorem signedSymbol_bound (d : ℕ) (x : Fin d → UnitAddCircle) :
    ‖signedSymbol d x‖ ≤ ((2:ℝ)^(d+1))^2 := by
  have ht : ‖torusProduct x‖ ≤ (2:ℝ)^d := by simpa using norm_torusProduct_le x
  have hd : ‖torusProduct x-starRingEnd ℂ (torusProduct x)‖ ≤ 2*‖torusProduct x‖ := by
    simpa only [Complex.norm_conj,two_mul] using norm_sub_le (torusProduct x)
      (starRingEnd ℂ (torusProduct x))
  calc
    ‖signedSymbol d x‖ = ‖torusProduct x-starRingEnd ℂ (torusProduct x)‖^2 := by
      simp only [signedSymbol,norm_neg,norm_pow]
    _ ≤ (2*‖torusProduct x‖)^2 := by gcongr
    _ ≤ (2*(2:ℝ)^d)^2 := by gcongr
    _ = ((2:ℝ)^(d+1))^2 := by rw [pow_succ]; ring

theorem alternating_regular (d : ℕ) (z : ℂ)
    (hz : ((2:ℝ)^(d+1))^2*‖z‖<1) (x : RationalBlockPoint d e₀) :
    evaluateOnChain d e₀ (alternatingDenominator e₀) z x≠0 := by
  rw [alternatingDenominator_value]
  have hb : ‖z*(torusProduct x.1-starRingEnd ℂ (torusProduct x.1))^2‖<1 := by
    have h := (mul_le_mul_of_nonneg_right (signedSymbol_bound d x.1) (norm_nonneg z)).trans_lt hz
    simpa only [signedSymbol,norm_neg,norm_mul,norm_pow,mul_comm] using h
  intro he
  have hneg : z*(torusProduct x.1-starRingEnd ℂ (torusProduct x.1))^2 = -1 := by
    linear_combination he
  rw [hneg,norm_neg,norm_one] at hb
  exact lt_irrefl _ hb

instance empty_blockMeasure_probability : IsProbabilityMeasure (blockMeasure e₀) := by
  let (i : Block e₀) : IsProbabilityMeasure (volume.restrict (cube (i.1.val.2+1))) :=
    isEmptyElim i
  unfold blockMeasure
  infer_instance

theorem signedSymbol_integral (d n : ℕ) :
    (∫ x : RationalBlockPoint d e₀, signedSymbol d x.1^n
      ∂(torusHaar (Fin d)).prod (blockMeasure e₀)) = (alternating (d+1) n : ℂ) := by
  simp_rw [signedSymbol_eq]
  rw [integral_fun_fst (fun x : Fin d → UnitAddCircle =>
    TorusSymbol.alternatingSymbol (circleCoord ∘ x)^n)]
  simpa using alternating_torus_moment (ι := Fin d) n

/-- The geometric series of the literal signed symbol gives the alternating
seed in its own parameter, on one torus and with no cube coordinates. -/
theorem alternating_hasSum (d : ℕ) (z : ℂ)
    (hz : ((2:ℝ)^(d+1))^2*‖z‖<1) :
    HasSum (fun n : ℕ => ((alternating (d+1) n : ℚ) : ℂ)*z^n)
      (blockIntegral d (1 : BlockPolynomial e₀) (alternatingDenominator e₀) z) := by
  let μ := (torusHaar (Fin d)).prod (blockMeasure e₀)
  let R := ((2:ℝ)^(d+1))^2*‖z‖
  let F (n : ℕ) (x : RationalBlockPoint d e₀) := (signedSymbol d x.1*z)^n
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hb (n : ℕ) (x : RationalBlockPoint d e₀) : ‖F n x‖ ≤ R^n := by
    dsimp [F,R]
    rw [norm_pow,norm_mul]
    gcongr
    exact signedSymbol_bound d x.1
  have H (n : ℕ) : Integrable (F n) μ :=
    Integrable.of_bound (show Continuous (F n) by dsimp [F]; fun_prop).aestronglyMeasurable
      (R^n) (Filter.Eventually.of_forall (hb n))
  have hs : Summable (fun n : ℕ => R^n) :=
    summable_geometric_of_norm_lt_one (by simpa only [Real.norm_of_nonneg hR] using hz)
  have hS : Summable (fun n => ∫ x, ‖F n x‖ ∂μ) := by
    apply Summable.of_nonneg_of_le (fun n => integral_nonneg (fun _ => norm_nonneg _)) _
      (hs.mul_left (μ.real Set.univ))
    intro n
    simpa only [integral_const,smul_eq_mul] using
      integral_mono_ae (H n).norm (integrable_const (R^n)) (Filter.Eventually.of_forall (hb n))
  have hi (n : ℕ) : (∫ x, F n x ∂μ) = ((alternating (d+1) n : ℚ) : ℂ)*z^n := by
    simp only [F,mul_pow]
    rw [integral_mul_const]
    change (∫ x : RationalBlockPoint d e₀, signedSymbol d x.1^n
      ∂(torusHaar (Fin d)).prod (blockMeasure e₀))*z^n = _
    rw [signedSymbol_integral]
    simp
  have he : (∫ x, ∑' n : ℕ, F n x ∂μ) =
      blockIntegral d (1 : BlockPolynomial e₀) (alternatingDenominator e₀) z := by
    unfold blockIntegral
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro x
    have hxle : ‖signedSymbol d x.1*z‖ ≤ ((2:ℝ)^(d+1))^2*‖z‖ := by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (signedSymbol_bound d x.1) (norm_nonneg z)
    have hx : ‖signedSymbol d x.1*z‖<1 := hxle.trans_lt hz
    change (∑' n : ℕ, (signedSymbol d x.1*z)^n) = _
    rw [(hasSum_geometric_of_norm_lt_one hx).tsum_eq]
    simp [evaluateOnChain,signedSymbol,alternatingDenominator,signedEval,
      sub_neg_eq_add,one_div,mul_comm,Polynomial.eval₂_pow]
  rw [← he]
  exact (hasSum_integral_of_summable_integral_norm H hS).congr_fun (fun n => (hi n).symm)

private theorem alternating_periods (d : ℕ) :
    HasOriginalVariablePeriodsOn d (fun _ : Fin 1 => (1 : ℚ))
      (fun n => (alternating (d+1) n : ℚ)) (((2:ℝ)^(d+1))^2) := by
  refine ⟨fun _ => 1,fun _ _ => 1,fun _ e => alternatingDenominator e,0,?_,?_⟩
  · intro j e he
    have he' : e=0 := by simpa using he
    subst e
    simp
  · intro z hz
    constructor
    · intro j e he x _
      have he' : e=0 := by simpa using he
      subst e
      exact alternating_regular d z hz x
    · simpa [blockIntegral] using alternating_hasSum d z hz

private theorem alternating_jetMap (d : ℕ) :
    representativeJetMap (fun n => (alternating (d+1) n : ℚ)) 0 =
      periodJetMap d (1 : BlockPolynomial e₀) (alternatingDenominator e₀) 0 := by
  have hn : {z : ℂ | ((2:ℝ)^(d+1))^2*‖z‖<1} ∈ 𝓝 (0 : ℂ) :=
    (isOpen_lt (continuous_const.mul continuous_norm) continuous_const).mem_nhds (by simp)
  have he : representativeSeries (fun n => (alternating (d+1) n : ℚ)) =ᶠ[𝓝 (0 : ℂ)]
      blockIntegral d (1 : BlockPolynomial e₀) (alternatingDenominator e₀) := by
    filter_upwards [hn] with z hz
    exact (alternating_hasSum d z hz).tsum_eq
  apply Finsupp.lhom_ext
  intro n c
  simp only [representativeJetMap,periodJetMap,jetMap,Finsupp.linearCombination_single]
  exact congrArg (c • ·) (Germ.coe_eq.mpr
    ((he.iteratedDeriv n).filter_mono nhdsWithin_le_nhds))

/-- Relations on the actual signed one-block volume class annihilate the
formal alternating seed, including rational operators with a pole at zero. -/
theorem alternating_kernel (d : ℕ) :
    LinearMap.ker (classJetMap (rationalConnection (clearedPole d e₀ (alternatingDenominator e₀)))
      (signedTopClass d e₀ (1 : BlockPolynomial e₀) (alternatingDenominator e₀))) ≤
        LinearMap.ker (DifferentialBound.formalJetMap
          (PowerSeries.mk (fun n => (alternating (d+1) n : ℚ)))) := by
  rw [DifferentialBound.ker_formalJetMap_eq_representative (alternating_periods d),alternating_jetMap]
  exact block_deRham_kernel_le_period_kernel d e₀ 1 (alternatingDenominator e₀)
    (fun x _ => alternating_regular d 0 (by simp) x)

/-- The explicit signed polar class has a horizontal cyclic quotient onto
all derivatives of the actual alternating seed in the original parameter. -/
theorem alternating_laurent_quotient (d : ℕ) :
    HasLaurentJetQuotient (rationalConnection (clearedPole d e₀ (alternatingDenominator e₀)))
      (signedTopClass d e₀ (1 : BlockPolynomial e₀) (alternatingDenominator e₀))
      (PowerSeries.mk (fun n => (alternating (d+1) n : ℚ))) := by
  apply HasCyclicJetQuotient.toLaurent
  apply cyclic_quotient_of_class_relations
  · intro a ha
    rw [LinearMap.mem_ker,← formalJetMap_horizontal]
    rw [LinearMap.mem_ker] at ha
    rw [ha,map_zero]
  · exact alternating_kernel d

end
end BinomialPowerSums.TorusSeedPeriod
