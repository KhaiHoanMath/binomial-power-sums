import BinomialPowerSums.CanonicalLaurentPeriods

/-! # The seed as one literal torus period

The index-zero harmonic block has no interval coordinates. Its numerator
is one, and its ordinary denominator is exactly `1-z(U+W)`. The resulting
period class has a horizontal quotient onto the actual Laurent derivative
span of the ordinary seed, without a polynomial correction or extra blocks.
-/

namespace BinomialPowerSums.TorusSeedPeriod
open PowerSeries Filter Finset MeasureTheory TorusSymbol HarmonicPeriods
open SignedBlockCoordinates RelativeTopDeRham RelativePeriodAlgebra PeriodSubquotient
open scoped Topology LaurentSeries RatFunc HahnSeries
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] rationalParameter
local notation "K" => RatFunc ℚ
local notation "e₀" => (0 : (Bool × ℕ) →₀ ℕ)

instance empty_block : IsEmpty (Block e₀) :=
  ⟨fun i => Nat.not_lt_zero _ (show i.2.val<0 from i.2.isLt)⟩

@[simp] theorem empty_cube_card : Fintype.card (CubeIndex e₀)=0 :=
  Fintype.card_eq_zero

/-- The literal denominator of the ordinary seed, in the existing period coordinates. -/
def ordinaryDenominator (e : (Bool × ℕ) →₀ ℕ) : BlockPolynomial e :=
  1-Polynomial.X*Polynomial.C
    (MvPolynomial.X (.inr false)+MvPolynomial.X (.inr true))

@[simp] theorem ordinaryDenominator_value (d : ℕ) (z : ℂ) (x : RationalBlockPoint d e₀) :
    evaluateOnChain d e₀ (ordinaryDenominator e₀) z x =
      1-z*(torusProduct x.1+starRingEnd ℂ (torusProduct x.1)) := by
  simp [evaluateOnChain,ordinaryDenominator,signedEval]

theorem ordinary_regular (d : ℕ) (z : ℂ) (hz : (2:ℝ)^(d+1)*‖z‖<1)
    (x : RationalBlockPoint d e₀) : evaluateOnChain d e₀ (ordinaryDenominator e₀) z x≠0 := by
  have hs : (2:ℝ)^d*(‖z‖+‖z‖)<1 := by
    simpa only [← two_mul,← mul_assoc,← pow_succ] using hz
  have ht := regularPair_den_ne_zero ([] : List (Bool × Block e₀))
    (fun i => ∏ k, x.2 i k) (z*torusProduct x.1)
    (z*starRingEnd ℂ (torusProduct x.1))
    ((norm_torus_arguments_le d z z x.1).trans_lt hs) (fun i => isEmptyElim i)
  simpa only [regularPair,evaluate,map_sub,map_one,map_add,MvPolynomial.eval₂Hom_X',
    Bool.false_eq_true,if_false,if_true,ordinaryDenominator_value,mul_add] using ht

private theorem ordinary_integral (d : ℕ) (z : ℂ) :
    blockIntegral d (1 : BlockPolynomial e₀) (ordinaryDenominator e₀) z =
      rationalBlockPeriod d e₀ z z := by
  unfold blockIntegral rationalBlockPeriod
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro x
  simp [regularBlockKernel,taggedBlocks,regularPair,evaluate,
    ordinaryDenominator,evaluateOnChain,signedEval,mul_add]
  ring

/-- The literal one-block integral has precisely the ordinary binomial-power coefficients. -/
theorem ordinary_hasSum (d : ℕ) (z : ℂ) (hz : (2:ℝ)^(d+1)*‖z‖<1) :
    HasSum (fun n : ℕ => ((ordinary (d+1) n : ℚ) : ℂ)*z^n)
      (blockIntegral d (1 : BlockPolynomial e₀) (ordinaryDenominator e₀) z) := by
  rw [ordinary_integral]
  have hs : (2:ℝ)^d*(‖z‖+‖z‖)<1 := by
    simpa only [← two_mul,← mul_assoc,← pow_succ] using hz
  apply (hasSum_integral_regularBlock d e₀ z z hs).congr_fun
  intro n
  unfold ordinary
  push_cast
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k hk
  have hkn : k≤n := mem_range_succ_iff.mp hk
  rw [mixedIntegral_eq,Nat.sub_add_cancel hkn]
  simp only [Finsupp.support_zero,Finset.prod_empty,mul_one]
  rw [pow_succ]
  have hp : z^(n-k)*z^k=z^n := by rw [← pow_add,Nat.sub_add_cancel hkn]
  rw [← hp]
  ring

private theorem ordinary_periods (d : ℕ) :
    HasOriginalVariablePeriodsOn d (fun _ : Fin 1 => (1 : ℚ))
      (fun n => (ordinary (d+1) n : ℚ)) ((2:ℝ)^(d+1)) := by
  refine ⟨fun _ => 1,fun _ _ => 1,fun _ e => ordinaryDenominator e,0,?_,?_⟩
  · intro j e he
    have he' : e=0 := by simpa using he
    subst e
    simp
  · intro z hz
    constructor
    · intro j e he x _
      have he' : e=0 := by simpa using he
      subst e
      exact ordinary_regular d z hz x
    · simpa [blockIntegral] using ordinary_hasSum d z hz

private theorem ordinary_jetMap (d : ℕ) :
    representativeJetMap (fun n => (ordinary (d+1) n : ℚ)) 0 =
      periodJetMap d (1 : BlockPolynomial e₀) (ordinaryDenominator e₀) 0 := by
  have hn : {z : ℂ | (2:ℝ)^(d+1)*‖z‖<1} ∈ 𝓝 (0 : ℂ) :=
    (isOpen_lt (continuous_const.mul continuous_norm) continuous_const).mem_nhds (by simp)
  have he : representativeSeries (fun n => (ordinary (d+1) n : ℚ)) =ᶠ[𝓝 (0 : ℂ)]
      blockIntegral d (1 : BlockPolynomial e₀) (ordinaryDenominator e₀) := by
    filter_upwards [hn] with z hz
    exact (ordinary_hasSum d z hz).tsum_eq
  apply Finsupp.lhom_ext
  intro n c
  simp only [representativeJetMap,periodJetMap,jetMap,Finsupp.linearCombination_single]
  exact congrArg (c • ·) (Germ.coe_eq.mpr
    ((he.iteratedDeriv n).filter_mono nhdsWithin_le_nhds))

/-- A differential relation on the actual one-block volume class annihilates
the formal ordinary seed, including operators with a pole at zero. -/
theorem ordinary_kernel (d : ℕ) :
    LinearMap.ker (classJetMap (rationalConnection (clearedPole d e₀ (ordinaryDenominator e₀)))
      (signedTopClass d e₀ (1 : BlockPolynomial e₀) (ordinaryDenominator e₀))) ≤
        LinearMap.ker (DifferentialBound.formalJetMap
          (PowerSeries.mk (fun n => (ordinary (d+1) n : ℚ)))) := by
  rw [DifferentialBound.ker_formalJetMap_eq_representative (ordinary_periods d),ordinary_jetMap]
  exact block_deRham_kernel_le_period_kernel d e₀ 1 (ordinaryDenominator e₀)
    (fun x _ => ordinary_regular d 0 (by simp) x)

/-- The single literal torus class surjects horizontally onto the ordinary
seed's canonical Laurent derivative module. -/
theorem ordinary_laurent_quotient (d : ℕ) :
    HasLaurentJetQuotient (rationalConnection (clearedPole d e₀ (ordinaryDenominator e₀)))
      (signedTopClass d e₀ (1 : BlockPolynomial e₀) (ordinaryDenominator e₀))
      (PowerSeries.mk (fun n => (ordinary (d+1) n : ℚ))) := by
  apply HasCyclicJetQuotient.toLaurent
  apply cyclic_quotient_of_class_relations
  · intro a ha
    rw [LinearMap.mem_ker,← formalJetMap_horizontal]
    rw [LinearMap.mem_ker] at ha
    rw [ha,map_zero]
  · exact ordinary_kernel d

end
end BinomialPowerSums.TorusSeedPeriod
