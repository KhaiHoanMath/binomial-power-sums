import BinomialPowerSums.CoincidentHigherIndependence
import BinomialPowerSums.SharedPrimeTower

/-! # The leading full-prime operation on every ordinary companion

At prime weight `2*j` the ordinary companion has the seed as its
nonzero velocity. Raising that weight makes every earlier companion
invariant. The statement includes the auxiliary deformation rows outside
the recurrence's solution range.
-/

namespace BinomialPowerSums.Coincident.HigherIndex
open PowerSeries Filter Finset Companions ArithmeticTransfer PrimeJet SharedPrime
open HarmonicDigits WeightedPrimeBlocks FullPrimeBlocks
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section

private theorem norm_le_den_power {p : ℕ} (hp : p.Prime) (q : ℚ) :
    padicNorm p q ≤ (p:ℚ)^(denExponent p q) := by
  by_cases hq : q=0
  · subst q; simp [denExponent]
  rw [padicNorm.eq_zpow_of_nonzero hq,← zpow_natCast,denExponent,
    Nat.factorization_def _ hp,padicValRat_def]
  exact zpow_le_zpow_right₀ (by exact_mod_cast hp.one_lt.le) (by omega)

/-- The pure top prime weight of an unrestricted ordinary deformation row. -/
theorem row_first (s j : ℕ) (hj : 0 < j) :
    WeightedPrimeBlocks.First (2*j) (U s j) (C (amplitude s j)*F s) := by
  refine ⟨by omega,?_,?_⟩
  · filter_upwards [ordinary_profile s j 0,eventually_gt_atTop 2] with p hp ho hprime
    let : Fact p.Prime := ⟨hprime⟩
    refine ⟨?_,?_⟩
    · intro n hn
      exact (norm_le_den_power hprime _).trans_eq (by rw [before s j hprime hn,pow_zero])
    · intro n hn
      have hd := hp hprime n
      simp only [Function.iterate_zero_apply,scale,one_mul,add_zero] at hd
      have hlog : p.log n ≤ 1 := by
        by_cases hz : n=0
        · subst n; simp
        have hn₂ : n < p^2 := by nlinarith
        have := (Nat.log_lt_iff_lt_pow hprime.one_lt hz).mpr hn₂
        omega
      have hb : padicNorm p (coeff n (U s j)) ≤ (p:ℚ)^(2*j) :=
        (norm_le_den_power hprime _).trans
          (pow_le_pow_right₀ (by exact_mod_cast hprime.one_lt.le)
            (hd.trans (by nlinarith)))
      rw [padicNorm.mul,scale_norm hprime]
      exact (mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr (by positivity))).trans_eq
        (inv_mul_cancel₀ (pow_ne_zero _ (Nat.cast_ne_zero.mpr hprime.ne_zero)))
  · intro n
    simpa only [U,F,coeff_mk,coeff_C_mul,amplitude] using ordinaryCompanion_tracks s j n

/-- Every ordinary row of smaller companion index is fixed by a later
odd prime operation. -/
theorem row_invariant {s i j : ℕ} (hi : 0 < i) (hij : i < j) :
    WeightedPrimeBlocks.First (2*j-1) (U s i) 0 :=
  (row_first s i hi).raise (by omega)

theorem seed_series_mem (s : ℕ) : F s ∈ rationalRing FullPrimeBlocks.window 0 := by
  apply of_integral
  intro n
  exact ⟨ordinary (s+1) n,by simp [F]⟩

theorem row_velocity_mem (s j : ℕ) (hs : 2 ≤ s) :
    liftQ (C (amplitude s j)*F s) ∈ seedCoefficientRing := by
  constructor
  · apply lift_mem
    exact mul_mem (FullPrimeBlocks.rational_constant_mem _) (seed_series_mem s)
  · change rationalLift (C (amplitude s j)*F s) ∈ field seeds
    rw [map_mul,rationalLift_C]
    exact mul_mem (SubfieldClass.ratCast_mem _ _) (SharedPrime.seed_mem hs)

theorem row_velocity_ne_zero (s j : ℕ) : C (amplitude s j)*F s ≠ 0 := by
  intro h
  have hc := congrArg (constantCoeff (R:=ℚ)) h
  have hf : constantCoeff (F s)=1 := by simp [F,ordinary,sum_range_succ]
  rw [map_mul,constantCoeff_C,hf,mul_one,map_zero] at hc
  exact (amplitude_pos s j).ne' hc

theorem row_velocity_invariant (s j k : ℕ) (hk : 0 < k) :
    WeightedPrimeBlocks.First k (C (amplitude s j)*F s) 0 :=
  WeightedPrimeBlocks.First.const hk
    (mul_mem (FullPrimeBlocks.rational_constant_mem _) (seed_series_mem s))

theorem reference_ne_zero : HarmonicDigits.a ≠ 0 := by
  intro h
  have he : coeff 1 HarmonicDigits.a=1 := by
    rw [HarmonicDigits.a,map_sub,normalized_one,normalized_one]
    norm_num
  simp [h] at he

end
end BinomialPowerSums.Coincident.HigherIndex
