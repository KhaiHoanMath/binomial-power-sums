import BinomialPowerSums.CoincidentSignedVelocities
import BinomialPowerSums.WeightedPrimeBlocks
import BinomialPowerSums.WeightedHalfPrimeBlocks

/-! # Cross-family constants after cancelling the first odd residue

The affine odd invariant has zero constant coefficient, so its first
possible denominator jump lies beyond the full-prime first block.
Ordinary companions are integral throughout the half-prime first block.
-/
namespace BinomialPowerSums.Coincident.CrossConstants
open PowerSeries Filter PrimeJet SharedPrime HarmonicDigits
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section

private theorem integral_of_den_zero {p : ℕ} (hp : p.Prime) (q : ℚ)
    (hq : denExponent p q=0) : padicNorm p q ≤ 1 := by
  let : Fact p.Prime := ⟨hp⟩
  have hd : ¬p ∣ q.den := by
    intro h
    have hh := hp.factorization_pos_of_dvd q.den_nz h
    exact (Nat.ne_of_gt hh) hq
  rw [← Rat.num_div_den q,padicNorm.div,(padicNorm.nat_eq_one_iff _).mpr hd,div_one]
  exact padicNorm.of_int _

theorem odd_supported_full {f : ℚ⟦X⟧} (hf : OddDigitLaw.EventualLaw f)
    (hzero : coeff 0 f=0) : Supported id 0 (rationalLift f) := by
  refine ⟨f,?_,rfl⟩
  intro d
  have hz : ∀ i < 1, coeff i f=0 := by
    intro i hi
    have he : i=0 := by omega
    simpa only [he] using hzero
  have hb := hf.before 1 hz
  filter_upwards [hb,eventually_gt_atTop (2*d+3)] with p h hp hprime _ n hn
  rw [h hprime n (by unfold OddDigitLaw.index; change n ≤ p+d at hn; omega)]
  exact Nat.zero_le _

theorem odd_full_constant {f : ℚ⟦X⟧} (hf : OddDigitLaw.EventualLaw f)
    (hzero : coeff 0 f=0) : FullPrimeBlocks.First f 0 := by
  have hz : ∀ i < 1, coeff i f=0 := by
    intro i hi
    have he : i=0 := by omega
    simpa only [he] using hzero
  have hb := hf.before 1 hz
  constructor
  · filter_upwards [hf,hb,rational_norm_le_one (coeff 1 f),eventually_gt_atTop 5]
      with p h hb h₁ ho hp
    let : Fact p.Prime := ⟨hp⟩
    constructor
    · intro n hn
      apply integral_of_den_zero hp
      exact hb hp n (by change n < p at hn; unfold OddDigitLaw.index; omega)
    · intro n hn
      change padicNorm p ((p:ℚ)*coeff n f) ≤ 1
      have hnp : n < 2*p := hn
      have hnq : n/p < 2 := (Nat.div_lt_iff_lt_mul hp.pos).mpr (by omega)
      have hc : padicNorm p (coeff (n/p) f) ≤ 1 := by
        interval_cases hq : n/p
        · rw [hzero]; simp
        · exact h₁ hp
      have hh := h hp n (by nlinarith : 2*n+1 < p^2)
      have ht : padicNorm p ((-1:ℚ)^((p-1)/2)*
          (if p ∣ 2*n+1 then coeff (n/p) f else 0)) ≤ 1 := by
        rw [padicNorm.mul,OddDigitLaw.sign_norm p hp,one_mul]
        split_ifs
        · exact hc
        · simp
      have hs := padicNorm.nonarchimedean.trans (max_le hh.le ht)
      simpa only [sub_add_cancel] using hs
  · intro n
    filter_upwards [hf,eventually_gt_atTop (2*n+5)] with p h ho hp
    simp only [FullPrimeBlocks.w,FullPrimeBlocks.m,pow_one,one_mul]
    have hh := h hp (p+n) (by nlinarith : 2*(p+n)+1 < p^2)
    have hd : ¬p ∣ 2*(p+n)+1 := by
      intro hdiv
      have he : 2*(p+n)+1=p*2+(2*n+1) := by ring
      rw [he] at hdiv
      have hsmall := (Nat.dvd_add_right (dvd_mul_right p 2)).mp hdiv
      have := Nat.le_of_dvd (by omega : 0 < 2*n+1) hsmall
      omega
    simpa only [if_neg hd,mul_zero,sub_zero,map_zero] using hh

theorem odd_weighted_full_constant {f : ℚ⟦X⟧} (hf : OddDigitLaw.EventualLaw f)
    (hzero : coeff 0 f=0) (k : ℕ) (hk : 0 < k) :
    WeightedPrimeBlocks.First k f 0 := by
  have h := WeightedPrimeBlocks.First.of_full (odd_full_constant hf hzero)
  by_cases he : k=1
  · simpa only [he] using h
  · exact h.raise (by omega)

theorem half_affine_full_constant (s : ℕ) :
    FullPrimeBlocks.First (SignedHarmonicDigits.halfAffine s) 0 := by
  apply odd_full_constant (SignedHarmonicDigits.half_affine_law s)
  simpa only [coeff_zero_eq_constantCoeff_apply] using SignedHarmonicDigits.half_affine_zero s

theorem half_constant_of_before_prime {f : ℚ⟦X⟧}
    (hf : ∀ᶠ p : ℕ in atTop, p.Prime → ∀ n < p, padicNorm p (coeff n f) ≤ 1) :
    HalfBlocks.First f 0 := by
  constructor
  · filter_upwards [hf] with p h hp
    let : Fact p.Prime := ⟨hp⟩
    constructor
    · intro n hn
      exact h hp n (by unfold HalfBlocks.m at hn; omega)
    · intro n hn
      rw [padicNorm.mul]
      exact mul_le_one₀ (HalfBlocks.w_small hp).le (padicNorm.nonneg _)
        (h hp n (by unfold HalfBlocks.m at hn; omega))
  · intro n
    filter_upwards [hf,eventually_gt_atTop (2*n+3)] with p h ho hp
    let : Fact p.Prime := ⟨hp⟩
    simp only [pow_one,one_mul,map_zero,sub_zero,padicNorm.mul]
    exact (mul_le_of_le_one_right (padicNorm.nonneg _)
      (h hp (HalfBlocks.m p+n) (by unfold HalfBlocks.m; omega))).trans_lt (HalfBlocks.w_small hp)

/-- Every ordinary companion is constant for the first half-prime operation. -/
theorem ordinary_half_constant (s j : ℕ) : HalfBlocks.First (U s j) 0 := by
  apply half_constant_of_before_prime
  filter_upwards with p hp n hn
  exact integral_of_den_zero hp _ (before s j hp hn)

theorem ordinary_supported_half (s j : ℕ) :
    Supported HalfBlocks.m 0 (rationalLift (U s j)) := by
  refine ⟨U s j,?_,rfl⟩
  intro d
  filter_upwards [eventually_gt_atTop (2*d+3)] with p hp hprime _ n hn
  rw [before s j hprime (by unfold HalfBlocks.m at hn; omega)]
  exact Nat.zero_le _

theorem ordinary_weighted_half_constant (s j k : ℕ) (hk : 0 < k) :
    WeightedHalfPrimeBlocks.First k (U s j) 0 := by
  have h := WeightedHalfPrimeBlocks.First.of_half (ordinary_half_constant s j)
  by_cases he : k=1
  · simpa only [he] using h
  · exact h.raise (by omega)

end
end BinomialPowerSums.Coincident.CrossConstants
