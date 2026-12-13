import BinomialPowerSums.CoincidentHarmonicNormalized
import BinomialPowerSums.SharedPrimeIndependence

/-! # Separating normalized harmonic corrections by their first prime residues -/
namespace BinomialPowerSums.Coincident.HarmonicDigits
open Finset Filter PowerSeries Companions PrimeJet SharedPrime CompanionJets
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section

/-- The scaled coefficient in the first two digits is supported on multiples
of the prime, where it reproduces the coefficient at the high digit. -/
def DigitLaw (f : ℚ⟦X⟧) : Prop :=
  ∀ p n, p.Prime → n < p^2 →
    padicNorm p ((p:ℚ)*coeff n f - if p ∣ n then coeff (n/p) f else 0) < 1

theorem normalized_digitLaw (r : ℕ) (hr : 0 < r) : DigitLaw (normalized r) :=
  fun p n hp hn ↦ normalized_lucas r p n hp hr hn

theorem DigitLaw.sub {f g : ℚ⟦X⟧} (hf : DigitLaw f) (hg : DigitLaw g) :
    DigitLaw (f-g) := by
  intro p n hp hn
  let : Fact p.Prime := ⟨hp⟩
  have h := padicNorm.sub.trans_lt (max_lt (hf p n hp hn) (hg p n hp hn))
  convert h using 1
  congr 1
  simp only [map_sub]
  split_ifs <;> ring

theorem DigitLaw.int_mul {f : ℚ⟦X⟧} (hf : DigitLaw f) (a : ℤ) :
    DigitLaw (C (a:ℚ)*f) := by
  intro p n hp hn
  let : Fact p.Prime := ⟨hp⟩
  have h : padicNorm p ((a:ℚ)*((p:ℚ)*coeff n f -
      if p ∣ n then coeff (n/p) f else 0)) < 1 := by
    rw [padicNorm.mul]
    exact (mul_le_of_le_one_left (padicNorm.nonneg _) (padicNorm.of_int a)).trans_lt
      (hf p n hp hn)
  convert h using 1
  congr 1
  simp only [coeff_C_mul]
  split_ifs <;> ring

private theorem norm_le_den_power {p : ℕ} (hp : p.Prime) (x : ℚ) :
    padicNorm p x ≤ (p:ℚ)^(denExponent p x) := by
  by_cases hx : x=0
  · subst x; simp [denExponent]
  rw [padicNorm.eq_zpow_of_nonzero hx, ← zpow_natCast, denExponent,
    Nat.factorization_def _ hp, padicValRat_def]
  exact zpow_le_zpow_right₀ (by exact_mod_cast hp.one_lt.le) (by omega)

private theorem norm_eq_den_power {p : ℕ} (hp : p.Prime) (x : ℚ)
    (hd : 0 < denExponent p x) :
    padicNorm p x = (p:ℚ)^(denExponent p x) := by
  have hx : x≠0 := by rintro rfl; simp [denExponent] at hd
  have hv : p ∣ x.den := by
    simpa only [pow_one] using (hp.pow_dvd_iff_le_factorization x.den_nz).mpr
      (show 1 ≤ denExponent p x from hd)
  have hnum : ¬ p ∣ x.num.natAbs := by
    intro h
    have hg := Nat.dvd_gcd h hv
    rw [x.reduced] at hg
    exact hp.not_dvd_one hg
  rw [padicNorm.eq_zpow_of_nonzero hx, ← zpow_natCast, denExponent,
    Nat.factorization_def _ hp, padicValRat_def, padicValInt,
    ← Nat.factorization_def _ hp, Nat.factorization_eq_zero_of_not_dvd hnum]
  simp

theorem den_zero_of_scaled_small {p : ℕ} (hp : p.Prime) (x : ℚ)
    (h : padicNorm p ((p:ℚ)*x) < 1) : denExponent p x = 0 := by
  let : Fact p.Prime := ⟨hp⟩
  by_contra hz
  have hd : 0 < denExponent p x := Nat.pos_of_ne_zero hz
  rw [padicNorm.mul,padicNorm.padicNorm_p_of_prime,
    norm_eq_den_power hp x hd,inv_mul_lt_iff₀ (by exact_mod_cast hp.pos),mul_one] at h
  have hpq : (1:ℚ) ≤ p := by exact_mod_cast hp.one_lt.le
  exact h.not_ge (by simpa using pow_le_pow_right₀ hpq (show 1 ≤ denExponent p x from hd))

theorem DigitLaw.before {f : ℚ⟦X⟧} (hf : DigitLaw f) (a p n : ℕ)
    (hp : p.Prime) (hap : a < p) (hn : n < a*p)
    (hz : ∀ i < a, coeff i f = 0) : denExponent p (coeff n f) = 0 := by
  have hnp : n < p^2 := by nlinarith
  have h := hf p n hp hnp
  have hna : n/p < a := (Nat.div_lt_iff_lt_mul hp.pos).mpr hn
  simp only [hz _ hna,ite_self,sub_zero] at h
  exact den_zero_of_scaled_small hp _ h

theorem DigitLaw.jump {f : ℚ⟦X⟧} (hf : DigitLaw f) (a : ℕ) (c : ℤ)
    (ha : 0 < a) (hc : c ≠ 0) (hz : ∀ i < a, coeff i f = 0)
    (he : coeff a f = c) : Jump (fun p ↦ a*p) 0 f := by
  filter_upwards [eventually_gt_atTop a,eventually_gt_atTop c.natAbs] with p hap hcp hp
  let : Fact p.Prime := ⟨hp⟩
  refine ⟨fun n hn ↦ hf.before a p n hp hap hn hz, ?_⟩
  have hn : a*p < p^2 := by nlinarith [hp.pos]
  have h := hf p (a*p) hp hn
  have hd : p ∣ a*p := dvd_mul_left p a
  rw [if_pos hd,Nat.mul_div_cancel a hp.pos,he] at h
  have hu : padicNorm p (c:ℚ) = 1 := by
    apply (padicNorm.int_eq_one_iff c).mpr
    rw [Int.ofNat_dvd_left]
    exact fun hh ↦ hcp.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr hc) hh)
  by_contra! hle
  have hsmall : padicNorm p ((p:ℚ)*coeff (a*p) f) < 1 := by
    rw [padicNorm.mul,padicNorm.padicNorm_p_of_prime]
    have hi : padicNorm p (coeff (a*p) f) ≤ 1 :=
      (norm_le_den_power hp _).trans_eq (by simp [Nat.eq_zero_of_le_zero hle])
    exact (mul_le_of_le_one_right (inv_nonneg.mpr (by positivity)) hi).trans_lt
      (inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt))
  have hh := padicNorm.sub.trans_lt (max_lt hsmall h)
  rw [sub_sub_cancel,hu] at hh
  exact (lt_irrefl _ hh)

theorem DigitLaw.supported_before {f : ℚ⟦X⟧} (hf : DigitLaw f) (a b : ℕ)
    (hba : b < a) (hz : ∀ i < a, coeff i f = 0) :
    Supported (fun p ↦ b*p) 0 (liftQ f : LaurentSeries ℂ) := by
  refine ⟨f, ?_, rfl⟩
  intro d
  filter_upwards [eventually_gt_atTop (a+d)] with p hp hp' _ n hn
  have hnp : n < a*p := by nlinarith
  rw [hf.before a p n hp' (by omega) hnp hz]
  exact Nat.zero_le _

def B5 : ℚ⟦X⟧ := normalized 5 - C (2:ℚ)*normalized 4 + normalized 3
def B6 : ℚ⟦X⟧ := normalized 6 - C (3:ℚ)*normalized 4 + C (2:ℚ)*normalized 3
def separated : ℚ⟦X⟧ := C (28:ℚ)*B6 - C (120:ℚ)*B5

theorem B5_law : DigitLaw B5 := by
  have h := ((normalized_digitLaw 5 (by decide)).sub
    ((normalized_digitLaw 4 (by decide)).int_mul 2)).sub
    ((normalized_digitLaw 3 (by decide)).int_mul (-1))
  simpa [B5] using h

theorem B6_law : DigitLaw B6 := by
  have h := ((normalized_digitLaw 6 (by decide)).sub
    ((normalized_digitLaw 4 (by decide)).int_mul 3)).sub
    ((normalized_digitLaw 3 (by decide)).int_mul (-2))
  simpa [B6] using h

theorem separated_law : DigitLaw separated :=
  (B6_law.int_mul 28).sub (B5_law.int_mul 120)

theorem normalized_zero (r : ℕ) : coeff 0 (normalized r) = 0 := by
  have h := congrArg (coeff 0) (seed_normalized r)
  simpa [coeff_mul, harmonicCorrection, harmonicRow, ordinary] using h

@[simp] theorem normalized_constant (r : ℕ) : constantCoeff (normalized r) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply]
  exact normalized_zero r

theorem normalized_one (r : ℕ) : coeff 1 (normalized r) = r := by
  have h := congrArg (coeff 1) (seed_normalized r)
  simpa [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    harmonicCorrection, harmonicRow, reciprocalWeight,
    ordinary, Finset.sum_range_succ, normalized_zero] using h

theorem normalized_two (r : ℕ) :
    coeff 2 (normalized r) = (r:ℚ)*(2^r-1)/2 := by
  have h := congrArg (coeff 2) (seed_normalized r)
  norm_num [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    harmonicCorrection, harmonicRow, reciprocalWeight,
    ordinary, Finset.sum_range_succ, normalized_zero,normalized_one] at h
  linarith

theorem normalized_three (r : ℕ) :
    coeff 3 (normalized r) = (r:ℚ)*(5+7*3^r)/6-(r:ℚ)*2^(r+1) := by
  have h := congrArg (coeff 3) (seed_normalized r)
  norm_num [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    harmonicCorrection, harmonicRow, reciprocalWeight,
    ordinary, Finset.sum_range_succ, normalized_zero,normalized_one,normalized_two] at h
  rw [pow_succ]
  nlinarith

theorem B5_before : ∀ i < 2, coeff i B5 = 0 := by
  intro i hi
  interval_cases i <;> norm_num [B5,normalized_zero,normalized_one]

theorem B5_two : coeff 2 B5 = 28 := by norm_num [B5,normalized_two]

theorem B5_three : coeff 3 B5 = 644 := by norm_num [B5,normalized_three]

theorem B6_two : coeff 2 B6 = 120 := by norm_num [B6,normalized_two]

theorem B6_three : coeff 3 B6 = 3678 := by norm_num [B6,normalized_three]

theorem separated_before : ∀ i < 3, coeff i separated = 0 := by
  intro i hi
  interval_cases i <;>
    norm_num [separated,B5,B6,normalized_zero,normalized_one,normalized_two]

theorem separated_three : coeff 3 separated = 25704 := by
  norm_num [separated,B5_three,B6_three]

theorem separated_transcendental :
    Transcendental (field seeds) (liftQ separated : LaurentSeries ℂ) := by
  apply (separated_law.jump 3 25704 (by decide) (by decide)
    separated_before (by exact_mod_cast separated_three)).over_field
  · exact tendsto_atTop_mono (fun p ↦ by omega : ∀ p : ℕ, p ≤ 3*p) tendsto_id
  · exact seeds_uniform _ _

/-- Two nontrivial second differences of normalized harmonic corrections
are independent over the field of all derivatives of all seeds. -/
theorem harmonic_pair_independent :
    AlgebraicIndependent (field seeds)
      ![(liftQ B5 : LaurentSeries ℂ),(liftQ B6 : LaurentSeries ℂ)] := by
  have hb : Transcendental (Algebra.adjoin (field seeds)
      ({(liftQ separated : LaurentSeries ℂ)} : Set (LaurentSeries ℂ)))
      (liftQ B5 : LaurentSeries ℂ) := by
    apply over_adjoin
    apply (B5_law.jump 2 28 (by decide) (by decide)
      B5_before (by exact_mod_cast B5_two)).over_field
    · exact tendsto_atTop_mono (fun p ↦ by omega : ∀ p : ℕ, p ≤ 2*p) tendsto_id
    · intro y hy
      rcases hy with hy | hy
      · exact seeds_uniform _ _ _ hy
      · rw [Set.mem_singleton_iff] at hy
        subst y
        exact separated_law.supported_before 3 2 (by decide) separated_before
  have hx := pair separated_transcendental hb
  let y := ![(liftQ B5 : LaurentSeries ℂ),(liftQ B6 : LaurentSeries ℂ)]
  let B := Algebra.adjoin (field seeds) (Set.range y)
  have h5 : (liftQ B5 : LaurentSeries ℂ) ∈ B :=
    Algebra.subset_adjoin (Set.mem_range_self (f := y) 0)
  have h6 : (liftQ B6 : LaurentSeries ℂ) ∈ B :=
    Algebra.subset_adjoin (Set.mem_range_self (f := y) 1)
  have hc : (liftQ separated : LaurentSeries ℂ) =
      28*(liftQ B6 : LaurentSeries ℂ)-120*(liftQ B5 : LaurentSeries ℂ) := by
    let L := (algebraMap ℂ⟦X⟧ (LaurentSeries ℂ)).comp liftQ
    change L separated = 28*L B6-120*L B5
    unfold separated
    rw [show (C (28:ℚ) : ℚ⟦X⟧) = 28 by norm_cast,
      show (C (120:ℚ) : ℚ⟦X⟧) = 120 by norm_cast]
    simp only [map_sub,map_mul,map_ofNat]
  apply independent_of_mem_adjoin hx
  intro i
  fin_cases i
  · change (liftQ separated : LaurentSeries ℂ) ∈ B
    rw [hc]
    exact sub_mem (mul_mem (natCast_mem B 28) h6) (mul_mem (natCast_mem B 120) h5)
  · exact h5

end
end BinomialPowerSums.Coincident.HarmonicDigits
