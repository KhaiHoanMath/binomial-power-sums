import BinomialPowerSums.PrimeJetIndependence
import BinomialPowerSums.FranelTraceEquation
import BinomialPowerSums.Lucas

/-! # Two distinct prime denominator exponents in the cubic extension

The weighted Wronskian of the primary and normalized secondary Franel
functions is the formal integral of the primary function with zero
constant term. At a prime index the Wronskian has denominator exponent
one. The first companion has exponent two at this same index.
-/

namespace BinomialPowerSums.PrimeJet

open PowerSeries Filter Franel CompanionJets Companions
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section

def W : ℚ⟦X⟧ :=
  primarySeries * (X * parameterPolynomial * derivative ℚ secondarySeries) -
  secondarySeries * (X * parameterPolynomial * derivative ℚ primarySeries)

theorem deriv_W : derivative ℚ W = primarySeries := by
  rw [W, map_sub, Derivation.leibniz, secondary_self_adjoint,
    (derivative ℚ).leibniz secondarySeries, primary_self_adjoint]
  simp only [smul_eq_mul]
  ring

theorem W_weighted (n : ℕ) (hn : 0 < n) :
    (n:ℚ) * coeff n W = (ordinary 3 (n-1) : ℚ) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have he := congrArg (coeff m) deriv_W
  rw [coeff_derivative, primarySeries, coeff_mk] at he
  rw [Nat.cast_succ, mul_comm, he, Nat.succ_sub_one]

theorem W_den (n : ℕ) : (coeff n W).den ∣ n := by
  by_cases h : n = 0
  · rw [h]; exact dvd_zero _
  apply den_dvd_of_clear
  exact ⟨ordinary 3 (n-1), by simpa using W_weighted n (Nat.pos_of_ne_zero h)⟩

theorem W_before {n p : ℕ} (hn : n < p) : denExponent p (coeff n W) = 0 := by
  by_cases h : n = 0
  · simp [h, W, denExponent]
  exact den_zero_of_lt ((Nat.le_of_dvd (Nat.pos_of_ne_zero h) (W_den n)).trans_lt hn)

theorem W_jump : Jump id 0 W := by
  filter_upwards [eventually_gt_atTop 2] with p hp pp
  let : Fact p.Prime := ⟨pp⟩
  refine ⟨fun i hi ↦ W_before hi, ?_⟩
  have hv := ordinary_pred_prime_odd pp hp.ne' (by decide : Odd 3)
  have hne : ¬(p:ℤ) ∣ (ordinary 3 (p-1) : ℤ) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_natCast, hv]
    exact one_ne_zero
  have hd : p ^ 1 ∣ (coeff p W).den :=
    denominator_dvd_of_numerator (M := p) pp hne
      (by simpa using W_weighted p pp.pos) (by simp)
  exact (pp.pow_dvd_iff_le_factorization (Rat.den_nz _)).mp hd

theorem W_mem : W ∈ rationalRing id 1 := by
  intro d
  filter_upwards with p pp hd n hn
  change 3*d < p at hd
  change n ≤ p+d at hn
  by_cases h : n < p
  · rw [W_before h]; exact Nat.zero_le _
  have hn' : n ≠ 0 := by omega
  have he := ord_mono (Rat.den_nz _) hn' (W_den n) p
  rw [allowance, if_neg (show ¬ 3*n ≤ 2*id p by simp only [id]; omega)]
  refine he.trans ?_
  by_contra! hlarge
  have hpow := (pp.pow_dvd_iff_le_factorization hn').mpr (show 2 ≤ n.factorization p from hlarge)
  have hu := Nat.le_of_dvd (Nat.pos_of_ne_zero hn') hpow
  nlinarith [pp.two_le]

theorem W_transcendental :
    Transcendental (field seeds) (liftQ W : LaurentSeries ℂ) := by
  apply W_jump.over_field tendsto_id
  exact seeds_supported (.ordinary 0) 1

theorem top_jump : Jump id 1 (mk (ordinaryCompanion 3 1)) := by
  have h := (companion_row (.ordinary 0) ⟨1,by decide⟩).jump (by decide)
  filter_upwards [h, eventually_gt_atTop (2 * (2+2*1).choose 2)] with p hb hp pp
  refine ⟨(hb pp).1, ?_⟩
  have hgood : ¬p ∣ 2 * (2+2*1).choose 2 := fun hd ↦
    hp.not_ge (Nat.le_of_dvd (by decide) hd)
  have he := ordinaryCompanion_primePower_exponent pp 2 1 1 hgood
  rw [pow_one] at he
  rw [coeff_mk, id, he]
  decide

theorem top_transcendental :
    Transcendental (Algebra.adjoin (field seeds) {(liftQ W : LaurentSeries ℂ)})
      (series (ordinaryCompanion 3 1)) := by
  rw [← lift_mk]
  apply over_adjoin
  apply top_jump.over_field tendsto_id
  rintro y (hy|hy)
  · obtain ⟨f,j,hj,d,rfl⟩ := hy
    have h := (companion_row f j).profile_derivatives d
    refine ⟨_, ?_, lift_derivatives _ d⟩
    intro e
    filter_upwards [h] with p hp pp _ n _
    exact (hp pp n).trans (by simp [hj])
  · rw [Set.mem_singleton_iff] at hy
    exact ⟨_,W_mem,hy.symm⟩

end
end BinomialPowerSums.PrimeJet
