import BinomialPowerSums.HalfOdd
import BinomialPowerSums.PrimeJetIndependence
import BinomialPowerSums.AlternatingIntervals

/-! # Sharp denominator windows at the alternating boundary

All ordinary jets are integral in the half-prime window. An alternating
row of positive index `i` costs at most `2*i-1` there, since the odd
residual sum vanishes. Finite changes of representative and every fixed
order of differentiation preserve the bounds.
-/

namespace BinomialPowerSums.HalfBlocks
open Filter Finset PowerSeries CompanionJets Companions PrimeJet
open scoped PowerSeries LaurentSeries
noncomputable section

private theorem den_iter (p d n : ℕ) (x : ℚ⟦X⟧) :
    denExponent p (coeff n ((PowerSeries.derivative ℚ)^[d] x)) ≤
      denExponent p (coeff (n+d) x) := by
  induction d generalizing n with
  | zero => simp
  | succ d ih =>
    rw [Function.iterate_succ_apply',coeff_derivative]
    apply (den_mul _ _ _).trans
    have ht : denExponent p ((n:ℚ)+1) = 0 := by rw [← Nat.cast_succ]; simp [denExponent]
    rw [ht,add_zero,show n+(d+1) = n+1+d by omega]
    exact ih _

/-- The degree-one odd deformation has at most one denominator power
throughout the window, also after taking any fixed derivative. -/
theorem H_support (s d : ℕ) :
    (PowerSeries.derivative ℚ)^[d] (H s) ∈ rationalRing (front (.alternating 0)) 1 := by
  intro e
  filter_upwards [eventually_gt_atTop (6*(e+d+1))] with p hp pp _ n hn
  apply (den_iter _ _ _ _).trans
  rw [H,coeff_mk]
  have hd : (oddCompanion (s+1) (n+d)).den ∣ Nat.lcmUpto (2*(n+d)+1) := by
    apply den_dvd_of_clear
    obtain ⟨z,hz⟩ := scaled_coefficient_integral (-1) (s+1) (2*(n+d)+1) 1
    rw [pow_one] at hz
    refine ⟨(-1:ℤ)^(n+d)*z,?_⟩
    rw [Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,← hz,oddCompanion]
    ring
  apply (ord_mono (Rat.den_nz _) (Nat.lcmUpto_ne_zero _) hd p).trans
  rw [Nat.factorization_lcmUpto _ pp]
  simp only [front] at hn ⊢
  by_cases h : 2*(n+d)+1 < p
  · rw [Nat.log_of_lt h]
    exact Nat.zero_le _
  rw [allowance,if_neg (by omega)]
  have hpow : 2*(n+d)+1 < p^2 := by nlinarith [show 2*(n+d)+1 ≤ 2*p by omega]
  exact Nat.le_of_lt_succ ((Nat.log_lt_iff_lt_pow pp.one_lt (by omega)).mpr hpow)

private theorem alternate_bound {s : ℕ} {i : Fin (Label.alternating s).width}
    {u : ℕ → ℚ} (h : Row (.alternating s) i u) (hi : 0 < i.val) (d : ℕ) :
    (PowerSeries.derivative ℚ)^[d] (mk u) ∈ rationalRing (front (.alternating 0)) (2*i.val-1) := by
  have hprof := h.profile_derivatives d
  obtain ⟨c,_,hc⟩ := h
  obtain ⟨N,hN⟩ := eventually_atTop.mp hc
  obtain ⟨B,hB⟩ := alternating_combination_upper_interval (s+2) i.val hi c
  intro e
  filter_upwards [hprof,eventually_gt_atTop (6*(e+d+1)),eventually_gt_atTop (2*N),
    eventually_gt_atTop B] with p hp hlarge hN' hb pp _ n hn
  by_cases hsmall : 2*(n+d) < p
  · apply (hp pp n).trans
    rw [scale,Nat.log_of_lt hsmall,mul_zero]
    exact Nat.zero_le _
  simp only [front] at hn ⊢
  rw [allowance,if_neg (by omega)]
  apply (den_iter _ _ _ _).trans
  rw [coeff_mk,hN (n+d) (by omega)]
  have ht := hB p hb pp (n+d) (n+d) (by omega)
  simpa only [Finset.Icc_self,Finset.lcm_singleton,normalize_eq,denExponent,combination] using ht

/-- A uniform bound one power sharper than the general row estimate,
for all seeds and all earlier derivatives. -/
theorem earlier_sharp (j : ℕ) (hj : 2 ≤ j) :
    ∀ y ∈ seeds ∪ earlier (.alternating 0) j,
      Supported (front (.alternating 0)) (2*j-3) y := by
  rintro y (⟨f,i,hi,d,rfl⟩|⟨f,i,u,hu,hl,d,rfl⟩)
  · refine ⟨_,?_,lift_derivatives _ d⟩
    intro e
    filter_upwards [(companion_row f i).profile_derivatives d] with p hp pp _ n _
    have ht := hp pp n
    rw [hi,mul_zero,zero_mul] at ht
    exact ht.trans (Nat.zero_le _)
  refine ⟨_,?_,lift_derivatives _ d⟩
  intro e
  cases f with
  | ordinary s =>
    filter_upwards [hu.profile_derivatives d,eventually_gt_atTop (6*(e+d+1))]
      with p hp hb pp _ n hn
    simp only [front] at hn
    apply (hp pp n).trans
    rw [scale,one_mul,Nat.log_of_lt (by omega : n+d < p),mul_zero]
    exact Nat.zero_le _
  | alternating s =>
    by_cases hi : i.val = 0
    · filter_upwards [hu.profile_derivatives d] with p hp pp _ n _
      have ht := hp pp n
      rw [hi,mul_zero,zero_mul] at ht
      exact ht.trans (Nat.zero_le _)
    rw [stage,stage,Prod.Lex.toLex_lt_toLex] at hl
    have hij : i.val < j := (hl.resolve_left (lt_irrefl _)).2
    filter_upwards [alternate_bound hu (Nat.pos_of_ne_zero hi) d e] with p hp pp hd n hn
    apply (hp pp hd n hn).trans
    unfold allowance
    split <;> omega

end
end BinomialPowerSums.HalfBlocks
