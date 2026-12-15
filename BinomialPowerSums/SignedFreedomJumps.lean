import BinomialPowerSums.SignedFreedomDescent

/-!
# Two independent corrected signed first rows

Both corrected series have the same double pole at the prime. Their
difference is integral there, and has a simple pole one position later,
detected by the strictly decreasing harmonic correction.
-/

namespace BinomialPowerSums.SignedFreedom.Digits

open PowerSeries Companions Filter Coincident HarmonicDigits PrimeJet
open scoped PowerSeries
noncomputable section

variable {p s t : ℕ}

private theorem den_zero (hp : p.Prime) {x : ℚ} (hx : padicNorm p x ≤ 1) :
    denExponent p x = 0 := by
  let : Fact p.Prime := ⟨hp⟩
  apply den_zero_of_scaled_small hp
  rw [padicNorm.mul]
  exact (mul_le_of_le_one_right (padicNorm.nonneg _) hx).trans_lt
    (padicNorm.padicNorm_p_lt_one hp.one_lt)

private theorem unit_sign (hp : p.Prime) (n : ℕ) :
    padicNorm p ((-1:ℚ)^n) = 1 := by
  let : Fact p.Prime := ⟨hp⟩
  rcases neg_one_pow_eq_or ℚ n with h|h <;> rw [h] <;> simp

theorem initial_integral (hs : 3 ≤ s) :
    ∀ᶠ p : ℕ in atTop,p.Prime → ∀ n < p,padicNorm p (coeff n (corrected s)) ≤ 1 := by
  filter_upwards [eventually_gt_atTop 2,rational_norm_le_one (lead (s+1))⁻¹] with p h hu hp n hn
  let : Fact p.Prime := ⟨hp⟩
  rw [scaled,padicNorm.mul,padicNorm.mul,unit_sign hp,one_mul]
  exact mul_le_one₀ (hu hp) (padicNorm.nonneg _) (integral_before hp h (by omega) (by omega))

theorem corrected_lower (hp : p.Prime) (ho : 2 < p) (hs : 3 ≤ s)
    (hu : padicNorm p (lead (s+1))⁻¹ ≤ 1) :
    padicNorm p (((p:ℚ)^2 * coeff p (corrected s) + 1) / p) < 1 := by
  let : Fact p.Prime := ⟨hp⟩
  have h := refined hp ho (by omega : 1 ≤ s) (Or.inl rfl)
  simp only [Nat.add_zero,if_true,sub_zero,Nat.mul_comm p 2] at h
  have he : ((p:ℚ)^2 * coeff p (corrected s) + 1) / p =
      - (lead (s+1))⁻¹ * (((p:ℚ)^2 * coeff (2*p) (full s)-lead (s+1))/p) := by
    rw [scaled,(hp.odd_of_ne_two ho.ne').neg_one_pow]
    have hne := lead_ne (by omega : 4 ≤ s+1)
    field_simp
    ring
  rw [he,padicNorm.mul,padicNorm.neg]
  exact (mul_le_of_le_one_left (padicNorm.nonneg _) hu).trans_lt h

theorem corrected_next (hp : p.Prime) (ho : 2 < p) (hs : 3 ≤ s)
    (hu : padicNorm p (lead (s+1))⁻¹ ≤ 1) :
    padicNorm p ((p:ℚ) * coeff (p+1) (corrected s) - 2*weight s) < 1 := by
  let : Fact p.Prime := ⟨hp⟩
  have h := refined hp ho (by omega : 1 ≤ s) (Or.inr rfl)
  simp only [if_neg (by decide : (2:ℕ) ≠ 0),sub_zero,Nat.mul_comm p 2] at h
  have he : (p:ℚ) * coeff (p+1) (corrected s) - 2*weight s =
      (lead (s+1))⁻¹ * (((p:ℚ)^2 * coeff (2*p+2) (full s))/p -
        weight s * (2*lead (s+1))) := by
    rw [scaled,pow_succ (-1:ℚ),(hp.odd_of_ne_two ho.ne').neg_one_pow,Nat.mul_succ]
    have hne := lead_ne (by omega : 4 ≤ s+1)
    have hpq : (p:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    field_simp
  rw [he,padicNorm.mul]
  exact (mul_le_of_le_one_left (padicNorm.nonneg _) hu).trans_lt h

private theorem strict_den (hp : p.Prime) {x q : ℚ} {k : ℕ} (hk : 0 < k)
    (h : padicNorm p ((p:ℚ)^k*x-q) < 1) (hq : padicNorm p q = 1) :
    k ≤ denExponent p x := by
  let : Fact p.Prime := ⟨hp⟩
  by_contra! he
  have hl := (HalfBlocks.scale_lt_iff hp hk _).mpr he
  have hv := padicNorm.sub.trans_lt (max_lt hl h)
  rw [sub_sub_cancel,hq] at hv
  exact lt_irrefl _ hv

theorem corrected_jump (hs : 3 ≤ s) : Jump id 1 (corrected s) := by
  filter_upwards [initial_integral hs,eventually_gt_atTop 2,rational_norm_le_one
    (lead (s+1))⁻¹] with p h ho hu hp
  let : Fact p.Prime := ⟨hp⟩
  refine ⟨fun n hn => den_zero hp (h hp n hn),?_⟩
  have hh := corrected_lower hp ho hs (hu hp)
  have hl := (mul_le_of_le_one_left (padicNorm.nonneg _) (padicNorm.of_nat (p:=p) p)).trans_lt hh
  rw [←padicNorm.mul,mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hp.ne_zero)] at hl
  exact strict_den hp (by decide : 0<2) (q:=-1) (by simpa using hl) (by simp)

theorem difference_jump (hs : 3 ≤ s) (hst : s < t) :
    Jump (fun p => p+1) 0 (corrected s - corrected t) := by
  have ht := hs.trans hst.le
  have hn : 2*weight s - 2*weight t ≠ 0 := by
    intro h
    exact weight_ne hs hst (by linarith)
  filter_upwards [initial_integral hs,initial_integral ht,eventually_gt_atTop 2,
    rational_norm_le_one (lead (s+1))⁻¹,rational_norm_le_one (lead (t+1))⁻¹,
    rational_norm_eq_one hn] with p h₁ h₂ ho hu hv hnorm hp
  let : Fact p.Prime := ⟨hp⟩
  constructor
  · intro n hn
    rw [map_sub]
    rcases (show n ≤ p by omega).eq_or_lt with h|h
    · subst n
      have hh := padicNorm.sub.trans_lt (max_lt (corrected_lower hp ho hs (hu hp))
        (corrected_lower hp ho ht (hv hp)))
      rw [←sub_div,add_sub_add_right_eq_sub,←mul_sub, sq,mul_assoc,
        mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hp.ne_zero)] at hh
      exact den_zero_of_scaled_small hp _ hh
    exact den_zero hp (padicNorm.sub.trans (max_le (h₁ hp n h) (h₂ hp n h)))
  · have hh := padicNorm.sub.trans_lt (max_lt (corrected_next hp ho hs (hu hp))
      (corrected_next hp ho ht (hv hp)))
    apply strict_den hp (by decide : 0 < 1) _ (hnorm hp)
    rw [map_sub,pow_one,mul_sub,sub_sub_sub_comm]
    exact hh

theorem difference_supported (hs : 3 ≤ s) (hst : s < t) :
    corrected s - corrected t ∈ rationalRing id 1 := by
  intro d
  have ht := hs.trans hst.le
  filter_upwards [difference_jump hs hst,eventually_gt_atTop (2*d+2),
    rational_norm_le_one (lead (s+1))⁻¹,rational_norm_le_one (lead (t+1))⁻¹]
    with p hj ho hv hw hp _ n hn
  let : Fact p.Prime := ⟨hp⟩
  change n ≤ p+d at hn
  by_cases hn' : n < p+1
  · rw [(hj hp).1 n hn']
    exact Nat.zero_le _
  rw [allowance,if_neg (by change ¬3*n ≤ 2*p; omega)]
  have small (s : ℕ) (hs : 3 ≤ s) (hu : padicNorm p (lead (s+1))⁻¹ ≤ 1) :
      padicNorm p ((p:ℚ)^2 * coeff n (corrected s)) < 1 := by
    have hh := leading hp (by omega) (by omega : 1 ≤ s)
      (b := 2*n - p*2) (by omega)
    rw [if_neg (by omega : ¬ 2*n-p*2=0), sub_zero,Nat.add_sub_of_le (by omega)] at hh
    rw [scaled,mul_left_comm,padicNorm.mul]
    refine (mul_le_of_le_one_left (padicNorm.nonneg _) hu).trans_lt ?_
    rw [mul_left_comm,padicNorm.mul,unit_sign hp,one_mul]
    exact hh
  apply Nat.le_of_lt_succ
  apply (HalfBlocks.scale_lt_iff hp (show 0<2 by decide) _).mp
  rw [map_sub,mul_sub]
  exact padicNorm.sub.trans_lt (max_lt (small _ hs (hv hp)) (small _ ht (hw hp)))

end
end BinomialPowerSums.SignedFreedom.Digits
