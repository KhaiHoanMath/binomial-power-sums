import BinomialPowerSums.HalfPairData
import BinomialPowerSums.HalfCancellation

/-! # The leading alternating residue cancels throughout the window -/
namespace BinomialPowerSums.HalfBlocks
open PowerSeries PrimeJet CompanionJets Companions Filter Finset ArithmeticTransfer
open scoped PowerSeries
noncomputable section

def signAt (p : ℕ) := (-1:ℚ)^(edge p)

theorem norm_sign (p : ℕ) (hp : p.Prime) : padicNorm p (signAt p) = 1 := by
  let : Fact p.Prime := ⟨hp⟩
  unfold signAt
  rcases neg_one_pow_eq_or ℚ (edge p) with h|h <;> rw [h] <;> simp

variable {s t j : ℕ}

private theorem translated (hs : 3 ≤ s) (hj : 2 ≤ j) (hjs : j < (s+1)/2)
    (t d : ℕ) :
    ∀ᶠ p : ℕ in atTop, p.Prime → ∀ _hd : 3*d < edge p, ∀ n ≤ edge p+d,
      padicNorm p ((p:ℚ)^(2*j-1) * coeff n (row s j * H t) -
        signAt p * amp s j * coeff n ((X^edge p*H s)*H t)) < 1 := by
  have hall := (eventually_all_finset (range (d+1))).mpr (fun i _ =>
    (alternating_all_half s j (by omega) (by omega) i).and
      (Tracks.const (coeff i (H t))).integral)
  have hh : H t ∈ rationalRing edge 1 := H_support t 0
  filter_upwards [row_jump hs hj hjs,hh d,hall] with p hx hy h hp hd n hn
  let : Fact p.Prime := ⟨hp⟩
  rw [coeff_mul,coeff_mul,mul_sum,mul_sum,← sum_sub_distrib]
  apply padicNorm.sum_lt' _ zero_lt_one
  rintro ⟨a,b⟩ hab
  have he : a+b=n := mem_antidiagonal.mp hab
  simp only [coeff_X_pow_mul']
  by_cases ha : edge p ≤ a
  · have ht := (h (a-edge p) (mem_range_succ_iff.mpr (by omega))).1 hp
    change padicNorm p ((p:ℚ)^(2*j-1)*alternatingCompanion (s+1) j (edge p+(a-edge p)) -
      signAt p*amp s j*oddCompanion (s+1) (a-edge p)) < 1 at ht
    rw [Nat.add_sub_of_le ha] at ht
    rw [if_pos ha,← mul_assoc,← mul_assoc (signAt p * _)]
    apply close_right hp _ ((h b (mem_range_succ_iff.mpr (by omega))).2 hp)
    rw [row,H,coeff_mk,coeff_mk]
    exact ht
  rw [if_neg ha,zero_mul,mul_zero,sub_zero]
  apply (scale_lt_iff hp (by omega : 0 < 2*j-1) _).mpr
  apply (den_mul p _ _).trans_lt
  rw [(hx hp).1 a (by omega),zero_add]
  exact (hy hp hd b (by omega)).trans_lt (by unfold allowance; split <;> omega)

def smallCross (s t j N : ℕ) :=
  C (amp t j) * (cut N (row s j) * H t) - C (amp s j) * (cut N (row t j) * H s)

private lemma cut_half {x : ℚ⟦X⟧} {p d : ℕ} (hd : 3*d < edge p)
    (hx : ∀ i < edge p, denExponent p (coeff i x) = 0) :
    cut (edge p) x ∈ window p (edge p) 1 d hd := by
  intro n _
  rw [coeff_cut]
  split
  · rw [hx n (by assumption)]; exact Nat.zero_le _
  · simp [denExponent]

private theorem amp_mem {p d : ℕ} (hd : 3*d < edge p) (h : (amp s j).den < p) :
    C (amp s j) ∈ window p (edge p) 1 d hd := by
  intro n _
  rw [coeff_C]
  split
  · rw [den_zero_of_lt h]; exact Nat.zero_le _
  · simp [denExponent]

theorem small_cross_bound (hs : 3 ≤ s) (hst : s < t) (hj : 2 ≤ j) (hjs : j < (s+1)/2)
    (d : ℕ) :
    ∀ᶠ p in atTop, Nat.Prime p → ∀ hd : 3*d < edge p,
      smallCross s t j (edge p) ∈ window p (edge p) 1 d hd := by
  have ht : H t ∈ rationalRing edge 1 := H_support t 0
  have hu : H s ∈ rationalRing edge 1 := H_support s 0
  filter_upwards [row_jump hs hj hjs,row_jump (s := t) (by omega) hj (by omega),ht d,hu d,
    eventually_gt_atTop (amp s j).den,eventually_gt_atTop (amp t j).den]
    with p ha hb hc hd he hf hp hv
  exact sub_mem (mul_mem (amp_mem hv hf) (mul_mem (cut_half hv (ha hp).1) (hc hp hv)))
    (mul_mem (amp_mem hv he) (mul_mem (cut_half hv (hb hp).1) (hd hp hv)))

theorem before_cross (s t j p n : ℕ) (hn : n < edge p) :
    coeff n (cross s t j) = coeff n (smallCross s t j (edge p)) := by
  have he (u v : ℚ⟦X⟧) : coeff n (u*v) = coeff n (cut (edge p) u*v) := by
    rw [coeff_mul,coeff_mul]
    apply sum_congr rfl
    rintro ⟨a,b⟩ hab
    have h : a+b=n := mem_antidiagonal.mp hab
    rw [coeff_cut,if_pos (by change a < edge p; omega)]
  simp only [cross,smallCross,map_sub,coeff_C_mul]
  rw [he (row s j) (H t),he (row t j) (H s)]

private theorem combine_lt {p : ℕ} (hp : p.Prime) {a b c e f g z : ℚ}
    (ha : padicNorm p a ≤ 1) (hb : padicNorm p b ≤ 1)
    (hf : padicNorm p (c*f-e*a*z) < 1) (hg : padicNorm p (c*g-e*b*z) < 1) :
    padicNorm p (c*(b*f-a*g)) < 1 := by
  let : Fact p.Prime := ⟨hp⟩
  rw [show c*(b*f-a*g) = b*(c*f-e*a*z)+(-a)*(c*g-e*b*z) by ring]
  apply lt_of_le_of_lt padicNorm.nonarchimedean
  rw [padicNorm.mul,padicNorm.mul,padicNorm.neg]
  exact max_lt ((mul_le_of_le_one_left (padicNorm.nonneg _) hb).trans_lt hf)
    ((mul_le_of_le_one_left (padicNorm.nonneg _) ha).trans_lt hg)

theorem cross_supported (hs : 3 ≤ s) (hst : s < t) (hj : 2 ≤ j) (hjs : j < (s+1)/2) :
    cross s t j ∈ rationalRing edge (2*j-2) := by
  intro d
  filter_upwards [translated hs hj hjs t d,translated (s := t) (by omega) hj (by omega) s d,
    small_cross_bound hs hst hj hjs d,(Tracks.const (amp s j)).integral,
    (Tracks.const (amp t j)).integral] with p hu hv h ha hb hp hd n hn
  by_cases hl : n < edge p
  · rw [before_cross _ _ _ _ _ hl]
    exact (h hp hd n hn).trans (by unfold allowance; split <;> omega)
  have hw := hv hp hd n hn
  rw [show X^edge p*H t*H s = X^edge p*H s*H t by ring] at hw
  rw [allowance,if_neg (by omega),cross,map_sub,coeff_C_mul,coeff_C_mul]
  have he := combine_lt hp (ha hp) (hb hp) (hu hp hd n hn) hw
  have ht := (scale_lt_iff hp (by omega : 0 < 2*j-1) _).mp he
  omega

end
end BinomialPowerSums.HalfBlocks
