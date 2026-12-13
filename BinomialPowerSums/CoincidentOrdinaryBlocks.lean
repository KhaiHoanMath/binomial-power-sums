import BinomialPowerSums.CoincidentOrdinaryFirst
import BinomialPowerSums.SharedPrimeIndependence
import BinomialPowerSums.FullPrimeDirections
import BinomialPowerSums.HarmonicCoefficient

/-! # Two full-prime directions for cancelling ordinary companions -/

namespace BinomialPowerSums.Coincident.OrdinaryBlocks
open Finset Filter PowerSeries Companions ArithmeticTransfer PrimeJet SharedPrime FullPrimeBlocks
open scoped PowerSeries
noncomputable section

def α (s : ℕ) : ℚ := (2*(s+2).choose s:ℕ)
def β (s : ℕ) : ℚ := ordinaryCompanion (s+1) 1 2
def H (s : ℕ) : ℚ⟦X⟧ := mk (harmonicCorrection (s+1))

def A (s t : ℕ) : ℚ⟦X⟧ :=
  C ((first s 1:ℚ)*α t) * (F s*H t) - C ((first t 1:ℚ)*α s) * (F t*H s)

def γ (s t : ℕ) : ℚ := (first s 1:ℚ)*β t-(first t 1:ℚ)*β s

theorem first_alpha (s : ℕ) : (first s 1:ℚ) = 4*α s := by
  norm_num [first, α]

theorem alpha_formula (s : ℕ) : α s = (s+1:ℚ)*(s+2) := by
  have h := Nat.add_one_mul_choose_eq (s+1) 1
  simp only [Nat.choose_one_right] at h
  have he : 2*(s+2).choose s = (s+1)*(s+2) := by
    rw [Nat.choose_symm_add]
    nlinarith
  dsimp only [α]
  exact_mod_cast he

theorem beta_formula (s : ℕ) :
    β s = ((s+1:ℚ)*(5+9*(s+1)))/4+(s+1)*2^(s+1) := by
  have h := ordinaryCompanion_one_harmonic (s+1) 2
  norm_num [Finset.sum_range_succ, harmonicSquare, harmonic, reciprocalWeight] at h
  dsimp only [β]
  linear_combination h/2

theorem companion_one (s : ℕ) : ordinaryCompanion (s+1) 1 1 = α s := by
  simp only [ordinaryCompanion, ordinarySeries, row, Nat.mul_one]
  simp [Finset.sum_range_succ, side, reciprocalWeight,
    coeff_geometric_pow, α]
  ring

private theorem norm_le_den_power {p : ℕ} (hp : p.Prime) (x : ℚ) :
    padicNorm p x ≤ (p:ℚ)^(denExponent p x) := by
  by_cases hx : x=0
  · subst x; simp [denExponent]
  rw [padicNorm.eq_zpow_of_nonzero hx, ← zpow_natCast, denExponent,
    Nat.factorization_def _ hp, padicValRat_def]
  exact zpow_le_zpow_right₀ (by exact_mod_cast hp.one_lt.le) (by omega)

theorem W_safe (s t : ℕ) : Safe (W s t 1) := by
  filter_upwards [eventually_gt_atTop 2] with p ho hp
  let : Fact p.Prime := ⟨hp⟩
  constructor
  · intro n hn
    exact (norm_le_den_power hp _).trans_eq (by rw [W_before s t 1 hp hn, pow_zero])
  · intro n hn
    have hd := W_drop s t hp ho (by decide : 0 < 1) hn
    have he : padicNorm p (coeff n (W s t 1)) ≤ (p:ℚ) := by
      exact (norm_le_den_power hp _).trans (by
        simpa only [pow_one] using pow_le_pow_right₀
          (by exact_mod_cast hp.one_lt.le : (1:ℚ) ≤ p) (show denExponent p _ ≤ 1 by omega))
    rw [w, padicNorm.mul, padicNorm.padicNorm_p_of_prime]
    calc (p:ℚ)⁻¹*padicNorm p (coeff n (W s t 1)) ≤ (p:ℚ)⁻¹*(p:ℚ) :=
        mul_le_mul_of_nonneg_left he (by positivity)
      _ = 1 := inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hp.ne_zero)

theorem F_const (s : ℕ) : Both (F s) 0 0 := by
  apply Both.const
  intro d
  filter_upwards [] with p _ _ n _
  simp [F, denExponent, allowance]

private theorem cleared_norm {p M : ℕ} (hp : p.Prime) (hM : ¬p ∣ M) {x : ℚ}
    (h : ∃ z : ℤ, (M:ℚ)*x=z) : padicNorm p x ≤ 1 := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨z,hz⟩ := h
  have hh := padicNorm.of_int (p := p) z
  rwa [← hz, padicNorm.mul, (padicNorm.nat_eq_one_iff _).mpr hM, one_mul] at hh

theorem H_safe (s : ℕ) : Safe (H s) := by
  filter_upwards [eventually_gt_atTop 2] with p ho hp
  let : Fact p.Prime := ⟨hp⟩
  have hbefore (n : ℕ) (hn : n < p) : padicNorm p (coeff n (H s)) ≤ 1 := by
    rw [H, coeff_mk]
    apply cleared_norm hp (M := Nat.lcmUpto n)
    · intro hd
      have hh := hp.factorization_pos_of_dvd (Nat.lcmUpto_ne_zero n) hd
      rw [Nat.factorization_lcmUpto n hp, Nat.log_of_lt hn] at hh
      exact hh.false
    · exact harmonicCorrection_integral (s+1) n
  constructor
  · intro n hn
    exact hbefore n hn
  · intro n hn
    change n < 2*p at hn
    simp only [w, H, coeff_mk]
    by_cases hb : n < p
    · rw [padicNorm.mul]
      exact mul_le_one₀ (padicNorm.of_nat _) (padicNorm.nonneg _) (by
        simpa only [H, coeff_mk] using hbefore n hb)
    let M := Nat.lcmUpto n
    let D := M/p
    have hpM : p ∣ M := Finset.dvd_lcm (f := id)
      (mem_Icc.mpr ⟨hp.pos, by omega⟩ : p ∈ Icc 1 n)
    have hD : ¬p ∣ D := by
      have h := primePower_lcm_unit (a := 1) (N := n) hp (by simpa only [pow_one] using le_of_not_gt hb) (by
        rw [show 1+1=2 by rfl]; nlinarith)
      simpa only [pow_one] using h
    apply cleared_norm hp hD
    obtain ⟨z,hz⟩ := harmonicCorrection_integral (s+1) n
    refine ⟨z, ?_⟩
    rw [show (D:ℚ)*((p:ℚ)*harmonicCorrection (s+1) n) =
      ((p*D:ℕ):ℚ)*harmonicCorrection (s+1) n by push_cast; ring,
      Nat.mul_div_cancel' hpM]
    exact hz

theorem H_first (s : ℕ) : First (H s) (C (s+1:ℚ)*F s) := by
  refine ⟨H_safe s, ?_⟩
  intro n
  simpa only [w, m, pow_one, one_mul, H, coeff_mk, coeff_C_mul, F,
    Nat.cast_add, Nat.cast_one] using harmonicCorrection_tracks (s+1) n (Nat.succ_pos s)

theorem C_const (q : ℚ) : Both (C q) 0 0 := by
  apply Both.const
  intro d
  filter_upwards [eventually_gt_atTop q.den] with p hlarge hp _ n _
  have hd : ¬p ∣ q.den := fun hh ↦ hlarge.not_ge (Nat.le_of_dvd q.den_pos hh)
  by_cases hn : n=0
  · subst n
    simp only [coeff_zero_C, denExponent, Nat.factorization_eq_zero_of_not_dvd hd]
    exact Nat.zero_le _
  · simp [coeff_C, hn, denExponent]

def δ (s t : ℕ) : ℚ :=
  (first s 1:ℚ)*α t*(t+1)-(first t 1:ℚ)*α s*(s+1)

theorem A_zero (s t : ℕ) : coeff 0 (A s t) = 0 := by
  simp [A, H, F, harmonicCorrection, harmonicRow]

theorem A_one (s t : ℕ) : coeff 1 (A s t) = δ s t := by
  simp only [A, map_sub, coeff_C_mul, coeff_one_mul]
  norm_num [H, F, harmonicCorrection, harmonicRow, Finset.sum_range_succ,
    reciprocalWeight, δ, ← coeff_zero_eq_constantCoeff_apply]

theorem A_first (s t : ℕ) : First (A s t) (C (δ s t)*(F s*F t)) := by
  have hs := (C_const ((first s 1:ℚ)*α t)).toFirst.mul
    ((F_const s).toFirst.mul (H_first t))
  have ht := (C_const ((first t 1:ℚ)*α s)).toFirst.mul
    ((F_const t).toFirst.mul (H_first s))
  have hh := hs.add ((C_const (-1)).toFirst.mul ht)
  convert hh using 1
  · simp only [A, map_neg, map_one]
    ring
  · simp only [δ, map_sub, map_mul, map_add, map_natCast, map_one,
      map_neg, zero_mul, zero_add]
    ring

def errorFirst (s p : ℕ) : ℚ⟦X⟧ := C (p:ℚ)*U s 1 -
  (C (α s/(p:ℚ))*(X^p*F s) + C (α s)*(X^p*H s))

theorem errorFirst_small (s p n : ℕ) (hp : p.Prime) (ho : 2 < p)
    (hs : 1 ≤ s) (hn : n < 2*p) : padicNorm p (coeff n (errorFirst s p)) < 1 := by
  let : Fact p.Prime := ⟨hp⟩
  rw [errorFirst, map_sub, map_add, coeff_C_mul, coeff_C_mul, coeff_C_mul,
    coeff_X_pow_mul', coeff_X_pow_mul']
  by_cases hnp : n < p
  · rw [if_neg hnp.not_ge, if_neg hnp.not_ge, mul_zero, mul_zero, add_zero, sub_zero]
    have hu : padicNorm p (coeff n (U s 1)) ≤ 1 :=
      (norm_le_den_power hp _).trans_eq (by rw [before s 1 hp hnp, pow_zero])
    rw [padicNorm.mul]
    exact (mul_le_of_le_one_right (padicNorm.nonneg _) hu).trans_lt (w_small hp)
  rw [if_pos (by omega), if_pos (by omega), U, F, H, coeff_mk, coeff_mk, coeff_mk]
  have h := ordinary_next_prime s 1 (n-p) p hp ho (by omega) hs (by decide)
  rw [Nat.add_sub_of_le (by omega : p ≤ n)] at h
  simpa only [show 2*1-1=1 by decide, pow_one, α, sub_sub] using h

theorem W_first (s t : ℕ) (hs : 1 ≤ s) (ht : 1 ≤ t) :
    First (W s t 1) (A s t) := by
  refine ⟨W_safe s t, ?_⟩
  intro n
  filter_upwards [eventually_gt_atTop (n+2)] with p hlarge hp
  let : Fact p.Prime := ⟨hp⟩
  have hprod (a b : ℕ) (hb : 1 ≤ b) : padicNorm p (coeff (p+n)
      (C (first a 1:ℚ)*(F a*errorFirst b p))) < 1 := by
    rw [coeff_C_mul, padicNorm.mul]
    apply lt_of_le_of_lt (mul_le_of_le_one_left (padicNorm.nonneg _) (padicNorm.of_nat _))
    rw [coeff_mul]
    apply padicNorm.sum_lt' _ zero_lt_one
    rintro ⟨i,j⟩ hij
    have he := mem_antidiagonal.mp hij
    simp only [F, coeff_mk, padicNorm.mul]
    exact (mul_le_of_le_one_left (padicNorm.nonneg _) (padicNorm.of_nat _)).trans_lt
      (errorFirst_small b p j hp (by omega) hb (by omega))
  have hident : C (p:ℚ)*W s t 1-X^p*A s t =
      C (first s 1:ℚ)*(F s*errorFirst t p)-C (first t 1:ℚ)*(F t*errorFirst s p) := by
    simp only [W, errorFirst, A, first_alpha, div_eq_mul_inv, map_mul]
    ring
  have hh := padicNorm.sub.trans_lt (max_lt (hprod s t ht) (hprod t s hs))
  rw [← map_sub, ← hident, map_sub, coeff_C_mul, coeff_X_pow_mul',
    if_pos (by omega), Nat.add_sub_cancel_left] at hh
  simpa only [w, m, pow_one, one_mul] using hh

def error (s p : ℕ) : ℚ⟦X⟧ := C ((p:ℚ)^2)*U s 1 -
  (C (α s)*(X^p*F s) + C (β s-2*α s)*(X^(2*p)*F s))

theorem seed_prime (s p b : ℕ) (hp : p.Prime) (hb : b < p) :
    padicNorm p ((ordinary (s+1) (p+b):ℚ)-2*(ordinary (s+1) b:ℚ)) < 1 := by
  let : Fact p.Prime := ⟨hp⟩
  have hc : (ordinary (s+1) (p+b):ZMod p)=2*(ordinary (s+1) b:ZMod p) := by
    have he : ordinary (s+1) 1 = 2 := by simp [ordinary, Finset.sum_range_succ]
    simpa only [mul_one, Nat.succ_eq_add_one, he, Nat.cast_ofNat] using
      ordinary_lucas hp (Nat.succ_pos s) 1 b hb
  have hd : (p:ℤ) ∣ (ordinary (s+1) (p+b):ℤ)-2*(ordinary (s+1) b:ℤ) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simpa only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat, sub_eq_zero] using hc
  simpa only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat] using
    (padicNorm.int_lt_one_iff _).mpr hd

theorem error_small (s p n : ℕ) (hp : p.Prime) (ho : 3 < p) (hn : n < 3*p) :
    padicNorm p (coeff n (error s p)) < 1 := by
  let : Fact p.Prime := ⟨hp⟩
  rw [error, map_sub, map_add, coeff_C_mul, coeff_C_mul, coeff_C_mul,
    coeff_X_pow_mul', coeff_X_pow_mul']
  by_cases hnp : n < p
  · rw [if_neg hnp.not_ge, if_neg (by omega), mul_zero, mul_zero, add_zero, sub_zero]
    have hu : padicNorm p (coeff n (U s 1)) ≤ 1 :=
      (norm_le_den_power hp _).trans_eq (by rw [before s 1 hp hnp, pow_zero])
    have hsmall : padicNorm p (p:ℚ) < 1 := w_small hp
    have hpp : padicNorm p (p:ℚ)*padicNorm p (p:ℚ) < 1 :=
      (mul_le_of_le_one_right (padicNorm.nonneg (p:ℚ)) hsmall.le).trans_lt hsmall
    rw [sq, padicNorm.mul, padicNorm.mul]
    exact (mul_le_of_le_one_right (mul_nonneg (padicNorm.nonneg (p:ℚ))
      (padicNorm.nonneg (p:ℚ))) hu).trans_lt hpp
  rw [if_pos (by omega)]
  by_cases hn2 : n < 2*p
  · rw [if_neg hn2.not_ge, mul_zero, add_zero, U, F, coeff_mk, coeff_mk]
    have h := ordinary_digit p 1 (n-p) s 2 hp (by omega) (by omega) (by
      rw [mul_one, Nat.add_sub_of_le (by omega : p ≤ n)]
      nlinarith)
    rw [mul_one, Nat.add_sub_of_le (by omega : p ≤ n)] at h
    change padicNorm p ((p:ℚ)^2*ordinaryCompanion (s+1) 1 n -
      (ordinary (s+1) (n-p):ℚ)*ordinaryCompanion (s+1) 1 1) < 1 at h
    simpa only [companion_one, mul_comm] using h
  rw [if_pos (by omega)]
  simp only [U, F, coeff_mk]
  have h := ordinary_digit p 2 (n-2*p) s 2 hp (by omega) (by omega) (by
    rw [Nat.mul_comm p 2, Nat.add_sub_of_le (by omega : 2*p ≤ n)]
    nlinarith)
  rw [Nat.mul_comm p 2, Nat.add_sub_of_le (by omega : 2*p ≤ n)] at h
  have he := seed_prime s p (n-2*p) hp (by omega)
  have he' : padicNorm p (α s*((ordinary (s+1) (p+(n-2*p)):ℚ)-
      2*(ordinary (s+1) (n-2*p):ℚ))) < 1 := by
    rw [padicNorm.mul]
    exact (mul_le_of_le_one_left (padicNorm.nonneg _) (padicNorm.of_nat _)).trans_lt he
  have hh := padicNorm.sub.trans_lt (max_lt h he')
  convert hh using 1
  congr 1
  rw [show p+(n-2*p)=n-p by omega]
  congr 1
  change _ = (p:ℚ)^2*ordinaryCompanion (s+1) 1 n -
    (ordinary (s+1) (n-2*p):ℚ)*β s - _
  ring

theorem W_second (s t : ℕ) : AtBlock 2 (W s t 1) (C (γ s t)*(F s*F t)) := by
  intro n
  filter_upwards [eventually_gt_atTop (n+3)] with p hlarge hp
  let : Fact p.Prime := ⟨hp⟩
  have hprod (a b : ℕ) : padicNorm p (coeff (2*p+n)
      (C (first a 1:ℚ)*(F a*error b p))) < 1 := by
    rw [coeff_C_mul, padicNorm.mul]
    apply lt_of_le_of_lt (mul_le_of_le_one_left (padicNorm.nonneg _) (padicNorm.of_nat _))
    rw [coeff_mul]
    apply padicNorm.sum_lt' _ zero_lt_one
    rintro ⟨i,j⟩ hij
    have he := mem_antidiagonal.mp hij
    simp only [F, coeff_mk, padicNorm.mul]
    exact (mul_le_of_le_one_left (padicNorm.nonneg _) (padicNorm.of_nat _)).trans_lt
      (error_small b p j hp (by omega) (by omega))
  have hident : C ((p:ℚ)^2)*W s t 1-X^(2*p)*(C (γ s t)*(F s*F t)) =
      C (first s 1:ℚ)*(F s*error t p)-C (first t 1:ℚ)*(F t*error s p) := by
    simp only [W, error, γ, first_alpha, map_sub, map_mul]
    ring
  have hh := padicNorm.sub.trans_lt (max_lt (hprod s t) (hprod t s))
  rw [← map_sub, ← hident, map_sub, coeff_C_mul, coeff_X_pow_mul',
    if_pos (by omega), Nat.add_sub_cancel_left] at hh
  simpa only [w, m] using hh

theorem W_both (s t : ℕ) (hs : 1 ≤ s) (ht : 1 ≤ t) :
    Both (W s t 1) (A s t) (C (γ s t)*(F s*F t)) :=
  ⟨W_first s t hs ht, W_second s t⟩

theorem W_directions (s t : ℕ) (hs : 1 ≤ s) (ht : 1 ≤ t) :
    Directions (W s t 1) (A s t) (C (2*γ s t-δ s t)*(F s*F t)) := by
  refine ⟨_, _, W_both s t hs ht, A_first s t, ?_⟩
  simp only [map_sub, map_mul, map_ofNat]
  ring

end
end BinomialPowerSums.Coincident.OrdinaryBlocks
