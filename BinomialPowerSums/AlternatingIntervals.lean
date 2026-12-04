import BinomialPowerSums.ShiftedRows
import BinomialPowerSums.CompanionGrade
import Mathlib.Algebra.BigOperators.Intervals

/-! # The upper prime interval for alternating denominators

At `n < p ≤ 2n`, an odd prime occurs to exactly the first power in the row lcm.
Writing `2n=p+b`, the two surviving blocks in the signed deformation reduce to
an odd signed row, whose sum vanishes. This saves one power of `p` in every
positive even coefficient.
-/

namespace BinomialPowerSums.Companions

open Finset PowerSeries

noncomputable section

private theorem signed_sum_odd {b : ℕ} (hb : Odd b) (r : ℕ) :
    (∑ k ∈ range (b+1), (-1 : ℤ)^k * (b.choose k : ℤ)^r) = 0 := by
  have h := congrArg (PowerSeries.coeff (R := ℤ) 0)
    (row_reflection (-1) (by norm_num) r b (fun _ => (0 : ℤ)))
  simp only [PowerSeries.coeff_rescale, pow_zero, one_mul,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, map_intCast,
    constantCoeff_row, Int.cast_id, hb.neg_one_pow, neg_one_mul] at h
  omega

/-- Both Lucas blocks vanish when the residual row has odd length parameter. -/
theorem alternating_upper_residue_row (p b s : ℕ) (hp : p.Prime) (hb : b < p)
    (hodd : Odd b) (w : ℕ → ZMod p) (hw : ∀ i < p+b, i+1 ≠ p → w i = 0) :
    row (-1) (s+1) (p+b) w = 0 := by
  let : Fact p.Prime := ⟨hp⟩
  have hlo (k : ℕ) (hk : k < p) :
      ((p+b).choose k : PowerSeries (ZMod p)) = (b.choose k : PowerSeries (ZMod p)) := by
    have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := p+b) (k := k) (p := p)
    have hq : (p+b).choose k ≡ b.choose k [MOD p] := by
      simpa [Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hk, Nat.div_eq_of_lt hb,
        Nat.div_eq_of_lt hk, hp.pos] using h
    simpa using congrArg (PowerSeries.C (R := ZMod p)) ((ZMod.natCast_eq_natCast_iff _ _ _).2 hq)
  have hhi (k : ℕ) (hk : k < p) :
      ((p+b).choose (p+k) : PowerSeries (ZMod p)) = (b.choose k : PowerSeries (ZMod p)) := by
    have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := p+b) (k := p+k) (p := p)
    have hq : (p+b).choose (p+k) ≡ b.choose k [MOD p] := by
      simpa [Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hk, Nat.div_eq_of_lt hb,
        Nat.div_eq_of_lt hk, hp.pos] using h
    simpa using congrArg (PowerSeries.C (R := ZMod p)) ((ZMod.natCast_eq_natCast_iff _ _ _).2 hq)
  let f (k : ℕ) : PowerSeries (ZMod p) := (-1)^k * ((p+b).choose k : PowerSeries (ZMod p))^(s+1) *
    (side w k * side (fun i => -w i) (p+b-k))^(s+1)
  have hw' : ∀ i < p+b, i+1 ≠ p → -w i = 0 := fun i hi hn => by simp [hw i hi hn]
  have hs : (∑ k ∈ range (b+1),
      (-1 : PowerSeries (ZMod p))^k * (b.choose k : PowerSeries (ZMod p))^(s+1)) = 0 := by
    exact_mod_cast congrArg (Int.cast : ℤ → PowerSeries (ZMod p)) (signed_sum_odd hodd (s+1))
  have hsmall : (∑ k ∈ range p, f k) = 0 := by
    have hcut : ∑ k ∈ range p, f k = ∑ k ∈ range (b+1), f k := by
      symm
      apply sum_subset (range_mono hb)
      intro k hk hkb
      have hbk : b < k := by simp only [mem_range] at *; omega
      simp [f, hlo k (mem_range.mp hk), Nat.choose_eq_zero_of_lt hbk]
    rw [hcut]
    calc
      _ = (∑ k ∈ range (b+1), (-1 : PowerSeries (ZMod p))^k *
          (b.choose k : PowerSeries (ZMod p))^(s+1)) * geometric (-w (p-1))^(s+1) := by
        rw [Finset.sum_mul]
        apply sum_congr rfl
        intro k hk
        have hkb := mem_range_succ_iff.mp hk
        simp [f, hlo k (by omega), side_sparse hp.pos (by omega : k ≤ p+b) w hw,
          side_sparse hp.pos (Nat.sub_le _ _) _ hw', show ¬p ≤ k by omega, show p ≤ p+b-k by omega]
      _ = 0 := by rw [hs, zero_mul]
  have hlarge : (∑ k ∈ range (b+1), f (p+k)) = 0 := by
    calc
      _ = ((-1 : PowerSeries (ZMod p))^p *
          (∑ k ∈ range (b+1), (-1 : PowerSeries (ZMod p))^k *
            (b.choose k : PowerSeries (ZMod p))^(s+1))) * geometric (w (p-1))^(s+1) := by
        rw [Finset.mul_sum, Finset.sum_mul]
        apply sum_congr rfl
        intro k hk
        have hkb := mem_range_succ_iff.mp hk
        simp [f, pow_add, hhi k (by omega), side_sparse hp.pos (by omega : p+k ≤ p+b) w hw,
          side_sparse hp.pos (Nat.sub_le _ _) _ hw', show ¬p ≤ p+b-(p+k) by omega, mul_assoc]
      _ = 0 := by rw [hs, mul_zero, zero_mul]
  calc
    _ = ∑ k ∈ range (p+(b+1)), f k := by simp [row, f, Nat.add_assoc]
    _ = _ := by rw [sum_range_add, hsmall, hlarge, add_zero]

/-- One prime factor can be removed from the row-lcm clearing multiplier. -/
theorem alternating_upper_interval_den_dvd {n p j : ℕ} (s : ℕ)
    (hp : p.Prime) (hp2 : p ≠ 2) (hnp : n < p) (hpN : p ≤ 2*n) (hj : 0 < j) :
    (alternatingCompanion (s+1) j n).den ∣ (Nat.lcmUpto (2*n))^(2*j) / p := by
  let b := 2*n-p
  have hb : b < p := by dsimp [b]; omega
  have hrow : p+b = 2*n := by dsimp [b]; omega
  have hodd : Odd b := by
    obtain ⟨k, hk⟩ := hp.odd_of_ne_two hp2
    exact ⟨n-k-1, by omega⟩
  let M := Nat.lcmUpto (2*n)
  have hpM : p ∣ M := dvd_lcm (f := id) (mem_Icc.mpr ⟨hp.pos, hpN⟩ : p ∈ Icc 1 (2*n))
  let w (i : ℕ) : ℤ := (M/(i+1) : ℕ)
  let v (i : ℕ) : ZMod p := (M/(i+1) : ℕ)
  let g := (-1 : PowerSeries ℤ)^n * row (-1) (s+1) (2*n) w
  let z := PowerSeries.coeff (2*j) g
  have hscaled : (M:ℚ)^(2*j) * alternatingCompanion (s+1) j n = z := by
    have h := rescale_row_eq_integer (-1) (s+1) (2*n) M (fun _ hi => succ_dvd_rowLCM hi)
    have h' : PowerSeries.rescale (M : ℚ) (alternatingSeries (s+1) n) =
        PowerSeries.map (Int.castRingHom ℚ) g := by simp [alternatingSeries, g, h, w]
    simpa only [alternatingCompanion, PowerSeries.coeff_rescale, PowerSeries.coeff_map,
      Int.coe_castRingHom] using congrArg (PowerSeries.coeff (2*j)) h'
  have hw : ∀ i < p+b, i+1 ≠ p → v i = 0 := by
    intro i hi hn
    have hdiv := succ_dvd_rowLCM (N := 2*n) (i := i) (by omega)
    have hprod : p ∣ (M/(i+1))*(i+1) := by rwa [Nat.div_mul_cancel hdiv]
    apply (ZMod.natCast_eq_zero_iff _ _).mpr
    apply (hp.dvd_mul.mp hprod).resolve_right
    intro h
    exact hn (Nat.eq_of_dvd_of_lt_two_mul (by omega) h (by omega))
  have hred : PowerSeries.map (Int.castRingHom (ZMod p)) g = 0 := by
    have h0 := alternating_upper_residue_row p b s hp hb hodd v hw
    rw [hrow] at h0
    have hm : PowerSeries.map (Int.castRingHom (ZMod p)) (row (-1) (s+1) (2*n) w) =
        row (-1) (s+1) (2*n) v := by
      simp only [map_row, w, v, Int.coe_castRingHom, Int.cast_natCast]
    simp only [g, map_mul, map_pow, map_neg, map_one, hm, h0, mul_zero]
  have hz : (p : ℤ) ∣ z := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    simpa only [z, PowerSeries.coeff_map, Int.coe_castRingHom, map_zero] using
      congrArg (PowerSeries.coeff (2*j)) hred
  obtain ⟨u, hu⟩ := hz
  have hd : p ∣ M ^ (2*j) := hpM.trans (dvd_pow_self _ (by omega))
  have hcancel := Nat.mul_div_cancel' hd
  apply den_dvd_of_clear
  refine ⟨u, ?_⟩
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr hp.ne_zero : (p : ℚ) ≠ 0)
  rw [← mul_assoc, ← Nat.cast_mul, hcancel, Nat.cast_pow, hscaled, hu, Int.cast_mul, Int.cast_natCast]

/-- The upper-interval valuation bound in the manuscript. -/
theorem alternating_upper_interval_den_exponent {n p j : ℕ} (s : ℕ)
    (hp : p.Prime) (hp2 : p ≠ 2) (hnp : n < p) (hpN : p ≤ 2*n) (hj : 0 < j) :
    (alternatingCompanion (s+1) j n).den.factorization p ≤ 2*j-1 := by
  let M := Nat.lcmUpto (2*n)
  have hpM : p ∣ M := dvd_lcm (f := id) (mem_Icc.mpr ⟨hp.pos, hpN⟩ : p ∈ Icc 1 (2*n))
  have hM : M^ (2*j) ≠ 0 := pow_ne_zero _ (Nat.lcmUpto_ne_zero _)
  have hd : p ∣ M ^ (2*j) := hpM.trans (dvd_pow_self _ (by omega))
  have hpos := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hM) hd) hp.pos
  have hh := (Nat.factorization_le_iff_dvd (Rat.den_nz _) hpos.ne').mpr
    (alternating_upper_interval_den_dvd s hp hp2 hnp hpN hj) p
  have hlog : p.log (2*n) = 1 := Nat.log_eq_one_iff'.mpr ⟨hpN, by
    have := hp.two_le
    nlinarith⟩
  simpa only [Nat.factorization_div hd, Finsupp.tsub_apply, Nat.factorization_pow,
    Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, M, Nat.factorization_lcmUpto _ hp, hlog,
    hp.factorization_self, mul_one] using hh

/-- The saved prime factor persists after taking a rational linear combination
and the common denominator over a tail. The finite exceptional set comes only
from the coefficients of the combination. -/
theorem alternating_combination_upper_interval (s J : ℕ) (hJ : 0 < J) (c : ℕ → ℚ) :
    ∃ B : ℕ, ∀ p > B, p.Prime → ∀ N₀ N, N < p →
      ((Icc N₀ N).lcm (fun n => (∑ j ∈ range (J+1),
        c j * alternatingCompanion (s+1) j n).den)).factorization p ≤ 2*J-1 := by
  let C := ∏ j ∈ range (J+1), (c j).den
  have hC : 0 < C := prod_pos (fun j _ => (c j).den_pos)
  refine ⟨C+2, fun p hp hprime N₀ N hN => ?_⟩
  rw [Finset.factorization_lcm (fun _ _ => Rat.den_nz _)]
  apply Finset.sup_le
  intro n hn
  let f (j : ℕ) := c j * alternatingCompanion (s+1) j n
  have hNZ : ((range (J+1)).lcm fun j => (f j).den) ≠ 0 :=
    Finset.lcm_ne_zero_iff.mpr (fun _ _ => Rat.den_nz _)
  have hs := (Nat.factorization_le_iff_dvd (Rat.den_nz _) hNZ).mpr
    (Finset.Rat.den_sum_dvd_lcm_den (range (J+1)) f) p
  apply hs.trans
  rw [Finset.factorization_lcm (fun _ _ => Rat.den_nz _)]
  apply Finset.sup_le
  intro j hj
  let x := alternatingCompanion (s+1) j n
  have hmul := (Nat.factorization_le_iff_dvd (Rat.den_nz _) (mul_ne_zero (Rat.den_nz _) x.den_nz)).mpr
    (Rat.mul_den_dvd (c j) x) p
  apply hmul.trans
  rw [Nat.factorization_mul (c j).den_nz x.den_nz, Finsupp.add_apply]
  have hc : ¬p ∣ (c j).den := fun h => (by omega : ¬p ≤ C)
    (Nat.le_of_dvd hC (h.trans (dvd_prod_of_mem _ hj)))
  rw [Nat.factorization_eq_zero_of_not_dvd hc, zero_add]
  by_cases hj0 : j = 0
  · subst j
    simp [x]
  have hnp : n < p := (mem_Icc.mp hn).2.trans_lt hN
  by_cases hpn : p ≤ 2*n
  · have hu := alternating_upper_interval_den_exponent s hprime (by omega) hnp hpn (by omega : 0 < j)
    have hjJ := mem_range_succ_iff.mp hj
    exact hu.trans (by omega)
  · have hdiv : x.den ∣ (Nat.lcmUpto (2*n))^(2*j) := by
      apply den_dvd_of_clear
      simpa only [Nat.cast_pow] using alternatingCompanion_integral (s+1) j n
    have hh := (Nat.factorization_le_iff_dvd x.den_nz (pow_ne_zero _ (Nat.lcmUpto_ne_zero _))).mpr hdiv p
    simp [Nat.factorization_pow, Nat.factorization_lcmUpto _ hprime,
      Nat.log_of_lt (by omega : 2*n < p)] at hh
    omega

end

end BinomialPowerSums.Companions
