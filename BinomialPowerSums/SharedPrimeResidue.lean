import BinomialPowerSums.ShiftedLifting
import BinomialPowerSums.AlternatingReduction

/-!
# Two prime blocks in the ordinary deformation

For a companion of weight `2*j`, the coefficients with indices in `[p,2*p)`
have a common residue pattern, up to a scalar. At the next endpoint the
rescaled coefficient is governed by the second ordinary row. This gives
a second invariant for comparing different exponents at the same weight.
-/

namespace BinomialPowerSums.Companions

open Finset PowerSeries

noncomputable section

/-- Contraction of an ordinary row on a sparse system of weights. -/
theorem contracted_ordinary_row (p N s : ℕ) (hp : p.Prime)
    (w : ℕ → ZMod p) (hw : ∀ i < p*N, ¬p ∣ i+1 → w i = 0) :
    row 1 (s+1) (p*N) w = row 1 (s+1) N (fun i => w (p*(i+1)-1)) := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  let f (k : ℕ) : PowerSeries (ZMod p) := ((p*N).choose k : PowerSeries (ZMod p))^(s+1) *
    (side w k * side (fun i => -w i) (p*N-k))^(s+1)
  have hsub : (range (N+1)).image (p*·) ⊆ range (p*N+1) := by
    intro x hx
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hx
    exact mem_range_succ_iff.mpr (Nat.mul_le_mul_left p (mem_range_succ_iff.mp hk))
  have hsum : (∑ k ∈ range (p*N+1), f k) = ∑ k ∈ range (N+1), f (p*k) := by
    rw [← Finset.sum_image (s := range (N+1)) (g := (p*·)) (f := f)
      (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hp.pos h)]
    symm
    apply Finset.sum_subset hsub
    intro k hk hnot
    have hn : ¬p ∣ k := by
      rintro ⟨t, rfl⟩
      exact hnot (mem_image.mpr ⟨t, mem_range_succ_iff.mpr
        (Nat.le_of_mul_le_mul_left (mem_range_succ_iff.mp hk) hp.pos), rfl⟩)
    have hh := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := p*N) (k := k) (p := p)
    have hmod : 0 < k % p := Nat.pos_of_ne_zero (fun h => hn (Nat.dvd_of_mod_eq_zero h))
    have hd : p ∣ (p*N).choose k :=
      Nat.modEq_zero_iff_dvd.mp (by simpa [Nat.choose_eq_zero_of_lt hmod] using hh)
    have hc : ((p*N).choose k : PowerSeries (ZMod p)) = 0 := by
      simpa using congrArg (PowerSeries.C (R := ZMod p)) ((ZMod.natCast_eq_zero_iff _ _).2 hd)
    simp [f, hc]
  have hleft : row 1 (s+1) (p*N) w = ∑ k ∈ range (p*N+1), f k := by
    simp [row, f]
  rw [hleft, hsum]
  unfold row
  apply Finset.sum_congr rfl
  intro k hk
  have hk' := mem_range_succ_iff.mp hk
  have hpk := Nat.mul_le_mul_left p hk'
  have hpk' := Nat.mul_le_mul_left p (Nat.sub_le N k)
  have hbin : ((p*N).choose (p*k) : PowerSeries (ZMod p)) = (N.choose k : PowerSeries (ZMod p)) := by
    have hq := (ZMod.natCast_eq_natCast_iff _ _ _).mpr
      (Choose.choose_mul_mul_modEq_choose_nat (p := p) (a := N) (b := k))
    simpa using congrArg (PowerSeries.C (R := ZMod p)) hq
  have hpos := contracted_side p k hp.pos w (fun i hi => hw i (hi.trans_le hpk))
  have hneg := contracted_side p (N-k) hp.pos (fun i => -w i)
    (fun i hi hn => by simp [hw i (hi.trans_le hpk') hn])
  simp only [f, one_pow, one_mul, hbin, ← Nat.mul_sub_left_distrib, hpos, hneg,
    Int.cast_pow, Int.cast_natCast]

/-- The second ordinary residue with an integral normalization. -/
def secondNumerator (r j : ℕ) : ℤ :=
  PowerSeries.coeff (2*j) (row 1 r 2 (fun i => ((2/(i+1) : ℕ) : ℤ)))

/-- At `2*p`, the rescaled coefficient reduces to the second row.
The factor of two in the scaling keeps the residue integral. -/
theorem ordinaryCompanion_twice_prime (p s j : ℕ) (hp : p.Prime) (ho : 2 < p) :
    padicNorm p ((2*(p:ℚ))^(2*j) * ordinaryCompanion (s+1) j (2*p) -
      secondNumerator (s+1) j) < 1 := by
  let M := Nat.lcmUpto (2*p)
  let Q := M/(2*p)
  have h2p : 0 < 2*p := by omega
  have hd : 2*p ∣ M := Finset.dvd_lcm (f := id) (mem_Icc.mpr ⟨h2p, le_rfl⟩ : 2*p ∈ Icc 1 (2*p))
  have hPM : p ∣ M := (dvd_mul_left p 2).trans hd
  have hfirst : M / p = 2*Q := by
    apply Nat.eq_of_mul_eq_mul_left hp.pos
    rw [Nat.mul_div_cancel' hPM]
    calc
      M = 2*p*Q := (Nat.mul_div_cancel' hd).symm
      _ = _ := by ring
  have hu : ¬p ∣ Q := by
    have h := primePower_lcm_unit (a := 1) (N := 2*p) hp
      (by simp; omega) (by rw [pow_succ, pow_one]; exact Nat.mul_lt_mul_of_pos_right ho hp.pos)
    rw [pow_one] at h
    exact fun hq => h (by rw [hfirst]; exact dvd_mul_of_dvd_right hq 2)
  let w (i : ℕ) : ℤ := (M/(i+1) : ℕ)
  let v (i : ℕ) : ZMod p := (M/(i+1) : ℕ)
  let g := row 1 (s+1) (2*p) w
  rw [← Nat.cast_ofNat (n := 2) (R := ℚ), ← Nat.cast_mul]
  apply norm_lt_one_of_unit_scaled_residue hp hu (z := PowerSeries.coeff (2*j) g)
  · have h := rescale_row_eq_integer 1 (s+1) (2*p) M (fun _ hi => succ_dvd_rowLCM hi)
    have h' : PowerSeries.rescale (M : ℚ) (ordinarySeries (s+1) (2*p)) =
        PowerSeries.map (Int.castRingHom ℚ) g := by simp [ordinarySeries, g, h, w]
    rw [show 2*p*Q = M from Nat.mul_div_cancel' hd]
    simpa only [ordinaryCompanion, PowerSeries.coeff_rescale, PowerSeries.coeff_map,
      Int.coe_castRingHom] using congrArg (PowerSeries.coeff (2*j)) h'
  · have hrow : p*2 = 2*p := Nat.mul_comm _ _
    have hw : ∀ i < p*2, ¬p ∣ i+1 → v i = 0 := by
      intro i hi hn
      apply (ZMod.natCast_eq_zero_iff _ _).2
      exact primePower_lcm_weight_vanishes (a := 1) hp
        (by rw [pow_one]; omega) (by omega) (by rwa [pow_one])
    have ha : row 1 (s+1) (2*p) v =
        PowerSeries.rescale (Q : ZMod p) (row 1 (s+1) 2 (fun i => ((2/(i+1) : ℕ) : ZMod p))) := by
      rw [← hrow, contracted_ordinary_row p 2 s hp v hw, rescale_row]
      apply row_congr_weights
      intro i hi
      interval_cases i
      · simp [v, Nat.sub_add_cancel hp.pos, hfirst]
        ring
      · simp [v, Nat.sub_add_cancel h2p, hrow, Q]
    have red : PowerSeries.map (Int.castRingHom (ZMod p)) g =
        PowerSeries.rescale (Q : ZMod p)
          (PowerSeries.map (Int.castRingHom (ZMod p))
            (row 1 (s+1) 2 (fun i => ((2/(i+1) : ℕ) : ℤ)))) := by
      simpa only [g, map_row, w, v, Int.coe_castRingHom, Int.cast_natCast] using ha
    simpa only [PowerSeries.coeff_map, PowerSeries.coeff_rescale,
      Int.coe_castRingHom, secondNumerator] using congrArg (PowerSeries.coeff (2*j)) red

end

end BinomialPowerSums.Companions
