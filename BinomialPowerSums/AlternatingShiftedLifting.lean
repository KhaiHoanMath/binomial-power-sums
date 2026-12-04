import BinomialPowerSums.SeedPositivity
import BinomialPowerSums.ShiftedLifting
import BinomialPowerSums.AlternatingShiftedRows

/-! # Lifting the three blocks in a shifted alternating row -/

namespace BinomialPowerSums.Companions

open Finset PowerSeries

noncomputable section

private theorem shifted_top_unit {p b : ℕ} (hp : p.Prime) (ho : 2 < p) (hb : 2*b < p) :
    ¬p ∣ Nat.lcmUpto (2*(p+b))/(2*p) := by
  have h2 : 0 < 2*p := by omega
  have hN : 0 < 2*(p+b) := by omega
  have hd : 2*p ∣ Nat.lcmUpto (2*(p+b)) := Finset.dvd_lcm (f := id)
    (mem_Icc.mpr ⟨h2, by omega⟩ : 2*p ∈ Icc 1 (2*(p+b)))
  have hpos := Nat.div_pos (Nat.le_of_dvd (Nat.lcmUpto_pos _) hd) h2
  have hlog : p.log (2*(p+b)) = 1 :=
    (Nat.log_eq_iff (.inr ⟨hp.one_lt, hN.ne'⟩)).2 ⟨by simp; omega, by
      calc 2 * (p + b) < 3 * p := by omega
           _ ≤ p^(1+1) := by simpa [pow_two] using Nat.mul_le_mul_right p ho⟩
  have hn2 : ¬p ∣ 2 := fun h => ho.not_ge (Nat.le_of_dvd (by decide : 0 < 2) h)
  intro h
  have hc := hp.factorization_pos_of_dvd hpos.ne' h
  simp [Nat.factorization_div hd, Finsupp.tsub_apply, Nat.factorization_lcmUpto _ hp,
    hlog, Nat.factorization_mul (by decide : 2 ≠ 0) hp.pos.ne', Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hn2, hp.factorization_self] at hc

private theorem alternating_residue_of_row (p b s j : ℕ) (hp : p.Prime) (ho : 2 < p)
    (hb : 2*b < p)
    (hrow : ∀ w : ℕ → ZMod p, (∀ i < 2*(p+b), ¬p ∣ i+1 → w i = 0) →
      row (-1) (s+1) (2*(p+b)) w =
        ((∑ k ∈ range (2*b+1), (-1 : ℤ)^k * ((2*b).choose k : ℤ)^(s+1) : ℤ) :
          PowerSeries (ZMod p)) * row (-1) (s+1) 2 (fun i => w (p*(i+1)-1))) :
    padicNorm p ((p:ℚ)^(2*j) * alternatingCompanion (s+1) j (p+b) -
      alternatingCompanion (s+1) j 1 * (alternating (s+1) b : ℚ)) < 1 := by
  let : Fact p.Prime := ⟨hp⟩
  let M := Nat.lcmUpto (2*(p+b))
  let D := M/(2*p)
  let w (i : ℕ) : ℤ := (M/(i+1) : ℕ)
  let v (i : ℕ) : ZMod p := (M/(i+1) : ℕ)
  let g := (-1 : PowerSeries ℤ)^(p+b) * row (-1) (s+1) (2*(p+b)) w
  let A := ∑ k ∈ range (2*b+1), (-1 : ℤ)^k * ((2*b).choose k : ℤ)^(s+1)
  let S := -(row (-1) (s+1) 2 (fun i => ((2/(i+1) : ℕ) : ℤ)))
  have h2p : 0 < 2*p := by omega
  have hd : 2*p ∣ M := Finset.dvd_lcm (f := id)
    (mem_Icc.mpr ⟨h2p, by omega⟩ : 2*p ∈ Icc 1 (2*(p+b)))
  have hpM : p ∣ M := (dvd_mul_left p 2).trans hd
  have hM : M = 2*p*D := (Nat.mul_div_cancel' hd).symm
  have hfirst : M/p = 2*D := by
    apply Nat.eq_of_mul_eq_mul_left hp.pos
    rw [Nat.mul_div_cancel' hpM]
    calc M = 2*p*D := hM
         _ = _ := by ring
  have hs : (M:ℚ)^(2*j) * alternatingCompanion (s+1) j (p+b) = coeff (2*j) g := by
    have h := rescale_row_eq_integer (-1) (s+1) (2*(p+b)) M (fun _ hi => succ_dvd_rowLCM hi)
    have hh : PowerSeries.rescale (M : ℚ) (alternatingSeries (s+1) (p+b)) =
        PowerSeries.map (Int.castRingHom ℚ) g := by simp [alternatingSeries, g, h, w]
    simpa only [alternatingCompanion, coeff_rescale, coeff_map, Int.coe_castRingHom] using
      congrArg (coeff (2*j)) hh
  have hw : ∀ i < 2*(p+b), ¬p ∣ i+1 → v i = 0 := by
    intro i hi hn
    have hi' := succ_dvd_rowLCM (N := 2*(p+b)) (i := i) hi
    have hh : p ∣ (M/(i+1))*(i+1) := by rwa [Nat.div_mul_cancel hi']
    exact (ZMod.natCast_eq_zero_iff _ _).2 ((hp.dvd_mul.mp hh).resolve_right hn)
  have hcontract : row (-1) (s+1) 2 (fun i => v (p*(i+1)-1)) =
      PowerSeries.rescale (D : ZMod p) (row (-1) (s+1) 2 (fun i => ((2/(i+1) : ℕ) : ZMod p))) := by
    rw [rescale_row]
    apply row_congr_weights
    intro i hi
    interval_cases i
    · simp [v, Nat.sub_add_cancel hp.pos, hfirst]
      ring
    · simp [v, Nat.sub_add_cancel h2p, Nat.mul_comm p 2, D]
  have hm : PowerSeries.map (Int.castRingHom (ZMod p)) (row (-1) (s+1) (2*(p+b)) w) =
      row (-1) (s+1) (2*(p+b)) v := by
    simp only [map_row, w, v, Int.coe_castRingHom, Int.cast_natCast]
  have red : PowerSeries.map (Int.castRingHom (ZMod p)) g =
      PowerSeries.C (alternating (s+1) b : ZMod p) *
        PowerSeries.rescale (D : ZMod p) (PowerSeries.map (Int.castRingHom (ZMod p)) S) := by
    rw [show g = (-1 : PowerSeries ℤ)^(p+b) * row (-1) (s+1) (2*(p+b)) w from rfl,
      map_mul, map_pow, map_neg, map_one, hm, hrow v hw, hcontract, pow_add,
      (hp.odd_of_ne_two (by omega)).neg_one_pow]
    change _ * ((A : PowerSeries (ZMod p)) * _) = _
    have hA : (A : PowerSeries (ZMod p)) = PowerSeries.C (A : ZMod p) := by simp
    rw [hA]
    change _ = PowerSeries.C ((((-1 : ℤ)^b * A : ℤ) : ZMod p)) * _
    simp only [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, map_mul, map_pow,
      map_neg, map_one, S, map_row, Int.coe_castRingHom, Int.cast_natCast]
    ring
  have hr := congrArg (coeff (2*j)) red
  have hy : ((coeff (2*j) g : ℤ) : ZMod p) =
      (D:ZMod p)^(2*j) * ((seedNumerator (s+1) j * alternating (s+1) b : ℤ) : ZMod p) := by
    simp only [coeff_map, Int.coe_castRingHom, coeff_C_mul, coeff_rescale] at hr
    rw [hr, Int.cast_mul]
    change _ = _ * (((coeff (2*j) S : ℤ) : ZMod p) * _)
    ring
  have hx : ((p*D : ℕ) : ℚ)^(2*j) * ((2:ℚ)^(2*j) * alternatingCompanion (s+1) j (p+b)) =
      coeff (2*j) g := by
    rw [← hs, hM]
    simp only [Nat.cast_mul, Nat.cast_ofNat, mul_pow]
    ring
  have ht := norm_lt_one_of_scaled_residue hp (shifted_top_unit hp ho hb) hx hy
  have hb' : ¬ p ∣ 2 := fun h => ho.not_ge (Nat.le_of_dvd (by decide : 0 < 2) h)
  have hu : padicNorm p ((2:ℚ)^(2*j)) = 1 := by
    simpa using (padicNorm.nat_eq_one_iff (2^(2*j))).2
      (fun h => hb' (hp.dvd_of_dvd_pow h))
  rw [Int.cast_mul, ← seedNumerator_spec] at ht
  rw [← one_mul (padicNorm p _), ← hu, ← padicNorm.mul]
  convert ht using 2
  ring

/-- Shifted odd primes recover the first-row seed times the original
alternating sum. The exceptional bound is independent of the companion. -/
theorem alternatingCompanion_tracks (s j b : ℕ) :
    ArithmeticTransfer.Tracks
      (fun p => (p:ℚ)^(2*j) * alternatingCompanion (s+1) j (p+b))
      (alternatingCompanion (s+1) j 1 * (alternating (s+1) b : ℚ)) := by
  filter_upwards [Filter.eventually_ge_atTop (2*b+3)] with p h hp
  have ho : 2 < p := by omega
  have hb : 2*b < p := by omega
  exact alternating_residue_of_row p b s j hp ho hb
    (alternating_shifted_row p b s hp (by omega) hb)

private theorem weight_strict (q : ℕ) : StrictMono (fun j : Fin q => 2*j.val) := by
  intro i j hij
  have h : i.val < j.val := hij
  change 2*i.val < 2*j.val
  omega

private theorem seed_ne_zero (s : ℕ) (j : Fin ((s+1)/2)) :
    alternatingCompanion (s+1) j.val 1 ≠ 0 := by
  have hj := j.isLt
  exact (alternatingCompanion_seed_pos s j.val (by omega)).ne'

/-- Complex linear independence of the alternating companion germs throughout
the range of Theorem 1.2.1. -/
theorem alternatingCompanion_linearIndependent (s : ℕ) :
    LinearIndependent ℂ (fun j : Fin ((s+1)/2) =>
      ((fun n => (alternatingCompanion (s+1) j.val n : ℂ)) :
        Filter.Germ (Filter.atTop : Filter ℕ) ℂ)) := by
  exact ArithmeticTransfer.linearIndependent_germs (fun n => (alternating (s+1) n : ℚ))
    (fun (j : Fin ((s+1)/2)) n => alternatingCompanion (s+1) j.val n)
    (fun j => 2*j.val) (fun j => alternatingCompanion (s+1) j.val 1)
    (weight_strict _) (seed_ne_zero s) (fun j b => alternatingCompanion_tracks s j.val b)
    (b := 0) (by simp)

/-- A rational-function operator annihilating a nontrivial complex combination
of alternating companions annihilates the original alternating sum. -/
theorem alternatingCompanion_annihilator_transfer (s : ℕ) {ι : Type*} [Fintype ι]
    (c : Fin ((s+1)/2) → ℂ) (hc : ∃ j, c j ≠ 0)
    (Q : ι → RatFunc ℂ) (shift : ι → ℕ)
    (hz : ∀ᶠ n : ℕ in Filter.atTop,
      ∑ i, RatFunc.eval (RingHom.id ℂ) (n:ℂ) (Q i) *
        (∑ j, c j * (alternatingCompanion (s+1) j.val (n+shift i) : ℂ)) = 0) :
    ∀ᶠ n : ℕ in Filter.atTop,
      ∑ i, RatFunc.eval (RingHom.id ℂ) (n:ℂ) (Q i) * (alternating (s+1) (n+shift i) : ℂ) = 0 := by
  have ht := ArithmeticTransfer.transfer_rational (fun n => (alternating (s+1) n : ℚ))
    (fun (j : Fin ((s+1)/2)) n => alternatingCompanion (s+1) j.val n)
    (fun j => 2*j.val) (fun j => alternatingCompanion (s+1) j.val 1)
    (weight_strict _) (seed_ne_zero s) (fun j b => alternatingCompanion_tracks s j.val b)
    c hc Q shift hz
  simpa only [Rat.cast_intCast] using ht

end

end BinomialPowerSums.Companions
