import BinomialPowerSums.SeedPositivity
import BinomialPowerSums.ShiftedLifting
import BinomialPowerSums.AlternatingShiftedRows

/-! # Lifting the three blocks in a shifted alternating row -/

namespace BinomialPowerSums.Companions

open Finset PowerSeries

noncomputable section

/-- In row `p^a+b`, rescaling the parameter by `p^a` recovers the
first alternating row times the undeformed sum at `b`, coefficient by
coefficient modulo `p`. The scaled coefficients are `p`-integral. The
lower block can have any size `2*b < p^a`. -/
theorem alternatingSeries_shifted_primePower (p a b s k : ℕ) (hp : p.Prime) (ho : 2 < p)
    (hb : 2*b < p^a) :
    padicNorm p (((p^a : ℕ) : ℚ)^k * coeff k (alternatingSeries (s+1) (p^a+b))) ≤ 1 ∧
    padicNorm p (((p^a : ℕ) : ℚ)^k * coeff k (alternatingSeries (s+1) (p^a+b)) -
      coeff k (alternatingSeries (s+1) 1) * (alternating (s+1) b : ℚ)) < 1 := by
  let : Fact p.Prime := ⟨hp⟩
  let P := p^a
  have hP : 0 < P := pow_pos hp.pos _
  have hodd : Odd P := (hp.odd_of_ne_two (by omega)).pow
  let M := Nat.lcmUpto (2*(P+b))
  let D := M/(2*P)
  let w (i : ℕ) : ℤ := (M/(i+1) : ℕ)
  let v (i : ℕ) : ZMod p := (M/(i+1) : ℕ)
  let g := (-1 : PowerSeries ℤ)^(P+b) * row (-1) (s+1) (2*(P+b)) w
  let A := ∑ k ∈ range (2*b+1), (-1 : ℤ)^k * ((2*b).choose k : ℤ)^(s+1)
  let S := -(row (-1) (s+1) 2 (fun i => ((2/(i+1) : ℕ) : ℤ)))
  have hlow : P ≤ 2*(P+b) := by omega
  have hhigh : 2*(P+b) < p^(a+1) := by
    rw [pow_succ]
    calc
      2*(P+b) < 3*P := by omega
      _ ≤ P*p := by simpa [Nat.mul_comm P] using Nat.mul_le_mul_right P ho
  have h2P : 0 < 2*P := by omega
  have hd : 2*P ∣ M := Finset.dvd_lcm (f := id)
    (mem_Icc.mpr ⟨h2P, by omega⟩ : 2*P ∈ Icc 1 (2*(P+b)))
  have hPM : P ∣ M := (dvd_mul_left P 2).trans hd
  have hM : M = 2*P*D := (Nat.mul_div_cancel' hd).symm
  have hfirst : M/P = 2*D := by
    apply Nat.eq_of_mul_eq_mul_left hP
    rw [Nat.mul_div_cancel' hPM]
    calc M = 2*P*D := hM
         _ = _ := by ring
  have hs : (M:ℚ)^k * coeff k (alternatingSeries (s+1) (P+b)) = coeff k g := by
    have h := rescale_row_eq_integer (-1) (s+1) (2*(P+b)) M (fun _ hi => succ_dvd_rowLCM hi)
    have hh : PowerSeries.rescale (M : ℚ) (alternatingSeries (s+1) (P+b)) =
        PowerSeries.map (Int.castRingHom ℚ) g := by simp [alternatingSeries, g, h, w]
    simpa only [coeff_rescale, coeff_map, Int.coe_castRingHom] using
      congrArg (coeff k) hh
  have hunit : ¬p ∣ D := by
    intro h
    apply primePower_lcm_unit hp hlow hhigh
    rw [show Nat.lcmUpto (2*(P+b))/p^a = 2*D from hfirst]
    exact h.trans (dvd_mul_left D 2)
  have hw : ∀ i < 2*(P+b), ¬P ∣ i+1 → v i = 0 := by
    intro i hi hn
    exact (ZMod.natCast_eq_zero_iff _ _).2 (primePower_lcm_weight_vanishes hp hlow hi hn)
  have hcontract : row (-1) (s+1) 2 (fun i => v (P*(i+1)-1)) =
      PowerSeries.rescale (D : ZMod p) (row (-1) (s+1) 2 (fun i => ((2/(i+1) : ℕ) : ZMod p))) := by
    rw [rescale_row]
    apply row_congr_weights
    intro i hi
    interval_cases i
    · simp [v, Nat.sub_add_cancel hP, hfirst]
      ring
    · simp [v, Nat.sub_add_cancel h2P, Nat.mul_comm P 2, D]
  have hm : PowerSeries.map (Int.castRingHom (ZMod p)) (row (-1) (s+1) (2*(P+b)) w) =
      row (-1) (s+1) (2*(P+b)) v := by
    simp only [map_row, w, v, Int.coe_castRingHom, Int.cast_natCast]
  have red : PowerSeries.map (Int.castRingHom (ZMod p)) g =
      PowerSeries.C (alternating (s+1) b : ZMod p) *
        PowerSeries.rescale (D : ZMod p) (PowerSeries.map (Int.castRingHom (ZMod p)) S) := by
    rw [show g = (-1 : PowerSeries ℤ)^(P+b) * row (-1) (s+1) (2*(P+b)) w from rfl,
      map_mul, map_pow, map_neg, map_one, hm,
      alternating_shifted_primePower_row p a b s hp (by omega) hb v hw, hcontract, pow_add,
      hodd.neg_one_pow]
    change _ * ((A : PowerSeries (ZMod p)) * _) = _
    have hA : (A : PowerSeries (ZMod p)) = PowerSeries.C (A : ZMod p) := by simp
    rw [hA]
    change _ = PowerSeries.C ((((-1 : ℤ)^b * A : ℤ) : ZMod p)) * _
    simp only [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, map_mul, map_pow,
      map_neg, map_one, S, map_row, Int.coe_castRingHom, Int.cast_natCast]
    ring
  have hr := congrArg (coeff k) red
  have hy : ((coeff k g : ℤ) : ZMod p) =
      (D:ZMod p)^k * ((coeff k S * alternating (s+1) b : ℤ) : ZMod p) := by
    simp only [coeff_map, Int.coe_castRingHom, coeff_C_mul, coeff_rescale] at hr
    rw [hr, Int.cast_mul]
    change _ = _ * (((coeff k S : ℤ) : ZMod p) * _)
    ring
  have hx : ((P*D : ℕ) : ℚ)^k * ((2:ℚ)^k * coeff k (alternatingSeries (s+1) (P+b))) =
      coeff k g := by
    rw [← hs, hM]
    simp only [Nat.cast_mul, Nat.cast_ofNat, mul_pow]
    ring
  have ht := norm_lt_one_of_unit_scaled_residue hp hunit hx hy
  have hb' : ¬ p ∣ 2 := fun h => ho.not_ge (Nat.le_of_dvd (by decide : 0 < 2) h)
  have hu : padicNorm p ((2:ℚ)^k) = 1 := by
    simpa using (padicNorm.nat_eq_one_iff (2^k)).2
      (fun h => hb' (hp.dvd_of_dvd_pow h))
  have hseed : (2:ℚ)^k * coeff k (alternatingSeries (s+1) 1) = (coeff k S : ℤ) := by
    have h := rescale_row_eq_integer (-1) (s+1) 2 2 (by intro i hi; interval_cases i <;> decide)
    have h' : PowerSeries.rescale (2 : ℚ) (alternatingSeries (s+1) 1) =
        PowerSeries.map (Int.castRingHom ℚ) S := by
      simpa [alternatingSeries, S] using congrArg Neg.neg h
    simpa only [coeff_rescale, coeff_map, Int.coe_castRingHom] using congrArg (coeff k) h'
  rw [Int.cast_mul, ← hseed] at ht
  let x := (P : ℚ)^k * coeff k (alternatingSeries (s+1) (P+b))
  let y := coeff k (alternatingSeries (s+1) 1) * (alternating (s+1) b : ℚ)
  have hxy : padicNorm p (x-y) < 1 := by
    rw [← one_mul (padicNorm p _), ← hu, ← padicNorm.mul]
    dsimp [x,y]
    convert ht using 2
    ring
  have hseed_norm : padicNorm p (coeff k (alternatingSeries (s+1) 1)) ≤ 1 := by
    have h := padicNorm.of_int (p:=p) (coeff k S)
    rwa [← hseed, padicNorm.mul, hu, one_mul] at h
  have hy_norm : padicNorm p y ≤ 1 := by
    dsimp [y]
    rw [padicNorm.mul]
    exact mul_le_one₀ hseed_norm (padicNorm.nonneg _) (padicNorm.of_int _)
  refine ⟨?_, hxy⟩
  change padicNorm p x ≤ 1
  calc
    padicNorm p x = padicNorm p ((x-y)+y) := by rw [sub_add_cancel]
    _ ≤ max (padicNorm p (x-y)) (padicNorm p y) := padicNorm.nonarchimedean
    _ ≤ 1 := max_le hxy.le hy_norm

/-- At each even degree, the series congruence gives the residue of the
corresponding alternating companion. -/
theorem alternatingCompanion_shifted_primePower (p a b s j : ℕ) (hp : p.Prime) (ho : 2 < p)
    (hb : 2*b < p^a) :
    padicNorm p ((p : ℚ)^(a*(2*j)) * alternatingCompanion (s+1) j (p^a+b) -
      alternatingCompanion (s+1) j 1 * (alternating (s+1) b : ℚ)) < 1 := by
  simpa only [alternatingCompanion, Nat.cast_pow, pow_mul] using
    (alternatingSeries_shifted_primePower p a b s (2*j) hp ho hb).2

/-- When the shifted residue is a unit, the normalized coefficient has
exactly the predicted valuation. The unit condition is independent of the
prime-power exponent. -/
theorem alternatingCompanion_shifted_primePower_valuation (p a b s j : ℕ)
    (hp : p.Prime) (ho : 2 < p) (hb : 2*b < p^a)
    (hy : padicNorm p (alternatingCompanion (s+1) j 1 * (alternating (s+1) b : ℚ)) = 1) :
    padicValRat p (alternatingCompanion (s+1) j (p^a+b)) = -((a*(2*j) : ℕ) : ℤ) := by
  exact padicValRat_eq_neg_of_scaled_unit hp hy
    (alternatingCompanion_shifted_primePower p a b s j hp ho hb)

/-- Shifted odd primes recover the first-row seed times the original
alternating sum. The exceptional bound is independent of the companion. -/
theorem alternatingCompanion_tracks (s j b : ℕ) :
    ArithmeticTransfer.Tracks
      (fun p => (p:ℚ)^(2*j) * alternatingCompanion (s+1) j (p+b))
      (alternatingCompanion (s+1) j 1 * (alternating (s+1) b : ℚ)) := by
  filter_upwards [Filter.eventually_ge_atTop (2*b+3)] with p h hp
  have ho : 2 < p := by omega
  have hb : 2*b < p := by omega
  simpa only [pow_one, one_mul] using
    alternatingCompanion_shifted_primePower p 1 b s j hp ho (by simpa only [pow_one] using hb)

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
