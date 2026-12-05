import BinomialPowerSums.RationalTransfer
import BinomialPowerSums.ShiftedRows
import Mathlib.Algebra.BigOperators.Associated

/-!
# Lifting a shifted prime-power row

In row `p^a+b`, with `b < p^a`, the least common multiple of the row
indices clears the deformation. Its quotient by `p^a` is a unit at `p`.
-/

namespace BinomialPowerSums.Companions

open Finset PowerSeries

noncomputable section

/-- Remove a prime-to-`p` factor from a cleared integral representative. -/
theorem norm_lt_one_of_unit_scaled_residue {p P D k : ℕ} (hp : p.Prime) (hD : ¬p ∣ D)
    {x : ℚ} {z y : ℤ}
    (hx : ((P*D : ℕ) : ℚ)^k * x = z)
    (hy : (z : ZMod p) = ((D:ZMod p)^k) * (y:ZMod p)) :
    padicNorm p ((P:ℚ)^k * x - y) < 1 := by
  let : Fact p.Prime := ⟨hp⟩
  have hd : ¬p ∣ D^k := fun h => hD (hp.dvd_of_dvd_pow h)
  have hu : padicNorm p ((D:ℚ)^k) = 1 := by
    simpa only [Nat.cast_pow] using (padicNorm.nat_eq_one_iff (D^k)).2 hd
  have hz : (p : ℤ) ∣ z - (D:ℤ)^k * y := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simpa only [Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_natCast, sub_eq_zero] using hy
  have hh : ((z - (D:ℤ)^k * y : ℤ) : ℚ) =
      (D:ℚ)^k * ((P:ℚ)^k * x - y) := by
    push_cast
    rw [← hx, Nat.cast_mul, mul_pow]
    ring
  have h := (padicNorm.int_lt_one_iff _).2 hz
  rwa [hh, padicNorm.mul, hu, one_mul] at h

/-- Convert a residue of the integer numerator at a unit multiple of `p`
into the residue of the rational value scaled by exactly `p^k`. -/
theorem norm_lt_one_of_scaled_residue {p D k : ℕ} (hp : p.Prime) (hD : ¬p ∣ D)
    {x : ℚ} {z y : ℤ}
    (hx : ((p*D : ℕ) : ℚ)^k * x = z)
    (hy : (z : ZMod p) = ((D:ZMod p)^k) * (y:ZMod p)) :
    padicNorm p ((p:ℚ)^k * x - y) < 1 := by
  exact norm_lt_one_of_unit_scaled_residue hp hD hx hy

/-- Lift a sparse row identity over the residue field to the rational companions. -/
theorem shifted_primePower_residue_of_row (p a b s j : ℕ) (hp : p.Prime) (hb : b < p^a)
    (hrow : ∀ w : ℕ → ZMod p, (∀ i < p^a+b, i+1 ≠ p^a → w i = 0) →
      row 1 (s+1) (p^a+b) w = (ordinary (s+1) b : PowerSeries (ZMod p)) *
        (geometric (-w (p^a-1))^(s+1) + geometric (w (p^a-1))^(s+1))) :
    padicNorm p (((p^a : ℕ) : ℚ)^(2*j) * ordinaryCompanion (s+1) j (p^a+b) -
      ((2 * (s+2*j).choose s * ordinary (s+1) b : ℕ) : ℚ)) < 1 := by
  let P := p^a
  let N := P+b
  let M := Nat.lcmUpto N
  let D := M/P
  have hP : 0 < P := pow_pos hp.pos _
  change b < P at hb
  have hlo : P ≤ N := Nat.le_add_right P b
  have hhi : N < p^(a+1) := by
    rw [pow_succ']
    calc N < 2*P := by dsimp [N]; omega
         _ ≤ p*P := Nat.mul_le_mul_right _ hp.two_le
  have hd : P ∣ M := Finset.dvd_lcm (f := id) (mem_Icc.mpr ⟨hP,hlo⟩ : P ∈ Icc 1 N)
  let w (i : ℕ) : ℤ := (M/(i+1) : ℕ)
  let v (i : ℕ) : ZMod p := (M/(i+1) : ℕ)
  let g := row 1 (s+1) N w
  let z := PowerSeries.coeff (2*j) g
  have hscaled : (M:ℚ)^(2*j) * ordinaryCompanion (s+1) j N = z := by
    have h := rescale_row_eq_integer 1 (s+1) N M (fun _ hi => succ_dvd_rowLCM hi)
    exact (by simpa only [ordinaryCompanion, ordinarySeries, PowerSeries.coeff_rescale,
      PowerSeries.coeff_map, Int.coe_castRingHom] using congrArg (PowerSeries.coeff (2*j)) h)
  have hred : PowerSeries.map (Int.castRingHom (ZMod p)) g = row 1 (s+1) N v := by
    simp only [g, map_row, w, v, Int.coe_castRingHom, Int.cast_natCast]
  have hv : ∀ i, i < N → i+1 ≠ P → v i = 0 :=
    fun i hi hne => (ZMod.natCast_eq_zero_iff _ _).2 (primePower_lcm_weight_vanishes hp hlo hi
      (fun hh => hne (Nat.eq_of_dvd_of_lt_two_mul (Nat.succ_ne_zero i) hh (by dsimp [N] at hi; omega))))
  have hlast : v (p^a-1) = (D : ZMod p) := by
    change v (P-1) = _
    simp [v, D, Nat.sub_add_cancel hP]
  have hres := congrArg (PowerSeries.coeff (2*j)) (hred.trans (hrow v hv))
  have hnat (k : ℕ) : (k : PowerSeries (ZMod p)) = PowerSeries.C (k:ZMod p) := by simp
  have hz : (z : ZMod p) =
      (D:ZMod p)^(2*j) * ((2 * (s+2*j).choose s * ordinary (s+1) b : ℕ) : ZMod p) := by
    simp only [PowerSeries.coeff_map, Int.coe_castRingHom, hlast, hnat,
      PowerSeries.coeff_C_mul, map_add, coeff_geometric_pow] at hres
    change ((PowerSeries.coeff (2*j) g : ℤ) : ZMod p) = _
    rw [hres]
    push_cast
    simp only [pow_mul, neg_sq]
    ring
  have hunit : ¬p ∣ D := primePower_lcm_unit hp hlo hhi
  have hmul : P*D = M := Nat.mul_div_cancel' hd
  exact norm_lt_one_of_unit_scaled_residue (P := P) hp hunit
    (x := ordinaryCompanion (s+1) j N) (z := z)
    (y := ((2 * (s+2*j).choose s * ordinary (s+1) b : ℕ) : ℤ))
    (by simpa only [hmul] using hscaled) (by simpa using hz)

/-- For every offset below `p^a`, the coefficient of the scaled ordinary
deformation reduces to its first-row value times the unperturbed sum. -/
theorem ordinaryCompanion_shifted_primePower (p a b s j : ℕ) (hp : p.Prime) (hb : b < p^a) :
    padicNorm p (((p^a : ℕ) : ℚ)^(2*j) * ordinaryCompanion (s+1) j (p^a+b) -
      ((2 * (s+2*j).choose s * ordinary (s+1) b : ℕ) : ℚ)) < 1 := by
  exact shifted_primePower_residue_of_row p a b s j hp hb
    (ordinary_shifted_primePower_residue_row p a b s hp hb)

/-- Coefficientwise congruence of the full rational power series at a shifted
prime power. The comparison series has integral coefficients. -/
theorem ordinarySeries_shifted_primePower (p a b s d : ℕ) (hp : p.Prime) (hb : b < p^a) :
    padicNorm p (coeff d (rescale ((p^a : ℕ) : ℚ) (ordinarySeries (s+1) (p^a+b))) -
      coeff d (C (ordinary (s+1) b : ℚ) *
        (geometric (-1 : ℚ)^(s+1) + geometric (1 : ℚ)^(s+1)))) < 1 := by
  rw [coeff_rescale, coeff_C_mul, map_add, coeff_geometric_pow, coeff_geometric_pow]
  obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' d
  · have h := ordinaryCompanion_shifted_primePower p a b s j hp hb
    simp only [ordinaryCompanion, Nat.cast_mul, Nat.cast_ofNat] at h
    simpa only [pow_mul, neg_sq, one_pow, one_mul, ← two_mul, mul_comm (ordinary (s+1) b : ℚ)]
      using h
  · rw [odd_coeff_eq_zero _ (ordinarySeries_even _ _) j]
    simp [pow_succ, pow_mul]

/-- A rational number whose scaled residue is a unit has exact valuation. -/
theorem padicValRat_eq_neg_of_scaled_unit {p k : ℕ} (hp : p.Prime) {x y : ℚ}
    (hy : padicNorm p y = 1) (hc : padicNorm p ((p:ℚ)^k*x-y) < 1) :
    padicValRat p x = -(k:ℤ) := by
  let : Fact p.Prime := ⟨hp⟩
  have hunit : padicNorm p ((p:ℚ)^k*x) = 1 := by
    calc padicNorm p ((p:ℚ)^k*x) = padicNorm p (((p:ℚ)^k*x-y)+y) := by rw [sub_add_cancel]
         _ = max (padicNorm p ((p:ℚ)^k*x-y)) (padicNorm p y) :=
           padicNorm.add_eq_max_of_ne (by rw [hy]; exact hc.ne)
         _ = 1 := by rw [hy, max_eq_right hc.le]
  have hn : (p:ℚ)^k*x ≠ 0 := fun hz => by simp [hz] at hunit
  have hp' : (1 : ℚ) < p := by exact_mod_cast hp.one_lt
  rw [padicNorm.eq_zpow_of_nonzero hn, zpow_eq_one_iff_right₀ (by positivity) hp'.ne',
    padicValRat.mul (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn),
    padicValRat.pow, padicValRat.self hp.one_lt, mul_one] at hunit
  omega

/-- Outside the prime divisors of the explicit seed, the shifted valuation
is exact for every exponent of the prime. -/
theorem ordinaryCompanion_shifted_primePower_valuation (p a b s j : ℕ)
    (hp : p.Prime) (hb : b < p^a)
    (hex : ¬p ∣ 2 * (s+2*j).choose s * ordinary (s+1) b) :
    padicValRat p (ordinaryCompanion (s+1) j (p^a+b)) = -((a*(2*j) : ℕ) : ℤ) := by
  let : Fact p.Prime := ⟨hp⟩
  apply padicValRat_eq_neg_of_scaled_unit hp ((padicNorm.nat_eq_one_iff _).2 hex)
  simpa only [Nat.cast_pow, pow_mul] using ordinaryCompanion_shifted_primePower p a b s j hp hb

/-- The residue statement needed for annihilator transfer follows from the
finite-field row identity in the deformed variable. -/
theorem shifted_residue_of_row (p b s j : ℕ) (hp : p.Prime) (hb : b < p)
    (hrow : ∀ w : ℕ → ZMod p, (∀ i, i < p+b → i+1 ≠ p → w i = 0) →
      row 1 (s+1) (p+b) w =
        (ordinary (s+1) b : PowerSeries (ZMod p)) *
        (geometric (-(w (p-1)))^(s+1) + geometric (w (p-1))^(s+1))) :
    padicNorm p ((p:ℚ)^(2*j) * ordinaryCompanion (s+1) j (p+b) -
      ((2 * (s+2*j).choose s * ordinary (s+1) b : ℕ) : ℚ)) < 1 := by
  simpa using shifted_primePower_residue_of_row p 1 b s j hp (by simpa using hb)
    (by simpa using hrow)

/-- The ordinary companion congruence at the shifted prime index, for every
positive exponent and every companion, including those beyond the minimal
recurrence order. -/
theorem ordinaryCompanion_tracks (s j b : ℕ) :
    ArithmeticTransfer.Tracks (fun p => (p:ℚ)^(2*j) * ordinaryCompanion (s+1) j (p+b))
      (((2 * (s+2*j).choose s : ℕ) : ℚ) * (ordinary (s+1) b : ℚ)) := by
  filter_upwards [Filter.eventually_ge_atTop (b+1)] with p h hp
  have hb : b < p := by omega
  have ht := shifted_residue_of_row p b s j hp hb (ordinary_shifted_residue_row p b s hp hb)
  simpa only [Nat.cast_mul] using ht

private theorem even_weight_strict (q : ℕ) : StrictMono (fun j : Fin q => 2*j.val) := by
  intro i j hij
  have h : i.val < j.val := hij
  change 2*i.val < 2*j.val
  omega

private theorem ordinary_seed_ne_zero (s j : ℕ) : ((2*(s+2*j).choose s : ℕ) : ℚ) ≠ 0 := by
  have h := Nat.choose_pos (by omega : s ≤ s+2*j)
  positivity

/-- The ordinary companion germs are linearly independent over the complex
numbers for every finite initial family of weights. -/
theorem ordinaryCompanion_linearIndependent (s q : ℕ) :
    LinearIndependent ℂ (fun j : Fin q =>
      ((fun n => (ordinaryCompanion (s+1) j.val n : ℂ)) : Filter.Germ (Filter.atTop : Filter ℕ) ℂ)) := by
  exact ArithmeticTransfer.linearIndependent_germs (fun n => (ordinary (s+1) n : ℚ))
    (fun (j : Fin q) n => ordinaryCompanion (s+1) j.val n) (fun j => 2*j.val)
    (fun j => ((2*(s+2*j.val).choose s : ℕ) : ℚ)) (even_weight_strict q)
    (fun j => ordinary_seed_ne_zero s j.val) (fun j b => ordinaryCompanion_tracks s j.val b)
    (b := 0) (by simp [ordinary])

/-- Every rational-function shift operator annihilating a nontrivial complex
combination of ordinary companions annihilates the original binomial sum.
This specialization has no congruence hypotheses. -/
theorem ordinaryCompanion_annihilator_transfer (s q : ℕ) {ι : Type*} [Fintype ι]
    (c : Fin q → ℂ) (hc : ∃ j, c j ≠ 0)
    (Q : ι → RatFunc ℂ) (shift : ι → ℕ)
    (hz : ∀ᶠ n : ℕ in Filter.atTop,
      ∑ i, RatFunc.eval (RingHom.id ℂ) (n:ℂ) (Q i) *
        (∑ j, c j * (ordinaryCompanion (s+1) j.val (n+shift i) : ℂ)) = 0) :
    ∀ᶠ n : ℕ in Filter.atTop,
      ∑ i, RatFunc.eval (RingHom.id ℂ) (n:ℂ) (Q i) * (ordinary (s+1) (n+shift i) : ℂ) = 0 := by
  have ht := ArithmeticTransfer.transfer_rational (fun n => (ordinary (s+1) n : ℚ))
    (fun (j : Fin q) n => ordinaryCompanion (s+1) j.val n) (fun j => 2*j.val)
    (fun j => ((2*(s+2*j.val).choose s : ℕ) : ℚ))
    (even_weight_strict q) (fun j => ordinary_seed_ne_zero s j.val)
    (fun j b => ordinaryCompanion_tracks s j.val b) c hc Q shift hz
  simpa only [Rat.cast_natCast] using ht

end

end BinomialPowerSums.Companions
