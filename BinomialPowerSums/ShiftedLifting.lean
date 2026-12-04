import BinomialPowerSums.RationalTransfer
import BinomialPowerSums.ShiftedRows
import Mathlib.Algebra.BigOperators.Associated

/-!
# Lifting a shifted-row congruence

For a prime `p` and `b < p`, every index in the binomial row `p+b`,
other than `p`, is a unit at `p`. A common product of these units clears
all the remaining denominators without changing the answer modulo `p`.
-/

namespace BinomialPowerSums.Companions

open Finset PowerSeries

noncomputable section

private def unitMultiplier (p b : ℕ) : ℕ :=
  ∏ h ∈ (Icc 1 (p+b)).erase p, h

private theorem unitMultiplier_unit {p b : ℕ} (hp : p.Prime) (hb : b < p) :
    ¬ p ∣ unitMultiplier p b := by
  apply hp.prime.not_dvd_finsetProd
  intro h hh hc
  obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hh
  obtain ⟨hpos, hle⟩ := Finset.mem_Icc.mp hm
  exact hne (Nat.eq_of_dvd_of_lt_two_mul (by omega) hc (by omega))

private theorem index_dvd_unitMultiplier {p b h : ℕ} (h₁ : 0 < h)
    (h₂ : h ≤ p+b) (hne : h ≠ p) : h ∣ unitMultiplier p b :=
  Finset.dvd_prod_of_mem id (Finset.mem_erase.mpr ⟨hne, Finset.mem_Icc.mpr ⟨h₁,h₂⟩⟩)

private theorem index_dvd_multiplier {p b i : ℕ} (hi : i < p+b) :
    i+1 ∣ p * unitMultiplier p b := by
  by_cases h : i+1 = p
  · rw [h]; exact dvd_mul_right _ _
  · exact dvd_mul_of_dvd_right (index_dvd_unitMultiplier (by omega) (by omega) h) p

private theorem other_weights_vanish {p b i : ℕ} (hi : i < p+b) (hne : i+1 ≠ p) :
    p ∣ p * unitMultiplier p b / (i+1) := by
  obtain ⟨k,hk⟩ := index_dvd_unitMultiplier (Nat.succ_pos i) (by omega : i+1 ≤ p+b) hne
  rw [hk, show p*((i+1)*k) = (p*k)*(i+1) by ring, Nat.mul_div_cancel _ (Nat.succ_pos i)]
  exact dvd_mul_right _ _

/-- Convert a residue of the integer numerator at a unit multiple of `p`
into the residue of the rational value scaled by exactly `p^k`. -/
theorem norm_lt_one_of_scaled_residue {p D k : ℕ} (hp : p.Prime) (hD : ¬p ∣ D)
    {x : ℚ} {z y : ℤ}
    (hx : ((p*D : ℕ) : ℚ)^k * x = z)
    (hy : (z : ZMod p) = ((D:ZMod p)^k) * (y:ZMod p)) :
    padicNorm p ((p:ℚ)^k * x - y) < 1 := by
  let : Fact p.Prime := ⟨hp⟩
  have hd : ¬p ∣ D^k := fun h => hD (hp.dvd_of_dvd_pow h)
  have hu : padicNorm p ((D:ℚ)^k) = 1 := by
    simpa only [Nat.cast_pow] using (padicNorm.nat_eq_one_iff (D^k)).2 hd
  have hz : (p : ℤ) ∣ z - (D:ℤ)^k * y := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simpa only [Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_natCast, sub_eq_zero] using hy
  have hh : ((z - (D:ℤ)^k * y : ℤ) : ℚ) =
      (D:ℚ)^k * ((p:ℚ)^k * x - y) := by
    push_cast
    rw [← hx, Nat.cast_mul, mul_pow]
    ring
  have h := (padicNorm.int_lt_one_iff _).2 hz
  rwa [hh, padicNorm.mul, hu, one_mul] at h

/-- The residue statement needed for annihilator transfer follows from the
finite-field row identity in the deformed variable. -/
theorem shifted_residue_of_row (p b s j : ℕ) (hp : p.Prime) (hb : b < p)
    (hrow : ∀ w : ℕ → ZMod p, (∀ i, i < p+b → i+1 ≠ p → w i = 0) →
      row 1 (s+1) (p+b) w =
        (ordinary (s+1) b : PowerSeries (ZMod p)) *
        (geometric (-(w (p-1)))^(s+1) + geometric (w (p-1))^(s+1))) :
    padicNorm p ((p:ℚ)^(2*j) * ordinaryCompanion (s+1) j (p+b) -
      ((2 * (s+2*j).choose s * ordinary (s+1) b : ℕ) : ℚ)) < 1 := by
  let D := unitMultiplier p b
  let M := p*D
  let w (i : ℕ) : ℤ := (M/(i+1) : ℕ)
  let v (i : ℕ) : ZMod p := (M/(i+1) : ℕ)
  let g := row 1 (s+1) (p+b) w
  let z := PowerSeries.coeff (2*j) g
  have hscaled : (M:ℚ)^(2*j) * ordinaryCompanion (s+1) j (p+b) = z := by
    have h := rescale_row_eq_integer 1 (s+1) (p+b) M (fun _ hi => index_dvd_multiplier hi)
    exact (by simpa only [ordinaryCompanion, ordinarySeries, PowerSeries.coeff_rescale,
      PowerSeries.coeff_map, Int.coe_castRingHom] using congrArg (PowerSeries.coeff (2*j)) h)
  have hred : PowerSeries.map (Int.castRingHom (ZMod p)) g = row 1 (s+1) (p+b) v := by
    simp only [g, map_row, w, v, Int.coe_castRingHom, Int.cast_natCast]
  have hv : ∀ i, i < p+b → i+1 ≠ p → v i = 0 :=
    fun i hi hne => (ZMod.natCast_eq_zero_iff _ _).2 (other_weights_vanish hi hne)
  have hlast : v (p-1) = (D : ZMod p) := by
    simp [v, M, Nat.sub_add_cancel hp.pos, Nat.mul_div_cancel_left _ hp.pos]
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
  exact norm_lt_one_of_scaled_residue hp (unitMultiplier_unit hp hb)
    (x := ordinaryCompanion (s+1) j (p+b)) (z := z)
    (y := ((2 * (s+2*j).choose s * ordinary (s+1) b : ℕ) : ℤ))
    hscaled (by simpa using hz)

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
