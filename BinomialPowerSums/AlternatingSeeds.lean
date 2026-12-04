import BinomialPowerSums.PrimePowers
import Mathlib.Data.Nat.Choose.Lucas

/-! # Reduction of alternating companions to the first row

At the index `p`, reduction of the cleared deformation modulo an odd prime
retains precisely the terms with summation index `0,p,2p`. The products at
these three terms retain the weights indexed by `p` and `2p`. This gives
the seed at index one, with an explicit common denominator relatively prime
to `p`.
-/

namespace BinomialPowerSums.Companions

open Finset PowerSeries

noncomputable section

/-- If all weights away from multiples of `p` vanish, the finite product
at index `p*k` contracts to the product over `k` surviving weights. -/
private theorem contracted_side {R : Type*} [CommRing R] (p k : ℕ) (hp : 0 < p)
    (w : ℕ → R) (hw : ∀ i < p*k, ¬p ∣ i+1 → w i = 0) :
    side w (p*k) = side (fun i => w (p*(i+1)-1)) k := by
  classical
  let ix (i : ℕ) := p*(i+1)-1
  have hsucc (i : ℕ) : ix i+1 = p*(i+1) :=
    Nat.sub_add_cancel (Nat.mul_pos hp (Nat.succ_pos i))
  have hsub : (range k).image ix ⊆ range (p*k) := by
    intro j hj
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hj
    have h : p*(i+1) ≤ p*k := Nat.mul_le_mul_left p (mem_range.mp hi)
    have := hsucc i
    exact mem_range.mpr (by omega)
  have hx : Function.Injective ix := by
    intro i j hij
    have h : p*(i+1) = p*(j+1) := by rw [← hsucc, ← hsucc, hij]
    exact Nat.succ.inj (Nat.eq_of_mul_eq_mul_left hp h)
  unfold side
  calc
    _ = ∏ i ∈ (range k).image ix, geometric (w i) := by
      symm
      apply Finset.prod_subset hsub
      intro i hi hni
      rw [hw i (mem_range.mp hi) ?_, geometric_zero]
      rintro ⟨j, hj⟩
      have hjp : 0 < j := by by_contra! hh; simp [Nat.eq_zero_of_le_zero hh] at hj
      have hji : ix (j-1) = i := by
        dsimp [ix]
        rw [Nat.sub_add_cancel hjp, ← hj]
        omega
      have hjle : j ≤ k := by
        apply Nat.le_of_mul_le_mul_left _ hp
        have := mem_range.mp hi
        omega
      exact hni (mem_image.mpr ⟨j-1, mem_range.mpr (by omega), hji⟩)
    _ = _ := Finset.prod_image (fun _ _ _ _ h => hx h)

private theorem contracted_row (p N s : ℕ) (hp : p.Prime) (ho : p ≠ 2)
    (w : ℕ → ZMod p) (hw : ∀ i < p*N, ¬p ∣ i+1 → w i = 0) :
    row (-1) (s+1) (p*N) w = row (-1) (s+1) N (fun i => w (p*(i+1)-1)) := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  let f (k : ℕ) : PowerSeries (ZMod p) := (-1)^k * ((p*N).choose k : PowerSeries (ZMod p))^(s+1) *
    (side w k * side (fun i => -w i) (p*N-k))^(s+1)
  have hsub : (range (N+1)).image (p*·) ⊆ range (p*N+1) := by
    intro x hx
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hx
    exact mem_range_succ_iff.mpr (Nat.mul_le_mul_left p (mem_range_succ_iff.mp hk))
  have hsum : (∑ k ∈ range (p*N+1), f k) = ∑ k ∈ range (N+1), f (p*k) := by
    rw [← Finset.sum_image (s := range (N+1)) (g := p*·) (f := f)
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
  have hleft : row (-1) (s+1) (p*N) w = ∑ k ∈ range (p*N+1), f k := by
    simp [row, f]
  rw [hleft, hsum]
  unfold row
  apply Finset.sum_congr rfl
  intro k hk
  have hk' := mem_range_succ_iff.mp hk
  have hpk := Nat.mul_le_mul_left p hk'
  have hpk' := Nat.mul_le_mul_left p (Nat.sub_le N k)
  have he : (-1 : PowerSeries (ZMod p))^(p*k) = (-1)^k := by
    rw [pow_mul, (hp.odd_of_ne_two ho).neg_one_pow]
  have hbin : ((p*N).choose (p*k) : PowerSeries (ZMod p)) = (N.choose k : PowerSeries (ZMod p)) := by
    have hq := (ZMod.natCast_eq_natCast_iff _ _ _).mpr
      (Choose.choose_mul_mul_modEq_choose_nat (p := p) (a := N) (b := k))
    simpa using congrArg (PowerSeries.C (R := ZMod p)) hq
  have hpos := contracted_side p k hp.pos w (fun i hi => hw i (hi.trans_le hpk))
  have hneg := contracted_side p (N-k) hp.pos (fun i => -w i)
    (fun i hi hn => by simp [hw i (hi.trans_le hpk') hn])
  simp only [f, he, hbin, ← Nat.mul_sub_left_distrib, hpos, hneg,
    Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast]

/-- The integer obtained by clearing the two weights of the first
alternating row. -/
def seedNumerator (r j : ℕ) : ℤ :=
  PowerSeries.coeff (2*j) (-(row (-1) r 2 (fun i => ((2/(i+1) : ℕ) : ℤ))))

theorem seedNumerator_spec (r j : ℕ) :
    (2:ℚ)^(2*j) * alternatingCompanion r j 1 = seedNumerator r j := by
  have h := rescale_row_eq_integer (-1) r 2 2 (by intro i hi; interval_cases i <;> decide)
  have h' : PowerSeries.rescale (2 : ℚ) (alternatingSeries r 1) =
      PowerSeries.map (Int.castRingHom ℚ) (-(row (-1) r 2 (fun i => ((2/(i+1) : ℕ) : ℤ)))) := by
    simpa [alternatingSeries] using congrArg Neg.neg h
  simpa only [alternatingCompanion, seedNumerator, PowerSeries.coeff_rescale,
    PowerSeries.coeff_map, Int.coe_castRingHom] using congrArg (PowerSeries.coeff (2*j)) h'

/-- The numerator of the alternating companion at an odd prime, with the
canonical clearing multiplier. -/
theorem alternating_prime_numerator (p s j : ℕ) (hp : p.Prime) (ho : p ≠ 2) :
    ∃ z : ℤ, (Nat.lcmUpto (2*p) : ℚ)^(2*j) * alternatingCompanion (s+1) j p = z ∧
      (z : ZMod p) = ((Nat.lcmUpto (2*p)/(2*p) : ℕ) : ZMod p)^(2*j) * (seedNumerator (s+1) j : ZMod p) := by
  let M := Nat.lcmUpto (2*p)
  let Q := M / (2*p)
  have h2p : 0 < 2*p := by have := hp.pos; omega
  have hd : 2*p ∣ M := Finset.dvd_lcm (f := id) (mem_Icc.mpr ⟨h2p, le_rfl⟩ : 2*p ∈ Icc 1 (2*p))
  have hpM : p ∣ M := (dvd_mul_left p 2).trans hd
  let w (i : ℕ) : ℤ := (M/(i+1) : ℕ)
  let v (i : ℕ) : ZMod p := (M/(i+1) : ℕ)
  let g := (-1 : PowerSeries ℤ)^p * row (-1) (s+1) (2*p) w
  refine ⟨PowerSeries.coeff (2*j) g, ?_, ?_⟩
  · have h := rescale_row_eq_integer (-1) (s+1) (2*p) M (fun _ hi => succ_dvd_rowLCM hi)
    have h' : PowerSeries.rescale (M : ℚ) (alternatingSeries (s+1) p) =
        PowerSeries.map (Int.castRingHom ℚ) g := by simp [alternatingSeries, g, h, w]
    simpa only [alternatingCompanion, PowerSeries.coeff_rescale, PowerSeries.coeff_map,
      Int.coe_castRingHom] using congrArg (PowerSeries.coeff (2*j)) h'
  · have hrow : p*2 = 2*p := Nat.mul_comm _ _
    have hw : ∀ i < p*2, ¬p ∣ i+1 → v i = 0 := by
      intro i hi hn
      have hd' := succ_dvd_rowLCM (N := 2*p) (i := i) (by omega)
      have hh : p ∣ (M/(i+1))*(i+1) := by rwa [Nat.div_mul_cancel hd']
      exact (ZMod.natCast_eq_zero_iff _ _).2 ((hp.dvd_mul.mp hh).resolve_right hn)
    have hfirst : M / p = 2*Q := by
      apply Nat.eq_of_mul_eq_mul_left hp.pos
      rw [Nat.mul_div_cancel' hpM]
      calc
        M = 2*p*Q := (Nat.mul_div_cancel' hd).symm
        _ = _ := by ring
    have ha : row (-1) (s+1) (2*p) v =
        PowerSeries.rescale (Q : ZMod p) (row (-1) (s+1) 2 (fun i => ((2/(i+1) : ℕ) : ZMod p))) := by
      rw [← hrow, contracted_row p 2 s hp ho v hw, rescale_row]
      apply row_congr_weights
      intro i hi
      interval_cases i
      · simp [v, Nat.sub_add_cancel hp.pos, hfirst]
        <;> ring
      · simp [v, Nat.sub_add_cancel (show 1 ≤ p*2 by omega), hrow, Q]
    have red : PowerSeries.map (Int.castRingHom (ZMod p)) g =
        PowerSeries.rescale (Q : ZMod p)
          (PowerSeries.map (Int.castRingHom (ZMod p))
            (-(row (-1) (s+1) 2 (fun i => ((2/(i+1) : ℕ) : ℤ))))) := by
      have hm : PowerSeries.map (Int.castRingHom (ZMod p)) (row (-1) (s+1) (2*p) w) =
          row (-1) (s+1) (2*p) v := by simp only [map_row, w, v, Int.coe_castRingHom, Int.cast_natCast]
      simp [g, hm, ha, map_row, (hp.odd_of_ne_two ho).neg_one_pow]
    simpa only [PowerSeries.coeff_map, PowerSeries.coeff_rescale, Int.coe_castRingHom,
      seedNumerator] using congrArg (PowerSeries.coeff (2*j)) red

end

end BinomialPowerSums.Companions
