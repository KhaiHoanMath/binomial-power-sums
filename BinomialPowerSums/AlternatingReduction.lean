import BinomialPowerSums.PrimePowers
import Mathlib.Data.Nat.Choose.Lucas

/-! # Binomial contraction and the alternating seed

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
theorem contracted_side {R : Type*} [CommRing R] (p k : ℕ) (hp : 0 < p)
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

theorem contracted_row (p N s : ℕ) (hp : p.Prime) (ho : p ≠ 2)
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

end

end BinomialPowerSums.Companions
