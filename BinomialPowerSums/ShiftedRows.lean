import BinomialPowerSums.PrimePowers
import Mathlib.Data.Nat.Choose.Lucas

/-! # The two surviving blocks in an ordinary shifted prime row

Lucas's theorem reduces the binomial coefficients in row `p+b` to copies
of row `b` at the two endpoints. Exactly one geometric factor survives in
each copy, with opposite signs at the two ends.
-/

namespace BinomialPowerSums.Companions

open Finset PowerSeries

noncomputable section

/-- With a single surviving index, the side product has at most one geometric factor. -/
theorem side_sparse {R : Type*} [CommRing R] {p N k : ℕ} (hp : 0 < p)
    (hk : k ≤ N) (w : ℕ → R) (hw : ∀ i < N, i+1 ≠ p → w i = 0) :
    side w k = if p ≤ k then geometric (w (p-1)) else 1 := by
  unfold side
  split_ifs with h
  · apply Finset.prod_eq_single_of_mem _ (mem_range.mpr (by omega : p-1 < k))
    intro b hb hne
    rw [hw b ((mem_range.mp hb).trans_le hk) (by omega), geometric_zero]
  · apply Finset.prod_eq_one
    intro b hb
    rw [hw b ((mem_range.mp hb).trans_le hk) (by have := mem_range.mp hb; omega), geometric_zero]

/-- After reduction modulo `p`, the sparse-weight row at `p+b` is a
multiple of the two pole factors, with multiplier `F_{s+1}(b)`. -/
theorem ordinary_shifted_residue_row (p b s : ℕ) (hp : p.Prime) (hb : b < p)
    (w : ℕ → ZMod p) (hw : ∀ i < p+b, i+1 ≠ p → w i = 0) :
    row 1 (s+1) (p+b) w = (ordinary (s+1) b : PowerSeries (ZMod p)) *
      (geometric (-(w (p-1)))^(s+1) + geometric (w (p-1))^(s+1)) := by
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
  let f (k : ℕ) : PowerSeries (ZMod p) := ((p+b).choose k : PowerSeries (ZMod p))^(s+1) *
    (side w k * side (fun i => -w i) (p+b-k))^(s+1)
  have hw' : ∀ i < p+b, i+1 ≠ p → -w i = 0 := fun i hi hn => by simp [hw i hi hn]
  have hsmall : (∑ k ∈ range p, f k) =
      (ordinary (s+1) b : PowerSeries (ZMod p)) * geometric (-w (p-1))^(s+1) := by
    have hcut : ∑ k ∈ range p, f k = ∑ k ∈ range (b+1), f k := by
      symm
      apply Finset.sum_subset (Finset.range_mono hb)
      intro k hk hkb
      have hbk : b < k := by simp only [mem_range] at *; omega
      simp [f, hlo k (mem_range.mp hk), Nat.choose_eq_zero_of_lt hbk]
    rw [hcut]
    simp only [ordinary, Nat.cast_sum, Nat.cast_pow, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k hk
    have hkb := mem_range_succ_iff.mp hk
    simp [f, hlo k (by omega), side_sparse hp.pos (by omega : k ≤ p+b) w hw,
      side_sparse hp.pos (Nat.sub_le _ _) _ hw', show ¬p ≤ k by omega, show p ≤ p+b-k by omega]
  have hlarge : (∑ k ∈ range (b+1), f (p+k)) =
      (ordinary (s+1) b : PowerSeries (ZMod p)) * geometric (w (p-1))^(s+1) := by
    simp only [ordinary, Nat.cast_sum, Nat.cast_pow, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k hk
    have hkb := mem_range_succ_iff.mp hk
    simp [f, hhi k (by omega), side_sparse hp.pos (by omega : p+k ≤ p+b) w hw,
      side_sparse hp.pos (Nat.sub_le _ _) _ hw', show ¬p ≤ p+b-(p+k) by omega]
  calc
    _ = ∑ k ∈ range (p+(b+1)), f k := by simp [row, f, Nat.add_assoc]
    _ = (∑ k ∈ range p, f k) + ∑ k ∈ range (b+1), f (p+k) := Finset.sum_range_add _ _ _
    _ = _ := by rw [hsmall, hlarge, mul_add]

end

end BinomialPowerSums.Companions
