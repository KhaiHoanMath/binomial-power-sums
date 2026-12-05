import BinomialPowerSums.PrimePowers
import Mathlib.Data.Nat.Choose.Lucas

/-! # The two surviving blocks in an ordinary shifted prime-power row

Lucas's theorem reduces the binomial coefficients in row `p^a+b` to copies
of row `b` at the two endpoints. Exactly one geometric factor survives in
each copy, with opposite signs at the two ends.
-/

namespace BinomialPowerSums.Companions

open Finset PowerSeries

noncomputable section

/-- Splitting both indices into blocks of length `p^a` factors
the binomial coefficient modulo `p`. -/
theorem choose_primePower_blocks (p a C c B k : ℕ) (hp : p.Prime)
    (hB : B < p^a) (hk : k < p^a) :
    ((p^a*C+B).choose (p^a*c+k) : ZMod p) =
      (B.choose k : ZMod p) * (C.choose c : ZMod p) := by
  let : Fact p.Prime := ⟨hp⟩
  induction a generalizing B k with
  | zero =>
    simp only [pow_zero, Nat.lt_one_iff] at hB hk
    simp [hB, hk]
  | succ a ih =>
    have hd (m n : ℕ) : (p^(a+1)*m+n)/p = p^a*m+n/p := by
      rw [pow_succ', Nat.mul_assoc, Nat.add_comm (p * _), Nat.add_mul_div_left _ _ hp.pos,
        Nat.add_comm]
    have hm (m n : ℕ) : (p^(a+1)*m+n)%p = n%p := by
      rw [pow_succ', Nat.mul_assoc, Nat.add_comm (p * _), Nat.add_mul_mod_self_left]
    have hB' : B / p < p^a := (Nat.div_lt_iff_lt_mul hp.pos).2 (by simpa [pow_succ] using hB)
    have hk' : k / p < p^a := (Nat.div_lt_iff_lt_mul hp.pos).2 (by simpa [pow_succ] using hk)
    have luc (N K : ℕ) : (N.choose K : ZMod p) =
        ((N%p).choose (K%p) : ZMod p) * ((N/p).choose (K/p) : ZMod p) := by
      rw [← Nat.cast_mul, ZMod.natCast_eq_natCast_iff]
      exact Choose.choose_modEq_choose_mod_mul_choose_div_nat
    rw [luc (p^(a+1)*C+B) (p^(a+1)*c+k), hm, hm, hd, hd, ih (B := B/p) (k := k/p) hB' hk',
      ← mul_assoc, ← luc B k]

/-- The prime-to-`p` part of the row multiplier, when the largest
power of `p` among the indices `1,…,N` is `p^a`. -/
theorem primePower_lcm_unit {p a N : ℕ} (hp : p.Prime) (hlo : p^a ≤ N) (hhi : N < p^(a+1)) :
    ¬p ∣ Nat.lcmUpto N / p^a := by
  have hP : 0 < p^a := pow_pos hp.pos _
  have hd : p^a ∣ Nat.lcmUpto N := Finset.dvd_lcm (f := id)
    (mem_Icc.mpr ⟨hP,hlo⟩ : p^a ∈ Icc 1 N)
  have hpos := Nat.div_pos (Nat.le_of_dvd (Nat.lcmUpto_pos _) hd) hP
  have hlog : p.log N = a :=
    (Nat.log_eq_iff (.inr ⟨hp.one_lt, (hP.trans_le hlo).ne'⟩)).2 ⟨hlo,hhi⟩
  intro h
  have hc := hp.factorization_pos_of_dvd hpos.ne' h
  simp [Nat.factorization_div hd, Finsupp.tsub_apply, Nat.factorization_lcmUpto _ hp,
    hlog, hp.factorization_pow] at hc

/-- Clearing a deformed row by its least common multiple kills the weight
at every index not divisible by the designated power of `p`. -/
theorem primePower_lcm_weight_vanishes {p a N i : ℕ} (hp : p.Prime) (hlo : p^a ≤ N)
    (hi : i < N) (hn : ¬p^a ∣ i+1) : p ∣ Nat.lcmUpto N / (i+1) := by
  have hd : p^a ∣ Nat.lcmUpto N := Finset.dvd_lcm (f := id)
    (mem_Icc.mpr ⟨pow_pos hp.pos _,hlo⟩ : p^a ∈ Icc 1 N)
  have hi' := succ_dvd_rowLCM (N := N) (i := i) hi
  by_contra hc
  have hcop := (hp.coprime_iff_not_dvd.mpr hc).pow_left a
  exact hn (hcop.dvd_of_dvd_mul_left (by rwa [Nat.div_mul_cancel hi']))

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

/-- Reduction of the shifted prime-power row in the deformation variable. -/
theorem ordinary_shifted_primePower_residue_row (p a b s : ℕ) (hp : p.Prime)
    (hb : b < p^a) (w : ℕ → ZMod p) (hw : ∀ i < p^a+b, i+1 ≠ p^a → w i = 0) :
    row 1 (s+1) (p^a+b) w = (ordinary (s+1) b : PowerSeries (ZMod p)) *
      (geometric (-(w (p^a-1)))^(s+1) + geometric (w (p^a-1))^(s+1)) := by
  let P := p^a
  have hP : 0 < P := pow_pos hp.pos _
  change b < P at hb
  have hlo (k : ℕ) (hk : k < P) :
      ((P+b).choose k : PowerSeries (ZMod p)) = (b.choose k : PowerSeries (ZMod p)) := by
    simpa [P] using congrArg (PowerSeries.C (R := ZMod p))
      (choose_primePower_blocks p a 1 0 b k hp hb hk)
  have hhi (k : ℕ) (hk : k < P) :
      ((P+b).choose (P+k) : PowerSeries (ZMod p)) = (b.choose k : PowerSeries (ZMod p)) := by
    simpa [P] using congrArg (PowerSeries.C (R := ZMod p))
      (choose_primePower_blocks p a 1 1 b k hp hb hk)
  let f (k : ℕ) : PowerSeries (ZMod p) := ((P+b).choose k : PowerSeries (ZMod p))^(s+1) *
    (side w k * side (fun i => -w i) (P+b-k))^(s+1)
  have hw' : ∀ i < P+b, i+1 ≠ P → -w i = 0 := fun i hi hn => by simp [hw i hi hn]
  have hsmall : (∑ k ∈ range P, f k) =
      (ordinary (s+1) b : PowerSeries (ZMod p)) * geometric (-w (P-1))^(s+1) := by
    have hcut : ∑ k ∈ range P, f k = ∑ k ∈ range (b+1), f k := by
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
    simp [f, hlo k (by omega), side_sparse hP (by omega : k ≤ P+b) w hw,
      side_sparse hP (Nat.sub_le _ _) _ hw', show ¬P ≤ k by omega, show P ≤ P+b-k by omega]
  have hlarge : (∑ k ∈ range (b+1), f (P+k)) =
      (ordinary (s+1) b : PowerSeries (ZMod p)) * geometric (w (P-1))^(s+1) := by
    simp only [ordinary, Nat.cast_sum, Nat.cast_pow, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k hk
    have hkb := mem_range_succ_iff.mp hk
    simp [f, hhi k (by omega), side_sparse hP (by omega : P+k ≤ P+b) w hw,
      side_sparse hP (Nat.sub_le _ _) _ hw', show ¬P ≤ P+b-(P+k) by omega]
  calc
    _ = ∑ k ∈ range (P+(b+1)), f k := by simp [row, f, P, Nat.add_assoc]
    _ = (∑ k ∈ range P, f k) + ∑ k ∈ range (b+1), f (P+k) := Finset.sum_range_add _ _ _
    _ = _ := by rw [hsmall, hlarge, mul_add]

/-- After reduction modulo `p`, the sparse-weight row at `p+b` is a
multiple of the two pole factors, with multiplier `F_{s+1}(b)`. -/
theorem ordinary_shifted_residue_row (p b s : ℕ) (hp : p.Prime) (hb : b < p)
    (w : ℕ → ZMod p) (hw : ∀ i < p+b, i+1 ≠ p → w i = 0) :
    row 1 (s+1) (p+b) w = (ordinary (s+1) b : PowerSeries (ZMod p)) *
      (geometric (-(w (p-1)))^(s+1) + geometric (w (p-1))^(s+1)) := by
  simpa using ordinary_shifted_primePower_residue_row p 1 b s hp (by simpa using hb) w
    (by simpa using hw)

end

end BinomialPowerSums.Companions
