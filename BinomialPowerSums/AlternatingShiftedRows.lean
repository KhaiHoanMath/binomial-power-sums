import BinomialPowerSums.AlternatingSeeds
import BinomialPowerSums.ShiftedRows

/-! # Three-block reduction in the alternating deformation

For `2b<p^a`, the binomial coefficients in row `2p^a+2b` split into
three blocks modulo `p`. If weights off the multiples of `p^a` vanish,
contraction separates the small binomial row from the deformed row at
index one.
-/

namespace BinomialPowerSums.Companions

open Finset PowerSeries

noncomputable section

private theorem partial_block {R : Type*} [CommRing R] (p c d N : ℕ) (hp : 0 < p)
    (hd : d < p) (hle : p*c+d ≤ N) (w : ℕ → R) (hw : ∀ i < N, ¬p ∣ i+1 → w i=0) :
    side w (p*c+d) = side (fun i => w (p*(i+1)-1)) c := by
  have he : side w (p*c+d) = side w (p*c) := by
    unfold side
    rw [Finset.prod_range_add]
    suffices (∏ i ∈ range d, geometric (w (p*c+i))) = 1 by rw [this, mul_one]
    apply Finset.prod_eq_one
    intro i hi
    have hi' := mem_range.mp hi
    rw [hw _ (by omega) ?_, geometric_zero]
    intro h
    have h' : p ∣ i+1 := by
      rw [Nat.add_assoc] at h
      exact (Nat.dvd_add_right (dvd_mul_right p c)).mp h
    have := Nat.le_of_dvd (Nat.succ_pos i) h'
    omega
  exact he.trans (contracted_side p c hp w (fun i hi => hw i (by omega)))

/-- The signed binomial row at `2(p^a+b)` separates as a product of the
signed row at `2b` and the two-weight deformation with row parameter two. -/
theorem alternating_shifted_primePower_row (p a b s : ℕ) (hp : p.Prime) (ho : p ≠ 2)
    (hb : 2*b < p^a)
    (w : ℕ → ZMod p) (hw : ∀ i<2*(p^a+b), ¬p^a∣i+1 → w i=0) :
    row (-1) (s+1) (2*(p^a+b)) w =
      ((∑ k ∈ range (2*b+1), (-1 : ℤ)^k * ((2*b).choose k : ℤ)^(s+1) : ℤ) :
        PowerSeries (ZMod p)) * row (-1) (s+1) 2 (fun i => w (p^a*(i+1)-1)) := by
  let : Fact p.Prime := ⟨hp⟩
  let P := p^a
  have hP : 0 < P := pow_pos hp.pos _
  have hodd : Odd P := (hp.odd_of_ne_two ho).pow
  let N := 2*(p^a+b)
  let B := 2*b
  let u (i : ℕ) := w (P*(i+1)-1)
  let A := PowerSeries (ZMod p)
  let f (k : ℕ) : A := (-1)^k * (N.choose k : A)^(s+1) *
    (side w k * side (fun i => -w i) (N-k))^(s+1)
  let E (c : ℕ) : A := (-1)^c * ((2 : ℕ).choose c : A)^(s+1) *
    (side u c * side (fun i => -u i) (2-c))^(s+1)
  let S (k : ℕ) : A := (-1)^k * (B.choose k : A)^(s+1)
  have hN : N=P*2+B := by dsimp [N,B,P]; ring
  have hbin (c k : ℕ) (hk : k < P) :
      (N.choose (P*c+k) : A) = (B.choose k : A) * ((2:ℕ).choose c : A) := by
    have hc := congrArg (PowerSeries.C (R := ZMod p))
      (choose_primePower_blocks p a 2 c B k hp hb hk)
    rw [hN]
    simpa only [map_natCast, map_mul] using hc
  have hw' : ∀ i<N, ¬P∣i+1 → -w i=0 := fun i hi hn => by rw [hw i hi hn, neg_zero]
  have hterm (c k : ℕ) (hc : c ≤ 2) (hk : k ≤ B) : f (P*c+k) = S k * E c := by
    have hrest : N - (P*c+k) = P*(2-c) + (B-k) := by
      have hpc := Nat.mul_le_mul_left P hc
      rw [Nat.mul_sub_left_distrib]
      omega
    have hpos := partial_block P c k N hP (hk.trans_lt hb) (by
      have := Nat.mul_le_mul_left P hc; omega) w hw
    have hneg := partial_block P (2-c) (B-k) N hP ((Nat.sub_le _ _).trans_lt hb)
      (hrest ▸ Nat.sub_le _ _) (fun i=> -w i) hw'
    simp only [f, S, E, pow_add, pow_mul, hodd.neg_one_pow,
      hbin c k (hk.trans_lt hb), hrest, hpos, hneg, u, mul_pow]
    ring
  have hshort (c : ℕ) (hc : c ≤ 2) :
      (∑ k ∈ range (B+1), f (P*c+k)) = (∑ k ∈ range (B+1), S k) * E c := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl (fun k hk => hterm c k hc (mem_range_succ_iff.mp hk))
  have hfull (c : ℕ) (hc : c ≤ 2) :
      (∑ k ∈ range P, f (P*c+k)) = (∑ k ∈ range (B+1), S k) * E c := by
    rw [← hshort c hc]
    symm
    apply Finset.sum_subset (Finset.range_mono hb)
    intro k hk hn
    have hbk : B < k := by simp only [mem_range] at *; omega
    simp [f, hbin c k (mem_range.mp hk), Nat.choose_eq_zero_of_lt hbk]
  have hd : row (-1) (s+1) N w = ∑ k ∈ range (P+P+(B+1)), f k := by
    simp [row, f, show P+P+(B+1) = N+1 by omega]
  change row (-1) (s+1) N w = _
  rw [hd, Finset.sum_range_add, Finset.sum_range_add]
  have hzero := hfull 0 (by decide)
  have hone := hfull 1 (by decide)
  have htwo := hshort 2 (by decide)
  simp only [mul_zero, zero_add, mul_one, Nat.mul_two] at hzero hone htwo
  rw [hzero, hone, htwo]
  have hseed : row (-1) (s+1) 2 u = E 0 + E 1 + E 2 := by
    simp [row, E, Finset.sum_range_succ]
    ring
  change _ = _ * row (-1) (s+1) 2 u
  rw [hseed]
  have ha : ((∑ k ∈ range (2*b+1), (-1 : ℤ)^k * ((2*b).choose k : ℤ)^(s+1) : ℤ) : A) =
      ∑ k ∈ range (B+1), S k := by
    simp only [A, B, S, Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast]
  rw [ha]
  ring

/-- The signed binomial row at `2(p+b)` separates as a product of the
signed row at `2b` and the two-weight deformation with row parameter two. -/
theorem alternating_shifted_row (p b s : ℕ) (hp : p.Prime) (ho : p ≠ 2) (hb : 2*b<p)
    (w : ℕ → ZMod p) (hw : ∀ i<2*(p+b), ¬p∣i+1 → w i=0) :
    row (-1) (s+1) (2*(p+b)) w =
      ((∑ k ∈ range (2*b+1), (-1 : ℤ)^k * ((2*b).choose k : ℤ)^(s+1) : ℤ) :
        PowerSeries (ZMod p)) * row (-1) (s+1) 2 (fun i => w (p*(i+1)-1)) := by
  simpa only [pow_one] using
    alternating_shifted_primePower_row p 1 b s hp ho (by simpa using hb) w (by simpa using hw)

end

end BinomialPowerSums.Companions
