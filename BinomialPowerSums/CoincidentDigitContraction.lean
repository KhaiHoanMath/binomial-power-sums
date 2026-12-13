import BinomialPowerSums.HalfOddContraction
import BinomialPowerSums.SharedPrimeResidue

/-!
# Prime-block contractions with unrestricted high digit

The first two ordinary prime blocks do not exhaust the arithmetic data.
For every high digit `a`, sparse-weight contraction factors the row at
`p*a+b` as the high-digit deformation times the low-digit seed. The identity
holds for the entire deformation series. All prime and row bounds are explicit;
no independence assertion is assumed.
-/

namespace BinomialPowerSums.Coincident
open Finset PowerSeries Companions LucasRelations Filter ArithmeticTransfer
open scoped PowerSeries
noncomputable section

theorem sparse_partial_block {R : Type*} [CommRing R] (p c d N : ℕ) (hp : 0 < p)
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

/-- Ordinary deformation with arbitrary high digit and sparse weights. -/
theorem ordinary_contraction (p a b s : ℕ) (hp : p.Prime) (hb : b < p)
    (w : ℕ → ZMod p) (hw : ∀ i<p*a+b, ¬p∣i+1 → w i=0) :
    row 1 (s+1) (p*a+b) w = (ordinary (s+1) b : PowerSeries (ZMod p)) *
      row 1 (s+1) a (fun i ↦ w (p*(i+1)-1)) := by
  let N := p*a+b
  let u (i : ℕ) := w (p*(i+1)-1)
  let A := PowerSeries (ZMod p)
  let f (k : ℕ) : A := (N.choose k : A)^(s+1) *
    (side w k * side (fun i ↦ -w i) (N-k))^(s+1)
  let E (c : ℕ) : A := (a.choose c : A)^(s+1) *
    (side u c * side (fun i ↦ -u i) (a-c))^(s+1)
  let S (k : ℕ) : A := (b.choose k : A)^(s+1)
  have hbin (c k : ℕ) (hk : k < p) :
      (N.choose (p*c+k) : A) = (b.choose k : A) * (a.choose c : A) := by
    have hc := congrArg (PowerSeries.C (R := ZMod p))
      (choose_primePower_blocks p 1 a c b k hp (by simpa) (by simpa))
    simpa only [N,pow_one,map_natCast,map_mul] using hc
  have hw' : ∀ i<N, ¬p∣i+1 → -w i=0 := fun i hi hn => by rw [hw i hi hn, neg_zero]
  have hterm (c k : ℕ) (hc : c ≤ a) (hk : k ≤ b) : f (p*c+k) = S k * E c := by
    have hrest : N - (p*c+k) = p*(a-c) + (b-k) := by
      have hpc := Nat.mul_le_mul_left p hc
      rw [Nat.mul_sub_left_distrib]
      dsimp [N]
      omega
    have hpos := sparse_partial_block p c k N hp.pos (hk.trans_lt hb) (by
      have := Nat.mul_le_mul_left p hc; dsimp [N]; omega) w hw
    have hneg := sparse_partial_block p (a-c) (b-k) N hp.pos ((Nat.sub_le _ _).trans_lt hb)
      (hrest ▸ Nat.sub_le _ _) (fun i=> -w i) hw'
    simp only [f, S, E,
      hbin c k (hk.trans_lt hb), hrest, hpos, hneg, u, mul_pow]
    ring
  have hshort (c : ℕ) (hc : c ≤ a) :
      (∑ k ∈ range (b+1), f (p*c+k)) = (∑ k ∈ range (b+1), S k) * E c := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl (fun k hk => hterm c k hc (mem_range_succ_iff.mp hk))
  have hfull (c : ℕ) (hc : c ≤ a) :
      (∑ k ∈ range p, f (p*c+k)) = (∑ k ∈ range (b+1), S k) * E c := by
    rw [← hshort c hc]
    symm
    apply Finset.sum_subset (Finset.range_mono hb)
    intro k hk hn
    have hbk : b < k := by simp only [mem_range] at *; omega
    simp [f, hbin c k (mem_range.mp hk), Nat.choose_eq_zero_of_lt hbk]

  have hd : row 1 (s+1) N w = ∑ k ∈ range (p*(a+1)), f k := by
    have he : row 1 (s+1) N w = ∑ k ∈ range (N+1), f k := by simp [row,f]
    rw [he]
    apply sum_subset (range_mono (by unfold N; rw [Nat.mul_succ]; omega))
    intro k _ hk
    have hnk : N < k := by simpa using hk
    simp [f,Nat.choose_eq_zero_of_lt hnk]
  have he : row 1 (s+1) a u = ∑ i ∈ range (a+1), E i := by simp [row,E]
  have hs : (ordinary (s+1) b : A) = ∑ k ∈ range (b+1), S k := by
    simp only [A,S,ordinary,Nat.cast_sum,Nat.cast_pow]
  change row 1 (s+1) N w = _ * row 1 (s+1) a u
  rw [hd,sum_blocks,he,hs,Finset.mul_sum]
  exact sum_congr rfl fun c hc ↦ hfull c (mem_range_succ_iff.mp hc)


end
end BinomialPowerSums.Coincident
