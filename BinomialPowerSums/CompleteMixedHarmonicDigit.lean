import BinomialPowerSums.OrdinarySecondDigitTangent

/-!
# The harmonic insertion one digit further

The high-digit insertion is multiplied by the same two-digit factor
as a deformed binomial row. The contribution of the low insertion is
the harmonic numerator times the high seed. All skew terms sum to zero.
-/

namespace BinomialPowerSums.Coincident.OrdinarySquare

open Finset PowerSeries Companions Companions.OddBlocks LucasRelations
noncomputable section
set_option maxHeartbeats 550000

variable {p a b c k r : ℕ}

private theorem sum_side {R : Type*} [CommRing R] (w : ℕ → R) (n : ℕ) :
    coeff 1 (side w n) = ∑ i ∈ range n, w i := by
  induction n with
  | zero => simp [side,coeff_one]
  | succ n ih =>
    rw [show side w (n+1) = side w n * geometric (w n) by simp [side,prod_range_succ],
      coeff_one_mul,ih,coeff_geometric,pow_one,sum_range_succ]
    simp [side]

private theorem partial_weight (hp : p.Prime) (ho : 2 < p) (ha : a < p) (hb : b < p) :
    ∑ i ∈ range (p*a+b), weights p i =
      (∑ i ∈ range a, shortWeights p i) + (p:R p) * den p * H p b := by
  rw [← sum_side,side_digits hp ho (weights_cleared hp ha hb) hb le_rfl,contract_weights hp,
    coeff_one_mul,sum_side,sum_side,← Finset.mul_sum]
  simp [side,H]

private def W (r n : ℕ) (w : ℕ → R p) (k : ℕ) :=
  (r:R p) * ((∑ i ∈ range n,w i) - ∑ i ∈ range k,w i)

private theorem weighted (w : ℕ → R p) (r b : ℕ) :
    harmonicRow r b w = ∑ k ∈ range (b+1), A p r b k * W r b w k := by
  simp only [harmonicRow,W,A,Finset.mul_sum,mul_left_comm]

private theorem entry_weight (hp : p.Prime) (ho : 2 < p) (ha : a < p) (hb : b < p)
    (hc : c ≤ a) (hk : k ≤ b) (r : ℕ) :
    A p r (p*a+b) (p*c+k) * W r (p*a+b) (weights p) (p*c+k) =
    (A p r b k + p*a*(A p r b k * B p r b k) - p*c*(A p r b k * T p r b k)) *
       (A p r a c * W r a (shortWeights p) c) +
    p*den p*(A p r b k * W r b (inv p) k)*A p r a c := by
  have hw : W r (p*a+b) (weights p) (p*c+k) =
      W r a (shortWeights p) c + p*den p*W r b (inv p) k := by
    unfold W
    rw [partial_weight hp ho ha hb,partial_weight hp ho (hc.trans_lt ha) (hk.trans_lt hb)]
    unfold H
    ring
  rw [hw,A_digits hp hb hc hk]
  linear_combination (A p r a c * A p r b k * (a * B p r b k - c * T p r b k) *
    den p * W r b (inv p) k) * nil p

private theorem block_weight (hp : p.Prime) (ho : 2 < p) (hr : 2 ≤ r)
    (ha : a < p) (hb : b < p) (hc : c ≤ a) :
    (∑ k ∈ range p, A p r (p*a+b) (p*c+k) * W r (p*a+b) (weights p) (p*c+k)) =
    ((ordinary r b:R p) + p*a*S p r b) * (A p r a c * W r a (shortWeights p) c) +
    p*den p*S p r b*A p r a c := by
  have hcut : (∑ k ∈ range p, A p r (p*a+b) (p*c+k) * W r (p*a+b) (weights p) (p*c+k)) =
      ∑ k ∈ range (b+1), A p r (p*a+b) (p*c+k) * W r (p*a+b) (weights p) (p*c+k) := by
    symm
    apply Finset.sum_subset (Finset.range_mono hb)
    intro k hk hn
    have hbk : b < k := by simp only [mem_range] at hn; omega
    have hz : ((p*a+b).choose (p*c+k) : ZMod p) = 0 := by
      simpa only [pow_one,Nat.choose_eq_zero_of_lt hbk,Nat.cast_zero,zero_mul] using
        choose_primePower_blocks p 1 a c b k hp (by simpa) (by simpa using mem_range.mp hk)
    have hd := (pow_dvd_pow p hr).trans (pow_dvd_pow_of_dvd
      ((ZMod.natCast_eq_zero_iff _ _).mp hz) r)
    rw [A,← Nat.cast_pow,(ZMod.natCast_eq_zero_iff _ _).mpr hd,zero_mul]
  have hscalar (n : ℕ) : (∑ k ∈ range (n+1), A p r n k) = (ordinary r n:R p) :=
    by simp [A,ordinary]
  rw [hcut,sum_congr rfl (fun k hk ↦ entry_weight hp ho ha hb hc (mem_range_succ_iff.mp hk) r),
    sum_add_distrib,←Finset.sum_mul,←Finset.sum_mul,sum_sub_distrib,sum_add_distrib,
    ←Finset.mul_sum,←Finset.mul_sum,←Finset.mul_sum,hscalar,deformation_zero,
    ←S,←weighted,←ordinarySquare_harmonic,mul_zero,sub_zero]

theorem harmonic_uniform (hp : p.Prime) (ho : 2 < p) (hr : 2 ≤ r) (ha : a < p) (hb : b < p) :
    harmonicRow r (p*a+b) (weights p) =
      ((ordinary r b:R p) + p*a*S p r b) * harmonicRow r a (shortWeights p) +
      p*den p*S p r b*(ordinary r a:R p) := by
  have ht : harmonicRow r (p*a+b) (weights p) =
      ∑ k ∈ range (p*(a+1)), A p r (p*a+b) k * W r (p*a+b) (weights p) k := by
    rw [weighted]
    apply sum_subset (range_mono (by rw [Nat.mul_succ]; omega))
    intro k _ hk
    have hnk : p*a+b < k := by simpa using hk
    simp [A,Nat.choose_eq_zero_of_lt hnk,show r ≠ 0 by omega]
  rw [ht,sum_blocks,sum_congr rfl (fun c hc ↦ block_weight hp ho hr ha hb
      (mem_range_succ_iff.mp hc)),sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,← weighted]
  simp [A,ordinary]

end
end BinomialPowerSums.Coincident.OrdinarySquare
