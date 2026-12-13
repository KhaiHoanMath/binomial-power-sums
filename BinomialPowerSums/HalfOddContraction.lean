import BinomialPowerSums.HalfOdd
import BinomialPowerSums.AlternatingReduction
import BinomialPowerSums.SeedDigits

/-! # Contraction of signed rows at arbitrary high digit

A two-digit signed binomial deformation factors after reduction. The
low digit contributes its undeformed signed sum and the high digit
retains its entire deformation. In degree one the identity lifts to a
uniform congruence for rational coefficients throughout the interval
from the prime up to its square.
-/

namespace BinomialPowerSums.HalfBlocks
open Finset PowerSeries Companions LucasRelations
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

/-- Signed deformation with arbitrary high digit and sparse weights. -/
theorem signed_contraction (p a b s : ℕ) (hp : p.Prime) (ho : Odd p) (hb : b < p)
    (w : ℕ → ZMod p) (hw : ∀ i<p*a+b, ¬p∣i+1 → w i=0) :
    row (-1) (s+1) (p*a+b) w = (signedRow (s+1) b : PowerSeries (ZMod p)) *
      row (-1) (s+1) a (fun i ↦ w (p*(i+1)-1)) := by
  let N := p*a+b
  let u (i : ℕ) := w (p*(i+1)-1)
  let A := PowerSeries (ZMod p)
  let f (k : ℕ) : A := (-1)^k * (N.choose k : A)^(s+1) *
    (side w k * side (fun i ↦ -w i) (N-k))^(s+1)
  let E (c : ℕ) : A := (-1)^c * (a.choose c : A)^(s+1) *
    (side u c * side (fun i ↦ -u i) (a-c))^(s+1)
  let S (k : ℕ) : A := (-1)^k * (b.choose k : A)^(s+1)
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
    have hpos := partial_block p c k N hp.pos (hk.trans_lt hb) (by
      have := Nat.mul_le_mul_left p hc; dsimp [N]; omega) w hw
    have hneg := partial_block p (a-c) (b-k) N hp.pos ((Nat.sub_le _ _).trans_lt hb)
      (hrest ▸ Nat.sub_le _ _) (fun i=> -w i) hw'
    simp only [f, S, E, pow_add, pow_mul, ho.neg_one_pow,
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

  have hd : row (-1) (s+1) N w = ∑ k ∈ range (p*(a+1)), f k := by
    have he : row (-1) (s+1) N w = ∑ k ∈ range (N+1), f k := by simp [row,f]
    rw [he]
    apply sum_subset (range_mono (by unfold N; rw [Nat.mul_succ]; omega))
    intro k _ hk
    have hnk : N < k := by simpa using hk
    simp [f,Nat.choose_eq_zero_of_lt hnk]
  have he : row (-1) (s+1) a u = ∑ i ∈ range (a+1), E i := by simp [row,E]
  have hs : (signedRow (s+1) b : A) = ∑ k ∈ range (b+1), S k := by
    simp only [A,S,signedRow,Int.cast_sum,Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,
      Int.cast_natCast]
  change row (-1) (s+1) N w = _ * row (-1) (s+1) a u
  rw [hd,sum_blocks,he,hs,Finset.mul_sum]
  exact sum_congr rfl fun c hc ↦ hfull c (mem_range_succ_iff.mp hc)

/-- Lifting the contraction in the linear coefficient. -/
theorem signed_first_digit (p a b s : ℕ) (hp : p.Prime) (ho : Odd p) (hb : b < p)
    (hl : p ≤ p*a+b) (hu : p*a+b < p^2) :
    padicNorm p ((p:ℚ) * coeff 1 (row (-1) (s+1) (p*a+b) reciprocalWeight) -
      (signedRow (s+1) b : ℚ) * coeff 1 (row (-1) (s+1) a reciprocalWeight)) < 1 := by
  let : Fact p.Prime := ⟨hp⟩
  let N := p*a+b
  let M := Nat.lcmUpto N
  let D := M/p
  have hM : p*D = M := Nat.mul_div_cancel' (Finset.dvd_lcm (f := id)
    (mem_Icc.mpr ⟨hp.pos,hl⟩ : p ∈ Icc 1 N))
  have hunit : ¬p ∣ D := by
    simpa only [pow_one] using primePower_lcm_unit (a := 1) hp (by simpa only [pow_one] using hl) hu
  let w (i : ℕ) : ℤ := (M/(i+1) : ℕ)
  let v (i : ℕ) : ZMod p := (M/(i+1) : ℕ)
  let u (i : ℕ) : ℤ := (D/(i+1) : ℕ)
  have hd (i : ℕ) (hi : i < a) : i+1 ∣ D := by
    apply Nat.dvd_of_mul_dvd_mul_left hp.pos
    rw [hM]
    exact Finset.dvd_lcm (f := id) (mem_Icc.mpr ⟨Nat.mul_pos hp.pos (Nat.succ_pos i),
      (Nat.mul_le_mul_left p hi).trans (Nat.le_add_right _ _)⟩ : p*(i+1) ∈ Icc 1 N)
  have hv : ∀ i < N, ¬p ∣ i+1 → v i = 0 := by
    intro i hi hn
    apply (ZMod.natCast_eq_zero_iff _ _).mpr
    exact primePower_lcm_weight_vanishes (a := 1) hp (by simpa only [pow_one] using hl) hi
      (by simpa only [pow_one] using hn)
  let z := coeff 1 (row (-1) (s+1) N w)
  let y := coeff 1 (row (-1) (s+1) a u)
  have hZ : (M:ℚ) * coeff 1 (row (-1) (s+1) N reciprocalWeight) = z := by
    simpa only [coeff_rescale,pow_one,coeff_map,Int.coe_castRingHom] using congrArg (coeff 1)
      (rescale_row_eq_integer (-1) (s+1) N M (fun _ hi ↦ succ_dvd_rowLCM hi))
  have hY : (D:ℚ) * coeff 1 (row (-1) (s+1) a reciprocalWeight) = y := by
    simpa only [coeff_rescale,pow_one,coeff_map,Int.coe_castRingHom] using congrArg (coeff 1)
      (rescale_row_eq_integer (-1) (s+1) a D hd)
  let φ := Int.castRingHom (ZMod p)
  have hred : PowerSeries.map φ (row (-1) (s+1) N w) =
      PowerSeries.C (signedRow (s+1) b : ZMod p) * PowerSeries.map φ (row (-1) (s+1) a u) := by
    have hm : PowerSeries.map φ (row (-1) (s+1) N w) = row (-1) (s+1) N v := by
      simp only [φ,map_row,w,v,Int.coe_castRingHom,Int.cast_natCast]
    rw [hm,signed_contraction p a b s hp ho hb v hv,map_row,map_intCast]
    congr 1
    apply row_congr_weights
    intro i _
    simp only [v,u,φ,Int.coe_castRingHom,Int.cast_natCast,Nat.sub_add_cancel
      (Nat.mul_pos hp.pos (Nat.succ_pos i)),← hM,Nat.mul_div_mul_left _ _ hp.pos]
  have hres : (z : ZMod p) = (signedRow (s+1) b : ZMod p)*(y:ZMod p) := by
    simpa only [φ,coeff_map,Int.coe_castRingHom,coeff_C_mul] using congrArg (coeff 1) hred
  have hdiv : (p:ℤ) ∣ z - signedRow (s+1) b * y := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,Int.cast_mul,sub_eq_zero]
    exact hres
  have h := (padicNorm.int_lt_one_iff _).mpr hdiv
  have he : ((z - signedRow (s+1) b * y : ℤ) : ℚ) =
      (D:ℚ) * ((p:ℚ) * coeff 1 (row (-1) (s+1) N reciprocalWeight) -
      (signedRow (s+1) b : ℚ) * coeff 1 (row (-1) (s+1) a reciprocalWeight)) := by
    rw [Int.cast_sub,Int.cast_mul,← hZ,← hY,← hM,Nat.cast_mul]
    ring
  rw [he,padicNorm.mul,(padicNorm.nat_eq_one_iff _).mpr hunit,one_mul] at h
  exact h

end
end BinomialPowerSums.HalfBlocks
