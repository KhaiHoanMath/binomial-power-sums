import BinomialPowerSums.SignedCompleteBound

/-!
# The marked insertion in the first prime row

In the insertion `t - k` the part `t` shifts the deformation degree by
one. Among the summands with a factor `k`, only the endpoint `k = p`
can contribute to the normalized residue. Thus its order is one less
than the deformation degree, with leading term read at row one.
-/

namespace BinomialPowerSums.SignedComplete

open PowerSeries Finset Filter Companions Coincident DigitTangent SignedHarmonicDigits
  SignedFreedom.Digits ArithmeticTransfer
open scoped PowerSeries
noncomputable section
set_option maxHeartbeats 700000

variable {p s j : ℕ}

private theorem bpow (hp : p.Prime) {x : ℚ⟦X⟧} (hx : Bounded p x) (k : ℕ) :
    Bounded p (x^k) := by
  induction k with
  | zero => rw [pow_zero]; exact Bounded.one p
  | succ k ih => rw [pow_succ]; exact ih.mul hp hx

private theorem side_bounded (hp : p.Prime) {n : ℕ} (hn : n < p) (w : ℕ → ℚ)
    (h : ∀ i, padicNorm p (w i) = padicNorm p (reciprocalWeight i)) :
    Bounded p (side w n) := by
  let : Fact p.Prime := ⟨hp⟩
  induction n with
  | zero => simp only [side,range_zero,prod_empty]; exact Bounded.one p
  | succ n ih =>
    rw [show side w (n+1)=side w n*geometric (w n) by simp [side,prod_range_succ]]
    apply (ih (by omega)).mul hp
    intro d hlt
    have hu : padicNorm p (w n) = 1 := by
      rw [h,reciprocalWeight,←one_div,padicNorm.div,(padicNorm.nat_eq_one_iff _).mpr
        (fun hd ↦ hn.not_ge (Nat.le_of_dvd (Nat.succ_pos _) hd)),div_one,padicNorm.one]
    rw [coeff_geometric]
    induction d with
    | zero => simp
    | succ d ih => rw [pow_succ,padicNorm.mul,hu,mul_one]; exact ih (by omega)

theorem scale_small (hp : p.Prime) {n : ℕ} (hn : 0 < n)
    {x : ℚ} (hx : padicNorm p x ≤ 1) : padicNorm p ((p:ℚ)^n*x) < 1 := by
  let : Fact p.Prime := ⟨hp⟩
  rw [padicNorm.mul]
  apply (mul_le_of_le_one_right (padicNorm.nonneg _) hx).trans_lt
  rw [←Nat.cast_pow]
  exact (padicNorm.nat_lt_one_iff _).mpr (dvd_pow_self _ hn.ne')

private theorem endpoint (hp : p.Prime) (r : ℕ) :
    DigitTangent.Small p (rescale (p:ℚ) (side reciprocalWeight p ^ r) -
      geometric (1:ℚ)^r) := by
  let : Fact p.Prime := ⟨hp⟩
  let x := side reciprocalWeight (p-1) ^ r
  have hb := bpow hp (side_bounded hp (show p-1<p by have := hp.pos; omega)
    reciprocalWeight (fun _ ↦ rfl)) r
  have hx : DigitTangent.Small p (rescale (p:ℚ) x-1) := by
    intro n hn
    rw [map_sub,coeff_rescale,coeff_one]
    split_ifs with h
    · subst n
      simp [coeff_zero_eq_constantCoeff_apply,x,side]
    · rw [sub_zero]
      exact scale_small hp (Nat.pos_of_ne_zero h) (hb n hn)
  have hu : Bounded p (geometric (1:ℚ)^r) := by
    apply bpow hp
    intro n _
    simp
  have hside : side reciprocalWeight p =
      side reciprocalWeight (p-1) * geometric (reciprocalWeight (p-1)) := by
    unfold side
    conv_lhs => rw [← Nat.sub_add_cancel hp.pos,prod_range_succ]
  rw [hside,mul_pow,map_mul,map_pow (rescale _) (geometric _),rescale_geometric,
    reciprocalWeight,Nat.sub_add_cancel hp.pos,mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hp.ne_zero)]
  simpa only [sub_mul,one_mul,x] using hx.mul hp hu

private def summand (r n k : ℕ) :=
  ((((-1:ℤ)^k * (n.choose k:ℤ)^r : ℤ) : ℚ⟦X⟧) *
    (side reciprocalWeight k * side (fun h => -reciprocalWeight h) (n-k))^r)

private theorem interior (hp : p.Prime) (r : ℕ) :
    Bounded p (∑ k ∈ range p, C (k:ℚ) * summand r p k) := by
  let : Fact p.Prime := ⟨hp⟩
  intro d hd
  rw [map_sum]
  apply padicNorm.sum_le' _ zero_le_one
  intro k hk
  by_cases hz : k=0
  · simp [hz]
  have h₁ := side_bounded hp (mem_range.mp hk) reciprocalWeight (fun _ ↦ rfl)
  have h₂ := side_bounded hp (show p-k<p from Nat.sub_lt hp.pos (Nat.pos_of_ne_zero hz))
    (fun i ↦ -reciprocalWeight i) (fun i ↦ padicNorm.neg _)
  let z := (-1:ℤ)^k*(p.choose k : ℤ)^r
  have h₃ : Bounded p (z:ℚ⟦X⟧) := by
    simpa only [map_intCast] using Bounded.constant _ (padicNorm.of_int (p:=p) z)
  exact ((Bounded.constant _ (padicNorm.of_nat k)).mul hp
    (h₃.mul hp (bpow hp (h₁.mul hp h₂) r))) d hd

private theorem insertion (r p : ℕ) (ho : Odd p) :
    markedRow r p 1 reciprocalWeight =
    row (-1) r p reciprocalWeight * X +
      C (p:ℚ) * side reciprocalWeight p ^ r -
      ∑ k ∈ range p, C (k:ℚ) * summand r p k := by
  have h : summand r p p = -side reciprocalWeight p ^ r := by
    simp [summand,ho.neg_one_pow,side]
  change ∑ k ∈ range (p+1), (C (1:ℚ)*X-C (k:ℚ))*summand r p k =
    (∑ k ∈ range (p+1),summand r p k) * X + _ - _
  simp only [map_one,one_mul,sub_mul,sum_sub_distrib,←mul_sum]
  rw [sum_range_succ (fun k ↦ C (k:ℚ) * summand r p k),h]
  ring_nf

theorem marked_raw_tracks (s j : ℕ) (hs : 1 ≤ s) (hj : 0 < j) :
    Tracks (fun p ↦ (p:ℚ)^(2*j-1) * coeff p (M (s+1) (2*j))) (HalfBlocks.amp s j) := by
  let d := 2*j-1
  have hd : 2*j=d+1 := by unfold d; omega
  have hz : 0 < d := by unfold d; omega
  have he : HalfBlocks.amp s j = coeff 1 (S (s+1) d) +
      coeff (2*j) (geometric (1:ℚ)^(s+1)) := by
    change (halfPrimeCoefficient s j:ℚ)/2 = _
    rw [←marker_one s j hj,M_at_one,hd,map_add,coeff_succ_mul_X,←S_at_one]
  filter_upwards [eventually_gt_atTop (2*j+2)] with p hp' hp
  let : Fact p.Prime := ⟨hp⟩
  have ho := hp.odd_of_ne_two (by omega)
  have hn : 2*j < p^2 := by nlinarith
  have h₀ := (signed_approx hp (by omega) (by omega : 2≤s+1) d).first hp p (by nlinarith)
  rw [map_sub,coeff_C_mul,plain,low,HarmonicDigits.coeff_trunc_expand,Nat.mod_self,
    Nat.div_self hp.pos,S_at_zero,if_pos rfl,one_mul] at h₀
  have h₁ := endpoint hp (s+1) (2*j) hn
  rw [map_sub,coeff_rescale] at h₁
  have h₂ := scale_small hp hz (interior hp (s+1) (2*j) hn)
  have h₃ := padicNorm.sub.trans_lt (max_lt
    (padicNorm.nonarchimedean.trans_lt (max_lt h₀ h₁)) h₂)
  rw [M,coeff_mk,insertion _ _ ho,map_sub,map_add,coeff_C_mul,he,hd,coeff_succ_mul_X]
  rw [hd,pow_succ] at h₃
  convert h₃ using 1
  congr 2
  simp only [S,coeff_mk,Nat.add_sub_cancel]
  ring_nf

end
end BinomialPowerSums.SignedComplete
