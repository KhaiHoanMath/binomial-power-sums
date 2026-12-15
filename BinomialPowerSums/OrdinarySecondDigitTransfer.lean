import BinomialPowerSums.OrdinarySecondDigitWeights

/-!
# Arbitrary integral coefficients in digit relations

A relation with coefficient series that are integral throughout the
two-digit window yields constant-coefficient rational relations among
its terms of highest weight. We extract their coefficients one high
index at a time. The identities already obtained remove every carry
from earlier high indices.
-/

namespace BinomialPowerSums.Coincident.DigitTangent

open Finset Filter PowerSeries ArithmeticTransfer
open scoped PowerSeries
noncomputable section

variable {κ : Type*} [Fintype κ] {p a b : ℕ}

/-- The leading part of the digit expansion, without any tangent assumption. -/
def Leading (d : ℕ) (f : ℚ⟦X⟧) : Prop :=
  ∀ᶠ p : ℕ in atTop, ∀ hp : p.Prime,
    Small p (C ((p:ℚ)^d)*f - expand p hp.ne_zero f) ∧
      Bounded p (C ((p:ℚ)^d)*f)

theorem Law.leading {ι : Type*} [Fintype ι] {e : ι → ℕ}
    {d : ℕ} {f : ℚ⟦X⟧} {t : ι → ℚ⟦X⟧} (h : Law e d f t) : Leading d f := by
  filter_upwards [h] with p hh hp
  have hs := (hh hp).first hp
  refine ⟨hs,?_⟩
  simpa only [sub_add_cancel] using hs.bounded.add hp (hh hp).base

private theorem lower_small (hp : p.Prime) {d m : ℕ} (hd : d < m)
    {f : ℚ⟦X⟧} (h : Bounded p (C ((p:ℚ)^d)*f)) : Small p (C ((p:ℚ)^m)*f) := by
  let : Fact p.Prime := ⟨hp⟩
  have hs : Small p (C ((p:ℚ)^(m-d))) := by
    intro n _
    rw [coeff_C]
    split_ifs
    · rw [← Nat.cast_pow]
      exact (padicNorm.nat_lt_one_iff _).mpr (dvd_pow_self _ (by omega))
    · simp
  have hh := hs.mul hp h
  rwa [← mul_assoc,← map_mul,← pow_add,Nat.sub_add_cancel hd.le] at hh

theorem leading_sum (w : κ → ℕ) (f c : κ → ℚ⟦X⟧) (hf : ∀ i,Leading (w i) (f i))
    (hc : ∀ i,∀ᶠ p : ℕ in atTop,p.Prime → Bounded p (c i))
    (hrel : ∑ i,c i * f i = 0) (m : ℕ) (hm : ∀ i, c i ≠ 0 → w i ≤ m) :
    ∀ᶠ p : ℕ in atTop, ∀ hp : p.Prime,
      Small p (∑ i,c i * expand p hp.ne_zero (if w i=m then f i else 0)) := by
  filter_upwards [eventually_all.mpr hf,eventually_all.mpr hc] with p hF hC hp
  let : Fact p.Prime := ⟨hp⟩
  let s (i : κ) := expand p hp.ne_zero (if w i=m then f i else 0)
  have hs (i : κ) : Small p (c i * (C ((p:ℚ)^m)*f i - s i)) := by
    by_cases hz : c i = 0
    · rw [hz,zero_mul]
      exact Small.zero p
    apply (hC i hp).mul_small hp
    rcases (hm i hz).eq_or_lt with h | h
    · rw [show s i = expand p hp.ne_zero (f i) by simp [s,h],← h]
      exact (hF i hp).1
    · rw [show s i = 0 by simp [s,h.ne],sub_zero]
      exact lower_small hp h (hF i hp).2
  have ht : Small p (∑ i,c i * (C ((p:ℚ)^m)*f i - s i)) := by
    intro n hn
    rw [map_sum]
    exact padicNorm.sum_lt' (fun i _ ↦ hs i n hn) zero_lt_one
  simp only [mul_sub,sum_sub_distrib,mul_left_comm _ (C ((p:ℚ)^m)),← Finset.mul_sum,
    hrel,mul_zero,zero_sub] at ht
  intro n hn
  simpa only [map_neg,padicNorm.neg] using ht n hn

private theorem uncarry (hp : p.Prime) (hb : b < p) (f c : κ → ℚ⟦X⟧)
    (hz : ∀ q < a, ∀ k, ∑ i,coeff k (c i)*coeff q (f i) = 0) :
    coeff (p*a+b) (∑ i, c i * expand p hp.ne_zero (f i)) =
      ∑ i,coeff b (c i)*coeff a (f i) := by
  simp only [map_sum,coeff_mul]
  rw [sum_comm, Finset.sum_eq_single_of_mem (b,p*a)
    (HasAntidiagonal.mem_antidiagonal.mpr (by simp [add_comm]))]
  · simp only [coeff_expand_mul]
  rintro ⟨i,j⟩ hij hne
  have he : i+j=p*a+b := HasAntidiagonal.mem_antidiagonal.mp hij
  by_cases hd : p ∣ j
  · obtain ⟨q,rfl⟩ := hd
    have hq : q < a := by
      by_contra! h
      rcases h.eq_or_lt with rfl | hlt
      · exact hne (Prod.ext (by dsimp; omega) rfl)
      · have h' := Nat.mul_le_mul_left p hlt
        rw [Nat.mul_succ] at h'
        omega
    simp only [coeff_expand_mul]
    exact hz _ hq _
  · simp only [coeff_expand_of_not_dvd _ _ _ hd, mul_zero,sum_const_zero]

theorem extract_constants (f c : κ → ℚ⟦X⟧)
    (h : ∀ᶠ p : ℕ in atTop, ∀ hp : p.Prime,
      Small p (∑ i,c i * expand p hp.ne_zero (f i))) (b : ℕ) :
    ∑ i, coeff b (c i) • f i = 0 := by
  have hall (a b : ℕ) : ∑ i,coeff b (c i)*coeff a (f i) = 0 := by
    induction a using Nat.strong_induction_on generalizing b with
    | h a ih =>
      apply Tracks.zero_of_eventually_zero (x := fun _ ↦ 0) _
        (Filter.Eventually.of_forall fun _ _ ↦ rfl)
      filter_upwards [h,eventually_gt_atTop (a+b)] with p hh hbig hp
      have hn : p*a+b < p^2 := by
        have hlo := OrdinarySquare.digits_le (by omega : a < p) (by omega : b < p)
        have hp2 := pow_pos hp.pos 2
        omega
      have hv := hh hp _ hn
      rw [uncarry hp (by omega : b<p) f c ih] at hv
      rwa [zero_sub,padicNorm.neg]
  ext a
  rw [map_sum,map_zero]
  simpa only [coeff_smul,smul_eq_mul] using hall a b

theorem rational_transfer (w : κ → ℕ) (f c : κ → ℚ⟦X⟧) (hf : ∀ i,Leading (w i) (f i))
    (hc : ∀ i,∀ᶠ p : ℕ in atTop,p.Prime → Bounded p (c i))
    (hlin : LinearIndependent ℚ f) (hrel : ∑ i,c i * f i = 0) : ∀ i,c i = 0 := by
  classical
  by_contra! h
  obtain ⟨i,hi⟩ := h
  let s := univ.filter (fun i ↦ c i ≠ 0)
  obtain ⟨j,hj,hmax⟩ := exists_max_image s w ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  have hs := leading_sum w f c hf hc hrel (w j)
    (fun i hi ↦ hmax i (mem_filter.mpr ⟨mem_univ _,hi⟩))
  apply (mem_filter.mp hj).2
  ext b
  have hv : ∑ i, (if w i=w j then coeff b (c i) else 0) • f i = 0 := by
    convert extract_constants (fun i ↦ if w i=w j then f i else 0) c hs b using 1
    apply sum_congr rfl
    intro i _
    split_ifs <;> simp
  simpa using Fintype.linearIndependent_iff.mp hlin _ hv j

end
end BinomialPowerSums.Coincident.DigitTangent
