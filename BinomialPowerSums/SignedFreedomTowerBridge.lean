import BinomialPowerSums.SignedFreedomPair

/-!
# A signed first row alongside the ordinary harmonic data

The corrected signed row has a double pole at the full prime. It is
therefore independent of the ordinary velocities and all zero-constant
signed harmonic differences, and fixed by the ordinary operations of
weights at least three.
-/

namespace BinomialPowerSums.SignedFreedom.Tower.Later

open PowerSeries Filter PrimeJet SharedPrime CompanionJets Coincident HarmonicDigits
open CompanionBlocks WeightedPrimeBlocks
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

local notation "E" => field seeds
local notation "L" => LaurentSeries ℂ

variable {ι κ ν : Type*} {s m : ℕ}

theorem corrected_fixed (hs : 3 ≤ s) (hm : 3 ≤ m) :
    First m (Digits.corrected s) 0 := by
  have ha : Safe 2 (Digits.corrected s) := by
    filter_upwards [Digits.initial_integral hs,eventually_gt_atTop 4,rational_norm_le_one
      (Digits.lead (s+1))⁻¹] with p h ho hu hp
    let : Fact p.Prime := ⟨hp⟩
    refine ⟨h hp,?_⟩
    intro n hn
    have hh := Digits.full_approx hp (by omega) (show 1 ≤ s by omega)
    have hn' : 2*n < p^2 := by nlinarith
    have hbound := padicNorm.nonarchimedean.trans
      (max_le (hh.first hp _ hn').le (hh.base _ hn'))
    rw [map_sub,sub_add_cancel,coeff_C_mul] at hbound
    have hu' : padicNorm p ((-1:ℚ)^n) = 1 := by
      rcases neg_one_pow_eq_or ℚ n with h|h <;> rw [h] <;> simp
    rw [Digits.scaled,mul_left_comm,padicNorm.mul]
    refine mul_le_one₀ (hu hp) (padicNorm.nonneg _) ?_
    rw [mul_left_comm,padicNorm.mul,hu',one_mul]
    exact hbound
  have hb : First 3 (Digits.corrected s) 0 := by
    refine ⟨by decide,?_,?_⟩
    · filter_upwards [ha] with p h hp
      let : Fact p.Prime := ⟨hp⟩
      refine ⟨(h hp).1,?_⟩
      intro n hn
      rw [show (3:ℕ)=2+1 from rfl,pow_succ',mul_assoc,padicNorm.mul]
      exact mul_le_one₀ (padicNorm.of_nat _) (padicNorm.nonneg _) ((h hp).2 n hn)
    · intro n
      filter_upwards [ha,eventually_gt_atTop n] with p h ho hp
      let : Fact p.Prime := ⟨hp⟩
      rw [map_zero,sub_zero,show (3:ℕ)=2+1 from rfl,pow_succ',mul_assoc,padicNorm.mul]
      exact (mul_le_of_le_one_right (padicNorm.nonneg _)
        ((h hp).2 (p+n) (by omega))).trans_lt (padicNorm.padicNorm_p_lt_one hp.one_lt)
  rcases hm.eq_or_lt with rfl|h
  · exact hb
  · exact hb.raise h

theorem supported {x a : ℚ⟦X⟧} (h : First 1 x a) :
    Supported id 1 (rationalLift x) := by
  refine ⟨x,?_,rfl⟩
  intro d
  filter_upwards [h.safe,eventually_gt_atTop (3*d+3)] with p h ho hp _ n hn
  let : Fact p.Prime := ⟨hp⟩
  have hn' : n ≤ p+d := hn
  rw [allowance]
  split
  next hbefore =>
    have hb : 3*n ≤ 2*p := hbefore
    apply Nat.le_of_lt_succ
    apply (HalfBlocks.scale_lt_iff hp (by decide : 0<1) _).mp
    rw [pow_one,padicNorm.mul]
    exact (mul_le_of_le_one_right (padicNorm.nonneg _)
      ((h hp).1 n (by omega))).trans_lt (padicNorm.padicNorm_p_lt_one hp.one_lt)
  next =>
    apply Nat.le_of_lt_succ
    apply (HalfBlocks.scale_lt_iff hp (by decide : 0<1+1) _).mp
    rw [pow_succ',mul_assoc,padicNorm.mul]
    exact (mul_le_of_le_one_right (padicNorm.nonneg _)
      ((h hp).2 n (by omega))).trans_lt (padicNorm.padicNorm_p_lt_one hp.one_lt)

def velocities (p q : ℕ) (r : ι → ℕ) (v : κ → ℚ⟦X⟧) (o : Option (ι ⊕ κ)) : ℚ⟦X⟧ :=
  o.elim (velocity p q) (Sum.elim (fun i => remainder p q (r i)) v)

theorem initial_data [Finite ι] [Finite κ]
    (p q : ℕ) (hp : 3 ≤ p) (hpq : p < q) (r : ι → ℕ)
    (hr : ∀ i,3 ≤ r i) (hinj : Function.Injective r) (hne : ∀ i,r i ≠ p ∧ r i ≠ q)
    (v : κ → ℚ⟦X⟧) (hv : ∀ i,OddDigitLaw.EventualLaw (v i))
    (hz : ∀ i,coeff 0 (v i)=0) (hlin : LinearIndependent ℚ v) (hs : 3 ≤ s) :
    AlgebraicIndependent E (fun o => rationalLift
      (velocities p q r (fun a : Option κ => a.elim (Digits.corrected s) v) o)) := by
  have h := CompanionBlocks.stages p q hp hpq r (fun _ => 2) hr hinj hne
    (fun _ => by decide) v hv hz hlin 1
  let w := velocities p q r v
  have hw : AlgebraicIndependent E (fun i => rationalLift (w i)) := by
    convert h.comp (Option.map Sum.inl) (Option.map_injective Sum.inl_injective) using 1
    funext x
    rcases x with _|(i|i) <;> rfl
  have hnew : AlgebraicIndependent E (fun o : Option (Option (ι ⊕ κ)) =>
      o.elim (rationalLift (Digits.corrected s)) (fun i => rationalLift (w i))) := by
    apply (hw.option_iff_transcendental _).mpr
    apply over_adjoin
    apply (Digits.corrected_jump hs).over_field tendsto_id
    rintro z (h|⟨(_|(i|i)),rfl⟩)
    · exact seeds_uniform _ _ _ h
    · exact supported (velocity_first p q hp (by omega))
    · exact supported (.of_full (remainder_first p q (r i) hp hpq (hr i)))
    · exact supported (CrossConstants.odd_weighted_full_constant (hv i) (hz i) 1 (by decide))
  let f : Option (ι ⊕ Option κ) → Option (Option (ι ⊕ κ))
    | none => some none
    | some (.inl i) => some (some (.inl i))
    | some (.inr none) => none
    | some (.inr (some i)) => some (some (.inr i))
  have hf : Function.Injective f := by
    rintro (_|(i|(_|i))) (_|(j|(_|j))) e <;> simp [f] at e ⊢ <;> assumption
  convert hnew.comp f hf using 1
  funext x
  rcases x with _|(i|(_|i)) <;> rfl

end
end BinomialPowerSums.SignedFreedom.Tower.Later
