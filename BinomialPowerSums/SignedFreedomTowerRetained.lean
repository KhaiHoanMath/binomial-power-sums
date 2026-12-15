import BinomialPowerSums.SignedFreedomTowerBridge
import BinomialPowerSums.SignedFreedomTowerVelocities

/-!
# Retaining a corrected row with all harmonic velocities

The first full-prime pole of the corrected row has order two. After
the odd velocities have been reduced to differences, all the other
velocities have pole order at most one in this window. The reference
odd velocity is restored only after this full-prime step.
-/

namespace BinomialPowerSums.SignedFreedom

open PowerSeries Filter PrimeJet SharedPrime Coincident HarmonicDigits SignedHarmonicDigits
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

local notation "E" => field seeds
local notation "L" => LaurentSeries ℂ

variable {ι κ : Type*}

theorem Law.half_fixed {f : ℚ⟦X⟧} (hf : Law f) :
    WeightedHalfPrimeBlocks.First 1 f 0 := by
  apply WeightedHalfPrimeBlocks.First.of_half
  apply CrossConstants.half_constant_of_before_prime
  filter_upwards [hf.first.safe] with p h hp using (h hp).1

theorem Law.half_supported {f : ℚ⟦X⟧} (hf : Law f) :
    Supported HalfBlocks.m 0 (rationalLift f) := by
  refine ⟨f,?_,rfl⟩
  intro d
  have h := hf.before 1 (by
    intro i hi
    rw [show i=0 by omega,hf.constant_zero])
  filter_upwards [h,eventually_gt_atTop (2*d+5)] with p h ho hp _ n hn
  rw [h hp n (by unfold HalfBlocks.m at hn; omega)]
  exact Nat.zero_le _

/-- The same jump argument applies to any series with an initial
double pole and good half-prime windows. -/
theorem joint_with_jump (e : ι → ℕ) (he : ∀ i,3 ≤ e i) (hi : Function.Injective e)
    (f : κ → ℚ⟦X⟧) (hf : LinearIndependent ℚ f) (hp : ∀ i,Law (f i))
    (x : ℚ⟦X⟧) (hx : Supported HalfBlocks.m 0 (rationalLift x)) (hj : Jump id 1 x) :
    AlgebraicIndependent E
      (Sum.elim (fun i => rationalLift (halfReduced (e i)))
        (fun o : Option κ => rationalLift (o.elim x f))) := by
  let w := fun o : Option κ => o.elim x f
  have hw (o : Option κ) : Supported HalfBlocks.m 0 (rationalLift (w o)) := by
    cases o with
    | none => exact hx
    | some i => exact (hp i).half_supported
  apply Tower.reduced_of_joint w hw _ e he hi
  intro n u hu hz hl
  let v := Sum.elim (fun i => rationalLift (f i)) (fun i => rationalLift (u i))
  have h : AlgebraicIndependent E v :=
    ShortDigits.independent_of_linearIndependent f u hp hu hf hl
  have hnew : AlgebraicIndependent E (fun o : Option (κ ⊕ Fin n) =>
      o.elim (rationalLift x) v) := by
    apply (h.option_iff_transcendental _).mpr
    apply over_adjoin
    apply hj.over_field tendsto_id
    rintro z (h|⟨(i|i),rfl⟩)
    · exact seeds_uniform _ _ _ h
    · exact Tower.Later.supported (.of_full (hp i).first)
    · exact Tower.Later.supported (.of_full (CrossConstants.odd_full_constant (hu i) (hz i)))
  let a : Option κ ⊕ Fin n → Option (κ ⊕ Fin n) :=
    Sum.elim (Option.map Sum.inl) (fun i => some (Sum.inr i))
  have ha : Function.Injective a := by
    rintro ((_|i)|i) ((_|j)|j) h <;> simp [a] at h ⊢ <;> assumption
  convert hnew.comp a ha using 1
  funext z
  rcases z with (_|i)|i <;> rfl

/-- Keep an additional corrected first row at any admissible exponent. -/
theorem joint_corrected (e : ι → ℕ) (he : ∀ i,3 ≤ e i) (hi : Function.Injective e)
    (f : κ → ℚ⟦X⟧) (hf : LinearIndependent ℚ f) (hp : ∀ i,Law (f i))
    {s : ℕ} (hs : 3 ≤ s) :
    AlgebraicIndependent E
      (Sum.elim (fun i => rationalLift (halfReduced (e i)))
        (fun o : Option κ => rationalLift (o.elim (Digits.corrected s) f))) :=
  joint_with_jump e he hi f hf hp _ (Digits.corrected_supported hs) (Digits.corrected_jump hs)

end
end BinomialPowerSums.SignedFreedom
