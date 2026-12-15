import BinomialPowerSums.CompanionBlocksRotatingMixed

/-!
# Keeping unused signed harmonic quotients

For each signed exponent choose a final companion index. At the first
step only the quotients with final index one are replaced. All the
other quotients stay in the independent family, available as nonzero
velocities at subsequent indices.
-/

namespace BinomialPowerSums.SignedFreedom.Tower

open PowerSeries PrimeJet CompanionJets Coincident HarmonicDigits SignedHarmonicDigits
open SignedPrescribed WeightedHalfPrimeBlocks
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

local notation "E" => field seeds
local notation "L" => LaurentSeries ℂ

variable {ι κ ν : Type*}

/-- The companion at its final index, or its velocity while waiting. -/
def stage (s j : ι → ℕ) (n : ℕ) (i : ι) : ℚ⟦X⟧ :=
  if j i ≤ n then coordinate (s i) (j i) else halfReduced (s i)

/-- Move the subfamily indexed by a subset to the front. -/
def split (A : Set ι) (κ : Type*) [DecidablePred (fun i => i ∈ A)] :
    A ⊕ ((Aᶜ : Set ι) ⊕ κ) ≃ ι ⊕ κ :=
  (Equiv.sumAssoc A (Aᶜ : Set ι) κ).symm.trans
    (Equiv.sumCongr (Equiv.Set.sumCompl A) (Equiv.refl κ))

private theorem start_finite [Finite ι] [Finite ν] (s j : ι → ℕ)
    (hs : ∀ i,3 ≤ s i) (hj : ∀ i,0 < j i) (v : ν → ℚ⟦X⟧)
    (hv : ∀ i,First 1 (v i) 0)
    (hi : AlgebraicIndependent E (Sum.elim (fun i => rationalLift (halfReduced (s i)))
      (fun i => rationalLift (v i)))) :
    AlgebraicIndependent E (Sum.elim (fun i => rationalLift (stage s j 1 i))
      (fun i => rationalLift (v i))) := by
  classical
  let A : Set ι := {i | j i = 1}
  let B : Set ι := Aᶜ
  cases isEmpty_or_nonempty B with
  | inl he =>
    have h (i : ι) : j i = 1 := by
      by_contra h
      exact isEmptyElim (⟨i,h⟩ : B)
    simpa only [stage,h,le_rfl,if_true] using first_coordinates_joint s hs v hv hi
  | inr he =>
    have hu (i : ι) : First 1 (halfReduced (s i)) 2 := by
      have h := First.of_half (half_reduced_first (s i))
      rw [show (C (2:ℚ) : ℚ⟦X⟧) = 2 by norm_cast] at h
      exact h
    have ha (i : A) : First 1 (coordinate (s i.val) 1) (halfReduced (s i.val)) :=
      coordinate_first (s i.val) 1 (by have := hs i.val; omega) (by decide)
        (by have := hs i.val; omega)
    have h := first_replace_mixed_joint (fun i : A => coordinate (s i.val) 1)
      (fun i : A => halfReduced (s i.val)) (fun i : B => halfReduced (s i.val)) v ha
      (fun i => hu i.val) (fun i => hu i.val) hv (by
        convert hi.comp (split A ν) (split A ν).injective using 1
        funext z
        rcases z with i|(i|i) <;> rfl)
    apply (algebraicIndependent_equiv (split A ν)).mp
    convert h using 1
    funext z
    rcases z with i|(i|i)
    · have hji : j i.val = 1 := i.property
      change rationalLift (stage s j 1 i.val) = rationalLift (coordinate (s i.val) 1)
      rw [stage,hji,if_pos le_rfl]
    · have hji : j i.val ≠ 1 := i.property
      change rationalLift (stage s j 1 i.val) = rationalLift (halfReduced (s i.val))
      rw [stage,if_neg (by have := hj i.val; omega)]
    · rfl

/-- This replacement works with arbitrary index types, also for the
invariant family. -/
theorem start (s j : ι → ℕ)
    (hs : ∀ i,3 ≤ s i) (hj : ∀ i,0 < j i) (v : ν → ℚ⟦X⟧)
    (hv : ∀ i,First 1 (v i) 0)
    (hi : AlgebraicIndependent E (Sum.elim (fun i => rationalLift (halfReduced (s i)))
      (fun i => rationalLift (v i)))) :
    AlgebraicIndependent E (Sum.elim (fun i => rationalLift (stage s j 1 i))
      (fun i => rationalLift (v i))) := by
  classical
  apply algebraicIndependent_of_finite_type
  intro t ht
  let A : Set ι := Sum.inl ⁻¹' t
  let B : Set ν := Sum.inr ⁻¹' t
  have ha : A.Finite := ht.preimage Sum.inl_injective.injOn
  have hb : B.Finite := ht.preimage Sum.inr_injective.injOn
  let := ha.fintype
  let := hb.fintype
  let inc : A ⊕ B → ι ⊕ ν := Sum.map Subtype.val Subtype.val
  have hinc : Function.Injective inc :=
    Sum.map_injective.mpr ⟨Subtype.val_injective,Subtype.val_injective⟩
  have h := start_finite (fun i : A => s i.val) (fun i : A => j i.val)
    (fun i => hs i.val) (fun i => hj i.val) (fun i : B => v i.val) (fun i => hv i.val) (by
      convert hi.comp inc hinc using 1
      funext z
      cases z <;> rfl)
  let sel : t → A ⊕ B
    | ⟨Sum.inl i,hi⟩ => Sum.inl ⟨i,hi⟩
    | ⟨Sum.inr i,hi⟩ => Sum.inr ⟨i,hi⟩
  have hsel : Function.Injective sel := by
    have hval (z : t) : inc (sel z)=z.val := by rcases z with ⟨i|i,_⟩ <;> rfl
    intro x y hxy
    apply Subtype.ext
    rw [← hval,← hval,hxy]
  convert h.comp sel hsel using 1
  funext z
  rcases z with ⟨i|i,_⟩ <;> rfl


end
end BinomialPowerSums.SignedFreedom.Tower
