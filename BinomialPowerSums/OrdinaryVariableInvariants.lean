import BinomialPowerSums.OrdinaryFirstVariableStage
import BinomialPowerSums.OrdinaryVariableIndices
import BinomialPowerSums.CoincidentMixedInvariants

/-! # Individually prescribed ordinary rows retaining odd invariants

The odd harmonic differences used to recover an alternating family may
be retained throughout ordinary recovery, even when every ordinary
exponent has its own independently prescribed companion index.
-/

namespace BinomialPowerSums.Coincident.OrdinaryVariable
open PowerSeries PrimeJet SharedPrime CompanionJets Companions
open HarmonicDigits HigherIndex WeightedPrimeBlocks FullPrimeBlocks
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

/-- Recover a finite ordinary family at individually prescribed positive
indices, keeping any independent family fixed by all positive weights. -/
theorem finite_positive_with_invariants {ι κ : Type*} [Finite ι] [Finite κ]
    (r j : ι → ℕ) (hr : ∀ i,5 ≤ r i) (hj : ∀ i,0 < j i)
    (v : κ → ℚ⟦X⟧)
    (hv : ∀ k,0 < k → ∀ a,WeightedPrimeBlocks.First k (v a) 0)
    (hi : AlgebraicIndependent (field seeds)
      (Sum.elim (fun i ↦ rationalLift (affineHarmonic (r i)))
        (fun a ↦ rationalLift (v a)))) :
    AlgebraicIndependent (field seeds)
      (Sum.elim (fun i ↦ rationalLift (U (r i-1) (j i)))
        (fun a ↦ rationalLift (v a))) := by
  classical
  let s : Set ι := {i | j i=1}
  let t : Set ι := sᶜ
  let w : t ⊕ κ → ℚ⟦X⟧ := Sum.elim (fun i ↦ affineHarmonic (r i.val)) v
  let e : s ⊕ (t ⊕ κ) ≃ ι ⊕ κ :=
    (Equiv.sumAssoc s t κ).symm.trans
      (Equiv.sumCongr (Equiv.Set.sumCompl s) (Equiv.refl κ))
  have hold : AlgebraicIndependent (field seeds)
      (Sum.elim (fun i : s ↦ rationalLift (affineHarmonic (r i.val)))
        (fun a ↦ rationalLift (w a))) := by
    convert hi.comp e e.injective using 1
    funext z
    rcases z with i|(i|a) <;> rfl
  have hw (a : t ⊕ κ) : WeightedPrimeBlocks.First 1 (w a) 0 := by
    cases a with
    | inl i =>
      exact WeightedPrimeBlocks.First.of_full
        (affineHarmonic_first (r i.val) (by have := hr i.val; omega))
    | inr a => exact hv 1 (by decide) a
  have hfirst := recover_first_stage (fun i : s ↦ r i.val)
    (fun i ↦ hr i.val) w hw hold
  let fixed : Option s ⊕ κ → ℚ⟦X⟧ :=
    Sum.elim (fun o ↦ o.elim HarmonicDigits.a (fun i ↦ U (r i.val-1) 1)) v
  let q : t ⊕ (Option s ⊕ κ) → Option s ⊕ (t ⊕ κ) :=
    Sum.elim (fun i ↦ .inr (.inl i))
      (Sum.elim Sum.inl (fun a ↦ .inr (.inr a)))
  have hq : Function.Injective q := by
    rintro (i|(o|a)) (i'|(o'|a')) h <;> simp_all [q]
  have hstart : AlgebraicIndependent (field seeds)
      (Sum.elim (fun i : t ↦ rationalLift (affineHarmonic (r i.val)))
        (fun a ↦ rationalLift (fixed a))) := by
    convert hfirst.comp q hq using 1
    funext z
    rcases z with i|(o|a) <;> rfl
  have hfixed : ∀ k,2 ≤ k → ∀ a,
      WeightedPrimeBlocks.First (2*k-1) (fixed a) 0 := by
    intro k hk a
    rcases a with (_|i)|a
    · exact reference_invariant k hk
    · exact row_invariant (by decide) (by omega : 1 < k)
    · exact hv (2*k-1) (by omega) a
  have hhigher := finite_with_invariants (fun i : t ↦ r i.val)
    (fun i : t ↦ j i.val) (fun i ↦ hr i.val)
    (fun i ↦ by
      have hne : j i.val≠1 := i.property
      have hp := hj i.val
      omega)
    fixed ⟨.inl none,rfl⟩ hfixed hstart
  let p : (s ⊕ t) ⊕ κ → t ⊕ (Option s ⊕ κ) :=
    Sum.elim (Sum.elim (fun i ↦ .inr (.inl (some i))) Sum.inl)
      (fun a ↦ .inr (.inr a))
  have hp : Function.Injective p := by
    rintro ((i|i)|a) ((i'|i')|a') h <;> simp_all [p]
  let e' : (s ⊕ t) ⊕ κ ≃ ι ⊕ κ :=
    Equiv.sumCongr (Equiv.Set.sumCompl s) (Equiv.refl κ)
  apply (algebraicIndependent_equiv e').mp
  convert hhigher.comp p hp using 1
  funext z
  rcases z with (i|i)|a
  · change rationalLift (U (r i.val-1) (j i.val)) =
      rationalLift (U (r i.val-1) 1)
    rw [show j i.val=1 from i.property]
  · rfl
  · rfl

/-- Arbitrary independent odd harmonic differences coexist with a
finite family of ordinary companions at individually prescribed indices. -/
theorem finite_joint_odd_invariants {ι κ : Type*} [Finite ι] [Finite κ]
    (r j : ι → ℕ) (hr : ∀ i,5 ≤ r i) (hinj : Function.Injective r)
    (hj : ∀ i,0 < j i) (v : κ → ℚ⟦X⟧)
    (hv : ∀ a,OddDigitLaw.EventualLaw (v a))
    (hz : ∀ a,coeff 0 (v a)=0) (hlin : LinearIndependent ℚ v) :
    AlgebraicIndependent (field seeds)
      (Sum.elim (fun i ↦ rationalLift (U (r i-1) (j i)))
        (fun a ↦ rationalLift (v a))) := by
  have hrli : LinearIndependent ℚ (fun i ↦ affineHarmonic (r i)) :=
    OrdinaryPrescribedComplete.affine_independent.comp
      (fun i ↦ (⟨r i,hr i⟩ : {r : ℕ // 5 ≤ r}))
      (fun i k h ↦ hinj (congrArg Subtype.val h))
  apply finite_positive_with_invariants r j hr hj v
  · intro k hk a
    exact CrossConstants.odd_weighted_full_constant (hv a) (hz a) k hk
  · exact MixedDigits.independent_of_linearIndependent _ v
      (fun i ↦ affineHarmonic_law _ (by have := hr i; omega)) hv hrli hlin

end
end BinomialPowerSums.Coincident.OrdinaryVariable
