import BinomialPowerSums.OrdinaryVariableStage
import BinomialPowerSums.OrdinaryPrescribedComplete
import Mathlib.Logic.Equiv.Set

/-! # Ordinary companions with individually prescribed higher indices

The exponents are distinct, but each exponent may have its own companion
index at least two. There is no asymptotic cutoff. The proof keeps a
harmonic reference while replacing the unused harmonic velocities in
increasing order of the prescribed indices.
-/

namespace BinomialPowerSums.Coincident.OrdinaryVariable
open PowerSeries PrimeJet SharedPrime CompanionJets Companions
open HarmonicDigits HigherIndex WeightedPrimeBlocks FullPrimeBlocks
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

local notation "L" => LaurentSeries ℂ

/-- Recover finitely many higher-index rows while keeping every supplied
invariant. The fixed family includes the harmonic reference. -/
theorem finite_with_invariants {ι κ : Type*} [Finite ι] [Finite κ]
    (r j : ι → ℕ) (hr : ∀ i,5 ≤ r i) (hj : ∀ i,2 ≤ j i)
    (v : κ → ℚ⟦X⟧) (ha : ∃ k,v k=HarmonicDigits.a)
    (hv : ∀ k,2 ≤ k → ∀ i,WeightedPrimeBlocks.First (2*k-1) (v i) 0)
    (hi : AlgebraicIndependent (field seeds)
      (Sum.elim (fun i ↦ rationalLift (affineHarmonic (r i)))
        (fun i ↦ rationalLift (v i)))) :
    AlgebraicIndependent (field seeds)
      (Sum.elim (fun i ↦ rationalLift (U (r i-1) (j i)))
        (fun i ↦ rationalLift (v i))) := by
  classical
  let w : ι → ℕ := fun i ↦ j i-2
  let x : ι → ℚ⟦X⟧ := fun i ↦ U (r i-1) (j i)
  let y : ι → ℚ⟦X⟧ := fun i ↦ affineHarmonic (r i)
  let stage : ℕ → ι → ℚ⟦X⟧ := fun k i ↦ if w i < k then x i else y i
  have hstage (k : ℕ) : AlgebraicIndependent (field seeds)
      (Sum.elim (fun i ↦ rationalLift (stage k i))
        (fun i ↦ rationalLift (v i))) := by
    induction k with
    | zero => simpa only [stage,Nat.not_lt_zero,if_false] using hi
    | succ k ih =>
      let s : Set ι := {i | w i=k}
      let t : Set ι := sᶜ
      let rest : t ⊕ κ → ℚ⟦X⟧ := Sum.elim (fun i ↦ stage k i.val) v
      let e : s ⊕ (t ⊕ κ) ≃ ι ⊕ κ :=
        (Equiv.sumAssoc s t κ).symm.trans
          (Equiv.sumCongr (Equiv.Set.sumCompl s) (Equiv.refl κ))
      have heOld : (Sum.elim (fun i ↦ rationalLift (stage k i))
          (fun i ↦ rationalLift (v i))) ∘ e =
          Sum.elim (fun i : s ↦ rationalLift (y i.val))
            (fun i ↦ rationalLift (rest i)) := by
        funext z
        rcases z with i|(i|i)
        · change rationalLift (stage k i.val) = rationalLift (y i.val)
          have hw : w i.val=k := i.property
          simp only [stage,hw,lt_self_iff_false,if_false]
        · rfl
        · rfl
      have hold : AlgebraicIndependent (field seeds)
          (Sum.elim (fun i : s ↦ rationalLift (y i.val))
            (fun i ↦ rationalLift (rest i))) := by
        rw [← heOld]
        exact ih.comp e e.injective
      have hrest (z : t ⊕ κ) :
          WeightedPrimeBlocks.First (2*(k+2)-1) (rest z) 0 := by
        cases z with
        | inl i =>
          change WeightedPrimeBlocks.First (2*(k+2)-1) (stage k i.val) 0
          by_cases hw : w i.val < k
          · simp only [stage,if_pos hw]
            exact row_invariant (by have := hj i.val; omega)
              (by have := hj i.val; dsimp [w] at hw; omega)
          · simp only [stage,if_neg hw]
            exact harmonic_invariant (k+2) (r i.val) (by omega)
              (by have := hr i.val; omega)
        | inr i => exact hv (k+2) (by omega) i
      have haref : ∃ z,rest z=HarmonicDigits.a := by
        obtain ⟨a,ha⟩ := ha
        exact ⟨Sum.inr a,ha⟩
      have hnew := recover_stage (k+2) (by omega) (fun i : s ↦ r i.val)
        (fun i ↦ hr i.val) rest haref hrest hold
      have heNew : (Sum.elim (fun i ↦ rationalLift (stage (k+1) i))
          (fun i ↦ rationalLift (v i))) ∘ e =
          Sum.elim (fun i : s ↦ rationalLift (U (r i.val-1) (k+2)))
            (fun i ↦ rationalLift (rest i)) := by
        funext z
        rcases z with i|(i|i)
        · change rationalLift (stage (k+1) i.val) =
            rationalLift (U (r i.val-1) (k+2))
          have hw : w i.val=k := i.property
          have hjk : j i.val=k+2 := by have := hj i.val; dsimp [w] at hw; omega
          simp only [stage,hw,Nat.lt_succ_self,if_true,x,hjk]
        · change rationalLift (stage (k+1) i.val) = rationalLift (stage k i.val)
          have hw : w i.val≠k := i.property
          have he : (w i.val < k+1) ↔ (w i.val < k) := by omega
          simp only [stage,he]
        · rfl
      apply (algebraicIndependent_equiv e).mp
      rw [heNew]
      exact hnew
  let : Fintype ι := Fintype.ofFinite ι
  let N := Finset.univ.sup w+1
  have hN (i : ι) : w i < N := by
    have h := Finset.le_sup (f:=w) (Finset.mem_univ i)
    omega
  have he : (Sum.elim (fun i ↦ rationalLift (stage N i))
      (fun i ↦ rationalLift (v i))) =
      Sum.elim (fun i ↦ rationalLift (x i)) (fun i ↦ rationalLift (v i)) := by
    funext z
    cases z with
    | inl i => simp only [Sum.elim_inl,stage,if_pos (hN i)]
    | inr i => rfl
  rw [← he]
  exact hstage N

/-- Finite prescribed distinct exponents with arbitrary individual
indices at least two; the auxiliary deformation rows are unrestricted. -/
theorem finite_variable_higher_indices {ι : Type*} [Finite ι]
    (r j : ι → ℕ) (hr : ∀ i,5 ≤ r i) (hinj : Function.Injective r)
    (hj : ∀ i,2 ≤ j i) :
    AlgebraicIndependent (field seeds)
      (fun i ↦ rationalLift (U (r i-1) (j i))) := by
  have hlin : LinearIndependent ℚ (fun i ↦ affineHarmonic (r i)) :=
    OrdinaryPrescribedComplete.affine_independent.comp
      (fun i ↦ (⟨r i,hr i⟩ : {r : ℕ // 5 ≤ r}))
      (fun i k h ↦ hinj (congrArg Subtype.val h))
  have hvel := velocities_independent r (fun i ↦ by have := hr i; omega) hlin
  let v : Unit → ℚ⟦X⟧ := fun _ ↦ HarmonicDigits.a
  let e : ι ⊕ Unit → Option ι := Sum.elim some (fun _ ↦ none)
  have he : Function.Injective e := by
    intro i k hik
    cases i <;> cases k <;> simp_all [e]
  have hi : AlgebraicIndependent (field seeds)
      (Sum.elim (fun i ↦ rationalLift (affineHarmonic (r i)))
        (fun i ↦ rationalLift (v i))) := by
    convert hvel.comp e he using 1
    funext z
    cases z <;> rfl
  exact (finite_with_invariants r j hr hj v ⟨(),rfl⟩
    (fun k hk _ ↦ reference_invariant k hk) hi).comp Sum.inl Sum.inl_injective

/-- Arbitrarily many ordinary companion rows at distinct exponents,
each assigned its own index at least two, are jointly independent. -/
theorem variable_higher_indices {ι : Type*}
    (r j : ι → ℕ) (hr : ∀ i,5 ≤ r i) (hinj : Function.Injective r)
    (hj : ∀ i,2 ≤ j i) :
    AlgebraicIndependent (field seeds)
      (fun i ↦ series (ordinaryCompanion (r i) (j i))) := by
  apply algebraicIndependent_of_finite_type
  intro s hs
  let := hs.fintype
  have h := finite_variable_higher_indices (fun i : s ↦ r i.val) (fun i : s ↦ j i.val)
    (fun i ↦ hr i.val) (hinj.comp Subtype.val_injective) (fun i ↦ hj i.val)
  convert h using 1
  funext i
  simp only [Function.comp_apply,U,rationalLift_apply,lift_mk,
    Nat.sub_add_cancel (by have := hr i.val; omega : 1 ≤ r i.val)]

end
end BinomialPowerSums.Coincident.OrdinaryVariable
