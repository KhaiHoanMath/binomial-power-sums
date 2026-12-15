import BinomialPowerSums.CompanionBlocksStage
import Mathlib.Logic.Equiv.Set

/-!
# All stages of the two-reference tower

At each step the indices prescribed for this step are separated from
the other indices. Earlier rows and all unused velocities are fixed by
the new odd-weight operation. The two reference rows grow at each step,
whether or not any of the other exponents was assigned to this step.
-/

namespace BinomialPowerSums.Coincident.CompanionBlocks

open PowerSeries PrimeJet SharedPrime CompanionJets Companions
open HarmonicDigits HigherIndex WeightedPrimeBlocks FullPrimeBlocks
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

local notation "L" => LaurentSeries ℂ


def pair (p q : ℕ) (n : ℕ) (b : Bool) : ℚ⟦X⟧ :=
  if b then U (p-1) (n+1) else U (q-1) (n+1)

def stage {ι : Type*} (p q : ℕ) (r j : ι → ℕ) (k : ℕ) (i : ι) : ℚ⟦X⟧ :=
  if j i ≤ k then U (r i-1) (j i) else remainder p q (r i)

abbrev Index (ι κ : Type*) (k : ℕ) := Option ((ι ⊕ κ) ⊕ (Fin k × Bool))

def family {ι κ : Type*} (p q : ℕ) (r j : ι → ℕ) (v : κ → ℚ⟦X⟧) (k : ℕ) :
    Index ι κ k → ℚ⟦X⟧ :=
  fun o => o.elim (retained p q k)
    (Sum.elim (Sum.elim (stage p q r j k) v) (fun z => pair p q z.1.val z.2))

private def splitIndex {ι : Type*} (s : Set ι) (κ : Type*) (k : ℕ) [DecidablePred (· ∈ s)] :
    Index (s ⊕ (sᶜ : Set ι)) κ k ≃ Index ι κ k :=
  Equiv.optionCongr (Equiv.sumCongr
    (Equiv.sumCongr (Equiv.Set.sumCompl s) (Equiv.refl κ)) (Equiv.refl _))

private def select {ι : Type*} (s : Set ι) (κ : Type*) (k : ℕ) :
    s ⊕ Index (sᶜ : Set ι) κ k → Index ι κ k :=
  Sum.elim (fun i => some (Sum.inl (Sum.inl i.val)))
    (Option.map (Sum.map (Sum.map Subtype.val id) id))

private theorem select_injective {ι : Type*} (s : Set ι) (κ : Type*) (k : ℕ) :
    Function.Injective (select s κ k) := by
  classical
  let t : Set ι := sᶜ
  let f : Index (s ⊕ t) κ k → s ⊕ Index t κ k
    | none => .inr none
    | some (.inl (.inl (.inl i))) => .inl i
    | some (.inl (.inl (.inr i))) => .inr (some (.inl (.inl i)))
    | some (.inl (.inr a)) => .inr (some (.inl (.inr a)))
    | some (.inr z) => .inr (some (.inr z))
  let g : s ⊕ Index t κ k → Index (s ⊕ t) κ k :=
    Sum.elim (fun i => some (Sum.inl (Sum.inl (Sum.inl i))))
      (Option.map (Sum.map (Sum.map Sum.inr id) id))
  have hf : Function.LeftInverse f g := by
    rintro (i | (_ | ((a|b)|z))) <;> rfl
  have he : select s κ k=(splitIndex s κ k) ∘ g := by
    funext x
    rcases x with i | (_ | ((a|b)|z)) <;> rfl
  rw [he]
  exact (splitIndex s κ k).injective.comp hf.injective

private def insertPair (σ τ κ : Type*) (k : ℕ) :
    Index (σ ⊕ τ) κ (k+1) → Option (Option σ) ⊕ Index τ κ k
  | none => Sum.inr none
  | some (.inl (.inl (.inl i))) => Sum.inl (some (some i))
  | some (.inl (.inl (.inr i))) => Sum.inr (some (Sum.inl (Sum.inl i)))
  | some (.inl (.inr b)) => Sum.inr (some (Sum.inl (Sum.inr b)))
  | some (.inr (n,b)) => (finSuccEquivLast n).elim
      (if b then Sum.inl none else Sum.inl (some none))
      (fun m => Sum.inr (some (Sum.inr (m,b))))

private theorem insertPair_injective (σ τ κ : Type*) (k : ℕ) :
    Function.Injective (insertPair σ τ κ k) := by
  let f : Option (Option σ) ⊕ Index τ κ k → Index (σ ⊕ τ) κ (k+1)
    | .inl none => some (Sum.inr (Fin.last k,true))
    | .inl (some none) => some (Sum.inr (Fin.last k,false))
    | .inl (some (some i)) => some (Sum.inl (Sum.inl (Sum.inl i)))
    | .inr none => none
    | .inr (some (.inl (.inl i))) => some (Sum.inl (Sum.inl (Sum.inr i)))
    | .inr (some (.inl (.inr b))) => some (Sum.inl (Sum.inr b))
    | .inr (some (.inr (n,b))) => some (Sum.inr (n.castSucc,b))
  suffices Function.LeftInverse f (insertPair σ τ κ k) from this.injective
  rintro (_ | (((i|i)|u)|⟨n,b⟩))
  · rfl
  · rfl
  · rfl
  · rfl
  · refine Fin.lastCases ?_ (fun m => ?_) n
    · cases b <;> simp [insertPair,f]
    · simp [insertPair,f]

/-- The invariant and the two growing reference families are retained
through every finite stage. -/
theorem stages {ι κ : Type*} [Finite ι] [Finite κ]
    (p q : ℕ) (hp : 3 ≤ p) (hpq : p < q) (r j : ι → ℕ)
    (hr : ∀ i,3 ≤ r i) (hinj : Function.Injective r)
    (hne : ∀ i,r i ≠ p ∧ r i ≠ q) (hj : ∀ i,0 < j i)
    (v : κ → ℚ⟦X⟧) (hv : ∀ i,OddDigitLaw.EventualLaw (v i))
    (hz : ∀ i,coeff 0 (v i)=0) (hlin : LinearIndependent ℚ v) (k : ℕ) :
    AlgebraicIndependent (field seeds) (fun z => rationalLift (family p q r j v k z)) := by
  classical
  induction k with
  | zero =>
    let e : Index ι κ 0 ≃ Option (ι ⊕ κ) :=
      Equiv.optionCongr (Equiv.sumEmpty (ι ⊕ κ) (Fin 0 × Bool))
    convert (initial p q hp hpq r hr hinj hne v hv hz hlin).comp e e.injective using 1
    funext z
    rcases z with _ | ((i|b)|⟨n,u⟩)
    · rfl
    · change rationalLift (stage p q r j 0 i) = rationalLift (remainder p q (r i))
      rw [stage,if_neg (by have := hj i; omega)]
    · rfl
    · exact Fin.elim0 n
  | succ k ih =>
    let s : Set ι := {i | j i=k+1}
    let t : Set ι := sᶜ
    let rest : (t ⊕ κ) ⊕ (Fin k × Bool) → ℚ⟦X⟧ :=
      Sum.elim (Sum.elim (fun i => stage p q r j k i.val) v)
        (fun z => pair p q z.1.val z.2)
    have hold : AlgebraicIndependent (field seeds)
        (Sum.elim (fun i : s => rationalLift (remainder p q (r i.val)))
          (fun o : Index t κ k => rationalLift (o.elim (retained p q k) rest))) := by
      convert ih.comp (select s κ k) (select_injective s κ k) using 1
      funext z
      rcases z with i | (_ | ((i|b)|a))
      · change rationalLift (remainder p q (r i.val)) = rationalLift (stage p q r j k i.val)
        have he : j i.val=k+1 := i.property
        rw [stage,if_neg (by omega)]
      · rfl
      · rfl
      · rfl
      · rfl
    have hrest : ∀ i, WeightedPrimeBlocks.First (2*(k+1)-1) (rest i) 0 := by
      rintro ((i|b)|⟨n,u⟩)
      · change WeightedPrimeBlocks.First _ (stage p q r j k i.val) 0
        rw [stage]
        split
        · exact row_invariant (hj i.val) (by omega)
        · have h := WeightedPrimeBlocks.First.of_full
            (remainder_first p q (r i.val) hp hpq (hr i.val))
          by_cases he : k=0
          · rw [he]
            exact h
          · exact h.raise (by omega)
      · exact CrossConstants.odd_weighted_full_constant (hv b) (hz b) _ (by omega)
      · change WeightedPrimeBlocks.First _ (pair p q n.val u) 0
        rw [pair]
        split <;> exact row_invariant (by omega) (by have := n.isLt; omega)
    have hnew := recover_stage p q k hp hpq (fun i : s => r i.val)
      (fun i => hr i.val) rest hrest hold
    apply (algebraicIndependent_equiv (splitIndex s κ (k+1))).mp
    convert hnew.comp (insertPair s t κ k) (insertPair_injective s t κ k) using 1
    funext z
    rcases z with _ | (((i|i)|b)|⟨n,u⟩)
    · rfl
    · change rationalLift (stage p q r j (k+1) i.val) = rationalLift (U (r i.val-1) (k+1))
      have he : j i.val=k+1 := i.property
      simp only [stage,he,le_refl,if_true]
    · change rationalLift (stage p q r j (k+1) i.val) = rationalLift (stage p q r j k i.val)
      have he : j i.val ≠ k+1 := i.property
      have hh : (j i.val ≤ k+1) ↔ (j i.val ≤ k) := by omega
      simp only [stage,hh]
    · rfl
    · refine Fin.lastCases ?_ (fun m => ?_) n
      · cases u <;> simp [insertPair,splitIndex,family,pair]
      · simp [insertPair,splitIndex,family,rest]

end
end BinomialPowerSums.Coincident.CompanionBlocks
