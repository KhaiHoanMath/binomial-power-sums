import BinomialPowerSums.SignedFreedomTowerBridge

/-!
# Later ordinary levels with arbitrary initial data

Begin the rotating construction at companion index two. The initial
family can contain coordinates whose denominators have order two at
the prime, provided it is independent together with the velocities.
-/

namespace BinomialPowerSums.SignedFreedom.Tower.Later

open Coincident CompanionBlocks

open PowerSeries PrimeJet SharedPrime CompanionJets Companions
open HarmonicDigits HigherIndex WeightedPrimeBlocks FullPrimeBlocks
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

local notation "L" => LaurentSeries ℂ

def pair (P Q : ℕ → ℕ) (n : ℕ) (b : Bool) : ℚ⟦X⟧ :=
  CompanionBlocks.pair (P n) (Q n) (n+1) b

def family {ι κ : Type*} (P Q : ℕ → ℕ) (r j : ι → ℕ) (v : κ → ℚ⟦X⟧) (k : ℕ) :
    Index ι κ k → ℚ⟦X⟧ :=
  fun o => o.elim (velocity (P 0) (Q 0))
    (Sum.elim (Sum.elim (CompanionBlocks.stage (P 0) (Q 0) r j (k+1)) v) (fun z => pair P Q z.1.val z.2))

def Source {ι : Type*} (P Q : ℕ → ℕ) (r j : ι → ℕ) (n a : ℕ) : Prop :=
  a=P 0 ∨ a=Q 0 ∨ ∃ i,r i=a ∧ n+2 < j i

def Ready {ι : Type*} (P Q : ℕ → ℕ) (r j : ι → ℕ) (k : ℕ) : Prop :=
  ∀ n,n < k → (∃ i,j i=n+2) →
    Source P Q r j n (P n) ∧ Source P Q r j n (Q n)

/-- The two references can change at every level. -/
theorem later_stages {ι κ : Type*} [Finite ι] [Finite κ]
    (P Q : ℕ → ℕ) (hP : ∀ n,3 ≤ P n) (hPQ : ∀ n,P n < Q n) (r j : ι → ℕ)
    (hr : ∀ i,3 ≤ r i) (hj : ∀ i,2 ≤ j i)
    (v : κ → ℚ⟦X⟧) (hv : ∀ m,3 ≤ m → ∀ i,WeightedPrimeBlocks.First m (v i) 0)
    (hi : AlgebraicIndependent (field seeds) (fun o => rationalLift (velocities (P 0) (Q 0) r v o)))
    (k : ℕ)
    (hready : Ready P Q r j k) :
    AlgebraicIndependent (field seeds) (fun z => rationalLift (family P Q r j v k z)) := by
  classical
  let p := P 0
  let q := Q 0
  have hp : 3 ≤ p := hP _
  have hpq : p < q := hPQ _
  induction k with
  | zero =>
    let e : Index ι κ 0 ≃ Option (ι ⊕ κ) :=
      Equiv.optionCongr (Equiv.sumEmpty (ι ⊕ κ) (Fin 0 × Bool))
    convert hi.comp e e.injective using 1
    funext z
    rcases z with _ | ((i|b)|⟨n,u⟩)
    · rfl
    · change rationalLift (CompanionBlocks.stage p q r j 1 i) = rationalLift (remainder p q (r i))
      rw [CompanionBlocks.stage,if_neg (by have := hj i; omega)]
    · rfl
    · exact Fin.elim0 n
  | succ k ih =>
    have hprev := ih (fun n hn => hready n (by omega))
    let s : Set ι := {i | j i=k+2}
    let t : Set ι := sᶜ
    let rest : (t ⊕ κ) ⊕ (Fin k × Bool) → ℚ⟦X⟧ :=
      Sum.elim (Sum.elim (fun i => CompanionBlocks.stage p q r j (k+1) i.val) v)
        (fun z => pair P Q z.1.val z.2)
    have hold : AlgebraicIndependent (field seeds)
        (Sum.elim (fun i : s => rationalLift (remainder p q (r i.val)))
          (fun o : Index t κ k => rationalLift (o.elim (velocity p q) rest))) := by
      convert hprev.comp (selectStage s κ k) (selectStage_injective s κ k) using 1
      funext z
      rcases z with i | (_ | ((i|b)|a))
      · change rationalLift (remainder p q (r i.val)) = rationalLift (CompanionBlocks.stage p q r j (k+1) i.val)
        have he : j i.val=k+2 := i.property
        rw [CompanionBlocks.stage,if_neg (by omega)]
      · rfl
      · rfl
      · rfl
      · rfl
    have hrest : ∀ i, WeightedPrimeBlocks.First (2*(k+2)-1) (rest i) 0 := by
      rintro ((i|b)|⟨n,u⟩)
      · change WeightedPrimeBlocks.First _ (CompanionBlocks.stage p q r j (k+1) i.val) 0
        rw [CompanionBlocks.stage]
        split
        · exact row_invariant (by have := hj i.val; omega) (by omega)
        · have h := WeightedPrimeBlocks.First.of_full
            (remainder_first p q (r i.val) hp hpq (hr i.val))
          exact h.raise (by omega)
      · exact hv _ (by omega) b
      · change WeightedPrimeBlocks.First _ (pair P Q n.val u) 0
        rw [pair,CompanionBlocks.pair]
        split <;> exact row_invariant (by omega) (by have := n.isLt; omega)
    have hnew : AlgebraicIndependent (field seeds)
        (Sum.elim (fun o : Option (Option s) => rationalLift
          (o.elim (U (P k-1) (k+2)) (fun l =>
            l.elim (U (Q k-1) (k+2)) (fun i => U (r i.val-1) (k+2)))))
          (fun o : Index t κ k => rationalLift (o.elim (velocity p q) rest))) := by
      have hav (a : ℕ) (h : Source P Q r j k a) : Rotating.Available p q rest a := by
        rcases h with h|h|⟨i,rfl,hi⟩
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · have ht : i ∈ t := by
            change ¬ j i=k+2
            omega
          refine Or.inr (Or.inr ⟨Sum.inl (Sum.inl ⟨i,ht⟩),?_⟩)
          change CompanionBlocks.stage p q r j (k+1) i=remainder p q (r i)
          rw [CompanionBlocks.stage,if_neg (by omega)]
      refine Rotating.recover p q (P k) (Q k) (k+2) hp hpq (hP k) (hPQ k) (by omega)
        (fun i : s => r i.val) (fun i => hr i.val) rest hrest ?_ hold
      rintro ⟨i⟩
      obtain ⟨h₁,h₂⟩ := hready k (by omega) ⟨i.val,i.property⟩
      exact ⟨hav _ h₁,hav _ h₂⟩
    apply (algebraicIndependent_equiv (splitIndex s κ (k+1))).mp
    convert hnew.comp (insertPair s t κ k) (insertPair_injective s t κ k) using 1
    funext z
    rcases z with _ | (((i|i)|b)|⟨n,u⟩)
    · rfl
    · change rationalLift (CompanionBlocks.stage p q r j (k+2) i.val) = rationalLift (U (r i.val-1) (k+2))
      have he : j i.val=k+2 := i.property
      simp only [CompanionBlocks.stage,he,le_refl,if_true]
    · change rationalLift (CompanionBlocks.stage p q r j (k+2) i.val) = rationalLift (CompanionBlocks.stage p q r j (k+1) i.val)
      have he : j i.val ≠ k+2 := i.property
      have hh : (j i.val ≤ k+2) ↔ (j i.val ≤ k+1) := by omega
      simp only [CompanionBlocks.stage,hh]
    · rfl
    · refine Fin.lastCases ?_ (fun m => ?_) n
      · cases u <;> simp [insertPair,splitIndex,family,pair,CompanionBlocks.pair]
      · simp [insertPair,splitIndex,family,rest]

end
end BinomialPowerSums.SignedFreedom.Tower.Later
