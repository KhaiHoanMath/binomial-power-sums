import BinomialPowerSums.SignedFreedomTowerStep

/-!
# Successive signed companion indices

The extra indices form an arbitrary subset of the integers at least two.
Its assignment to the exponents need not be injective. A given exponent
may recur at every intermediate index below its selected final index.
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

def extra (s : ι → ℕ) (a : κ → ι) (k : κ → ℕ) (i : κ) : ℚ⟦X⟧ :=
  coordinate (s (a i)) (k i)

abbrev Below (k : κ → ℕ) (n : ℕ) := {i : κ // k i ≤ n}

def family (s j : ι → ℕ) (a : κ → ι) (k : κ → ℕ) (v : ν → ℚ⟦X⟧) (n : ℕ) :
    ι ⊕ (Below k n ⊕ ν) → L :=
  Sum.elim (fun i => rationalLift (stage s j n i))
    (Sum.elim (fun i => rationalLift (extra s a k i.val)) (fun i => rationalLift (v i)))

/-- The induction starts after the first companions have been selected,
so the same argument accommodates a separately supplied first stage. -/
theorem prefixes (s j : ι → ℕ) (hs : ∀ i,3 ≤ s i) (hj : ∀ i,0 < j i)
    (hw : ∀ i,j i < (s i+1)/2) (a : κ → ι) (k : κ → ℕ)
    (hk : ∀ i,2 ≤ k i) (hkj : ∀ i,k i < j (a i)) (hinj : Function.Injective k)
    (v : ν → ℚ⟦X⟧) (hv : ∀ m,2 ≤ m → ∀ i, First (2*m-1) (v i) 0)
    (hi : AlgebraicIndependent E (Sum.elim (fun i => rationalLift (stage s j 1 i))
      (fun i => rationalLift (v i)))) (n : ℕ) (hn : 0 < n) :
    AlgebraicIndependent E (family s j a k v n) := by
  classical
  induction n, hn using Nat.le_induction with
  | base =>
    let e : ι ⊕ (Below k 1 ⊕ ν) → ι ⊕ ν := Sum.elim Sum.inl (Sum.elim
      (fun i => False.elim ((show ¬ k i.val ≤ 1 by have := hk i.val; omega) i.property))
      Sum.inr)
    have hin : Function.Injective e := by
      have he : Function.LeftInverse (Sum.map id Sum.inr) e := by
        rintro (i|(i|i))
        · rfl
        · have := hk i.val
          have := i.property
          omega
        · rfl
      exact he.injective
    convert hi.comp e hin using 1
    funext z
    rcases z with i|(i|i)
    · rfl
    · have := hk i.val
      have := i.property
      omega
    · rfl
  | succ n hn ih =>
    let w : Below k n ⊕ ν → ℚ⟦X⟧ := Sum.elim (fun i => extra s a k i.val) v
    have hw0 (i : Below k n ⊕ ν) : First (2*(n+1)-1) (w i) 0 := by
      cases i with
      | inl i =>
        have hki := hk i.val
        have hle := i.property
        exact (coordinate_first _ _ (by have := hs (a i.val); omega)
          (show 0 < k i.val by omega) ((hkj i.val).trans (hw _))).raise (by omega)
      | inr i => exact hv (n+1) (by omega) i
    have h := advance s j hs hj hw n hn w hw0 (by
      convert ih using 1
      funext z
      rcases z with i|(i|i) <;> rfl)
    by_cases hnew : ∃ i, k i = n+1
    · obtain ⟨b,hb⟩ := hnew
      have hh := h.2 (a b) (by rw [← hb]; exact hkj b)
      let e : ι ⊕ (Below k (n+1) ⊕ ν) → Option (ι ⊕ (Below k n ⊕ ν)) :=
        Sum.elim (fun i => some (Sum.inl i)) (Sum.elim
          (fun i => if h : k i.val ≤ n then some (Sum.inr (Sum.inl ⟨i.val,h⟩)) else none)
          (fun i => some (Sum.inr (Sum.inr i))))
      let q : Option (ι ⊕ (Below k n ⊕ ν)) → ι ⊕ (Below k (n+1) ⊕ ν) := fun o =>
        o.elim (Sum.inr (Sum.inl ⟨b,hb.le⟩))
          (Sum.map id (Sum.map (fun i => ⟨i.val,i.property.trans (Nat.le_succ n)⟩) id))
      have he (i : Below k (n+1)) (hh : ¬ k i.val ≤ n) : i.val = b :=
        hinj (by have := i.property; omega)
      have hin : Function.Injective e := by
        apply Function.LeftInverse.injective (g:=q)
        rintro (i|(i|i))
        · rfl
        · simp only [e,Sum.elim_inl,Sum.elim_inr]
          split
          · rfl
          · rename_i hlt
            exact congrArg (fun z : Below k (n+1) => Sum.inr (Sum.inl z))
              (Subtype.ext (he i hlt).symm)
        · rfl
      convert hh.comp e hin using 1
      funext z
      rcases z with i|(i|i)
      · rfl
      · by_cases hlt : k i.val ≤ n
        · simp only [Function.comp_apply,e,Sum.elim_inr,Sum.elim_inl,dif_pos hlt]
          rfl
        · simp only [Function.comp_apply,e,Sum.elim_inr,Sum.elim_inl,
            Option.elim_none,family,extra,he i hlt,hb,dif_neg (Nat.not_succ_le_self n)]
      · rfl
    · have hle (i : Below k (n+1)) : k i.val ≤ n := by
        have hne : k i.val ≠ n+1 := fun h => hnew ⟨i.val,h⟩
        have := i.property
        omega
      let inc : Below k (n+1) → Below k n := fun i => ⟨i.val,hle i⟩
      have hinc : Function.Injective inc := fun _ _ h => Subtype.ext (congrArg (fun z : Below k n => z.val) h)
      let e := Sum.map (id : ι → ι) (Sum.map inc (id : ν → ν))
      have he : Function.Injective e := Sum.map_injective.mpr
        ⟨Function.injective_id,Sum.map_injective.mpr ⟨hinc,Function.injective_id⟩⟩
      convert h.1.comp e he using 1
      funext z
      rcases z with i|(i|i) <;> rfl


end
end BinomialPowerSums.SignedFreedom.Tower
