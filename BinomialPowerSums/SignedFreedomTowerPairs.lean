import BinomialPowerSums.SignedFreedomTowerPair
import BinomialPowerSums.SignedFreedomTowerPrefix

/-!
# Pairs at arbitrary intermediate signed indices

At each selected index take two different exponents whose terminal
rows occur later. The same exponent may occur in many such pairs.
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

def choose (a b : κ → ι) (z : κ × Bool) : ι := if z.2 then a z.1 else b z.1

def index (k : κ → ℕ) (z : κ × Bool) : ℕ := k z.1

theorem pair_prefixes (s j : ι → ℕ) (hs : ∀ i,3 ≤ s i) (hj : ∀ i,0 < j i)
    (hw : ∀ i,j i < (s i+1)/2) (a b : κ → ι) (k : κ → ℕ)
    (hab : ∀ i,s (a i) < s (b i)) (hk : ∀ i,2 ≤ k i)
    (ha : ∀ i,k i < j (a i)) (hb : ∀ i,k i < j (b i)) (hinj : Function.Injective k)
    (v : ν → ℚ⟦X⟧) (hv : ∀ m,0 < m → ∀ i,∃ y,First (2*m-1) (v i) y)
    (hi : AlgebraicIndependent E (Sum.elim (fun i => rationalLift (stage s j 1 i))
      (fun i => rationalLift (v i)))) (n : ℕ) (hn : 0 < n) :
    AlgebraicIndependent E (family s j (choose a b) (index k) v n) := by
  classical
  let u := choose a b
  let l := index k
  have hl (z : κ × Bool) : 2 ≤ l z := hk z.1
  have hjl (z : κ × Bool) : l z < j (u z) := by
    rcases z with ⟨i,f⟩
    cases f
    · exact hb i
    · exact ha i
  induction n, hn using Nat.le_induction with
  | base =>
    let e : ι ⊕ (Below l 1 ⊕ ν) → ι ⊕ ν := Sum.elim Sum.inl (Sum.elim
      (fun i => False.elim ((show ¬ l i.val ≤ 1 by have := hl i.val; omega) i.property))
      Sum.inr)
    have hin : Function.Injective e := by
      have he : Function.LeftInverse (Sum.map id Sum.inr) e := by
        rintro (i|(i|i))
        · rfl
        · have := hl i.val
          have := i.property
          omega
        · rfl
      exact he.injective
    convert hi.comp e hin using 1
    funext z
    rcases z with i|(i|i)
    · rfl
    · have := hl i.val
      have : l i.val ≤ 1 := i.property
      omega
    · rfl
  | succ n hn ih =>
    let w : Below l n ⊕ ν → ℚ⟦X⟧ := Sum.elim (fun i => extra s u l i.val) v
    have hw0 (i : Below l n ⊕ ν) : ∃ y, First (2*n-1) (w i) y := by
      cases i with
      | inl i =>
        have hki := hl i.val
        have he := i.property
        have hx := coordinate_first _ _ (by have := hs (u i.val); omega)
          (show 0 < l i.val by omega) ((hjl i.val).trans (hw _))
        rcases he.eq_or_lt with h|h
        · rw [show 2*l i.val-1 = 2*n-1 by omega] at hx; exact ⟨_,hx⟩
        · exact ⟨0,hx.raise (by omega)⟩
      | inr i => exact hv n hn i
    have hold : AlgebraicIndependent E
        (Sum.elim (fun i => rationalLift (stage s j n i)) (fun i => rationalLift (w i))) := by
      convert ih using 1
      funext z
      rcases z with i|(i|i) <;> rfl
    by_cases hnew : ∃ i, k i = n+1
    · obtain ⟨p,hp⟩ := hnew
      have hh := advance_pair s j hs hj hw n hn w hw0 hold (a p) (b p) (hab p)
        (hp ▸ ha p) (hp ▸ hb p)
      let e : ι ⊕ (Below l (n+1) ⊕ ν) → Option (Option (ι ⊕ (Below l n ⊕ ν))) :=
        Sum.elim (fun i => some (some (Sum.inl i))) (Sum.elim
          (fun i => if h : l i.val ≤ n then some (some (Sum.inr (Sum.inl ⟨i.val,h⟩)))
            else if i.val.2 then some none else none)
          (fun i => some (some (Sum.inr (Sum.inr i)))))
      let q : Option (Option (ι ⊕ (Below l n ⊕ ν))) → ι ⊕ (Below l (n+1) ⊕ ν)
        | none => Sum.inr (Sum.inl ⟨(p,false),hp.le⟩)
        | some none => Sum.inr (Sum.inl ⟨(p,true),hp.le⟩)
        | some (some z) => Sum.map id
            (Sum.map (fun i => ⟨i.val,i.property.trans (Nat.le_succ n)⟩) id) z
      have he (i : Below l (n+1)) (hh : ¬ l i.val ≤ n) : i.val.1 = p := by
        have h : k i.val.1 ≤ n+1 := i.property
        change ¬ k i.val.1 ≤ n at hh
        exact hinj (by omega)
      have hin : Function.Injective e := by
        apply Function.LeftInverse.injective (g:=q)
        rintro (i|(i|i))
        · rfl
        · simp only [e,Sum.elim_inl,Sum.elim_inr]
          split
          · rfl
          · rename_i hlt
            have heq := he i hlt
            cases hz : i.val.2
            · exact congrArg (fun z : Below l (n+1) => Sum.inr (Sum.inl z))
                (Subtype.ext (Prod.ext heq.symm hz.symm))
            · exact congrArg (fun z : Below l (n+1) => Sum.inr (Sum.inl z))
                (Subtype.ext (Prod.ext heq.symm hz.symm))
        · rfl
      convert hh.comp e hin using 1
      funext z
      rcases z with i|(i|i)
      · rfl
      · by_cases hlt : l i.val ≤ n
        · simp only [Function.comp_apply,e,Sum.elim_inr,Sum.elim_inl,dif_pos hlt]
          rfl
        · have heq := he i hlt
          simp only [Function.comp_apply,e,Sum.elim_inr,Sum.elim_inl,dif_neg hlt]
          change rationalLift (coordinate (s (if i.val.2 then a i.val.1 else b i.val.1))
            (k i.val.1)) = _
          rw [heq,hp]
          cases i.val.2 <;> rfl
      · rfl
    · have hle (i : Below l (n+1)) : l i.val ≤ n := by
        have hne : l i.val ≠ n+1 := fun h => hnew ⟨i.val.1,h⟩
        have := i.property
        omega
      let inc : Below l (n+1) → Below l n := fun i => ⟨i.val,hle i⟩
      have hinc : Function.Injective inc :=
        fun _ _ h => Subtype.ext (congrArg (fun z : Below l n => z.val) h)
      let e := Sum.map (id : ι → ι) (Sum.map inc (id : ν → ν))
      have he : Function.Injective e := Sum.map_injective.mpr
        ⟨Function.injective_id,Sum.map_injective.mpr ⟨hinc,Function.injective_id⟩⟩
      have h := advance s j hs hj hw n hn w (fun i => (hw0 i).choose_spec.raise (by omega)) hold
      convert h.1.comp e he using 1
      funext z
      rcases z with i|(i|i) <;> rfl

end
end BinomialPowerSums.SignedFreedom.Tower
