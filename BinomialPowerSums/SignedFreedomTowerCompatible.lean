import BinomialPowerSums.SignedFreedomTowerLater

/-!
# Starting the ordinary pairs at two

Zero-constant signed harmonic differences and a corrected first
signed row can be kept throughout the rotating ordinary construction.
Unused reference exponents are inserted temporarily at a later stage.
-/

namespace BinomialPowerSums.SignedFreedom.Tower.Later

open Coincident CompanionBlocks

open PowerSeries PrimeJet SharedPrime CompanionJets Companions
open HarmonicDigits HigherIndex WeightedPrimeBlocks FullPrimeBlocks
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

/-- Level n means companion index n+2. Only levels at which some
individual row is scheduled impose an avoidance condition. -/
def Compatible {ι : Type*} (P Q : ℕ → ℕ) (r j : ι → ℕ) : Prop :=
  ∀ n,(∃ i,j i=n+2) → ∀ i,j i ≤ n+2 → r i ≠ P n ∧ r i ≠ Q n

private theorem compatible_stages {ι κ : Type*} [Finite ι] [Finite κ] {s : ℕ} (hs : 3 ≤ s)
    (P Q : ℕ → ℕ) (hP : ∀ n,3 ≤ P n) (hPQ : ∀ n,P n < Q n) (r j : ι → ℕ)
    (hr : ∀ i,3 ≤ r i) (hinj : Function.Injective r)
    (hne : ∀ i,r i ≠ P 0 ∧ r i ≠ Q 0) (hj : ∀ i,2 ≤ j i)
    (hc : Compatible P Q r j)
    (v : κ → ℚ⟦X⟧) (hv : ∀ i,OddDigitLaw.EventualLaw (v i))
    (hz : ∀ i,coeff 0 (v i)=0) (hlin : LinearIndependent ℚ v) (k : ℕ) :
    AlgebraicIndependent (field seeds) (fun z => rationalLift (family P Q r j
      (fun o : Option κ => o.elim (Digits.corrected s) v) k z)) := by
  classical
  let S := (Finset.range k).image P ∪ (Finset.range k).image Q
  let T := S.filter fun x => 3 ≤ x ∧ x ≠ P 0 ∧ x ≠ Q 0 ∧ x ∉ Set.range r
  have hT (x : T) : 3 ≤ x.val ∧ x.val ≠ P 0 ∧ x.val ≠ Q 0 ∧ x.val ∉ Set.range r :=
    (Finset.mem_filter.mp x.property).2
  let R : ι ⊕ T → ℕ := Sum.elim r Subtype.val
  let J : ι ⊕ T → ℕ := Sum.elim j (fun _ => k+2)
  have hR (i) : 3 ≤ R i := by
    rcases i with i | x
    · exact hr i
    · exact (hT x).1
  have hinjR : Function.Injective R := by
    rintro (i|x) (l|y) h
    · exact congrArg Sum.inl (hinj h)
    · exact ((hT y).2.2.2 ⟨i,h⟩).elim
    · exact ((hT x).2.2.2 ⟨l,h.symm⟩).elim
    · exact congrArg Sum.inr (Subtype.ext h)
  have hneR (i) : R i ≠ P 0 ∧ R i ≠ Q 0 := by
    rcases i with i | x
    · exact hne i
    · exact ⟨(hT x).2.1,(hT x).2.2.1⟩
  have hJ (i) : 2 ≤ J i := by
    rcases i with i | x
    · exact hj i
    · change 2 ≤ k+2
      omega
  have hready : Ready P Q R J k := by
    intro n hn h
    have hrow : ∃ i,j i=n+2 := by
      rcases h with ⟨i|x,hi⟩
      · exact ⟨i,hi⟩
      · change k+2=n+2 at hi
        omega
    have hs (a : ℕ) (ha : 3 ≤ a) (ham : a ∈ S)
        (hax : ∀ i,j i ≤ n+2 → r i ≠ a) : Source P Q R J n a := by
      by_cases h₁ : a=P 0
      · exact .inl h₁
      by_cases h₂ : a=Q 0
      · exact .inr (.inl h₂)
      refine Or.inr (Or.inr ?_)
      by_cases h₃ : a ∈ Set.range r
      · obtain ⟨i,hi⟩ := h₃
        exact ⟨Sum.inl i,hi,lt_of_not_ge (fun h => hax i h hi)⟩
      · have hm : a ∈ T := Finset.mem_filter.mpr ⟨ham,ha,h₁,h₂,h₃⟩
        exact ⟨Sum.inr ⟨a,hm⟩,rfl,by change n+2 < k+2; omega⟩
    have hm := Finset.mem_range.mpr hn
    exact ⟨hs _ (hP n) (Finset.mem_union_left _ (Finset.mem_image_of_mem P hm))
        (fun i hi => (hc n hrow i hi).1),
      hs _ ((hP n).trans (hPQ n).le) (Finset.mem_union_right _ (Finset.mem_image_of_mem Q hm))
        (fun i hi => (hc n hrow i hi).2)⟩
  let w := fun o : Option κ => o.elim (Digits.corrected s) v
  have hw (m : ℕ) (hm : 3 ≤ m) (o : Option κ) : WeightedPrimeBlocks.First m (w o) 0 := by
    cases o with
    | none => exact corrected_fixed hs hm
    | some i => exact CrossConstants.odd_weighted_full_constant (hv i) (hz i) m (by omega)
  have h := later_stages P Q hP hPQ R J hR hJ w hw
    (initial_data _ _ (hP 0) (hPQ 0) R hR hinjR hneR v hv hz hlin hs) k hready
  let f : Index ι (Option κ) k → Index (ι ⊕ T) (Option κ) k :=
    Option.map (Sum.map (Sum.map Sum.inl id) id)
  have hf : Function.Injective f := by
    exact Option.map_injective (Sum.map_injective.mpr
      ⟨Sum.map_injective.mpr ⟨Sum.inl_injective,Function.injective_id⟩,Function.injective_id⟩)
  convert h.comp f hf using 1
  funext z
  rcases z with _ | ((i|u)|x) <;> rfl

def rational {ι : Type*} (P Q : ℕ → ℕ) (r j : ι → ℕ) :
    (ℕ × Bool) ⊕ ι → ℚ⟦X⟧ :=
  Sum.elim (fun z => pair P Q z.1 z.2) (fun i => U (r i-1) (j i))

theorem joint_later {ι κ : Type*} [Finite κ] {a : ℕ} (ha : 3 ≤ a)
    (P Q : ℕ → ℕ) (hP : ∀ n,3 ≤ P n) (hPQ : ∀ n,P n < Q n) (r j : ι → ℕ)
    (hr : ∀ i,3 ≤ r i) (hinj : Function.Injective r)
    (hne : ∀ i,r i ≠ P 0 ∧ r i ≠ Q 0) (hj : ∀ i,2 ≤ j i)
    (hc : Compatible P Q r j)
    (v : κ → ℚ⟦X⟧) (hv : ∀ i,OddDigitLaw.EventualLaw (v i))
    (hz : ∀ i,coeff 0 (v i)=0) (hlin : LinearIndependent ℚ v) :
    AlgebraicIndependent (field seeds)
      (Sum.elim (fun i => rationalLift (rational P Q r j i))
        (fun o : Option κ => rationalLift (o.elim (Digits.corrected a) v))) := by
  let w := fun o : Option κ => o.elim (Digits.corrected a) v
  have hi : AlgebraicIndependent (field seeds) (fun i => rationalLift (w i)) := by
    let R : Empty → ℕ := fun i => nomatch i
    have h := initial_data _ _ (hP 0) (hPQ 0) R (fun i => nomatch i)
      (fun i => nomatch i) (fun i => nomatch i) v hv hz hlin ha
    exact h.comp (fun i => some (Sum.inr i))
      ((Option.some_injective _).comp Sum.inr_injective)
  apply hi.sumElim_of_tower (S:=SeedInvariantScalars.extendedField w)
  · rintro _ ⟨i,rfl⟩
    exact ⟨⟨_,SeedInvariantScalars.invariant_field_mem w i⟩,rfl⟩
  classical
  apply algebraicIndependent_of_finite_type
  intro s hs
  let t : Set ι := Sum.inr ⁻¹' s
  have ht : t.Finite := hs.preimage Sum.inr_injective.injOn
  let := ht.fintype
  let bound : (ℕ × Bool) ⊕ ι → ℕ := Sum.elim (fun z => z.1+1) j
  let N := hs.toFinset.sup bound
  have hN (x) (hx : x ∈ s) : bound x ≤ N :=
    Finset.le_sup (f:=bound) (hs.mem_toFinset.mpr hx)
  let e : s ⊕ Option κ → Index t (Option κ) N := Sum.elim (fun z => match z with
    | ⟨Sum.inl (n,b),hn⟩ => some (Sum.inr (⟨n,hN _ hn⟩,b))
    | ⟨Sum.inr i,hi⟩ => some (Sum.inl (Sum.inl ⟨i,hi⟩)))
    (fun a => some (Sum.inl (Sum.inr a)))
  have he : Function.Injective e := by
    let decode : Index t (Option κ) N → Option (((ℕ × Bool) ⊕ ι) ⊕ Option κ) :=
      Option.map (Sum.elim
        (Sum.elim (fun i => Sum.inl (Sum.inr i.val)) Sum.inr)
        (fun z => Sum.inl (Sum.inl (z.1.val,z.2))))
    let f : s ⊕ Option κ → ((ℕ × Bool) ⊕ ι) ⊕ Option κ := Sum.map Subtype.val id
    have hf : Function.Injective f :=
      Sum.map_injective.mpr ⟨Subtype.val_injective,Function.injective_id⟩
    have hdecode (x : s ⊕ Option κ) : decode (e x)=some (f x) := by
      rcases x with ⟨⟨n,b⟩|i,hi⟩ | a <;> rfl
    intro x y h
    apply hf
    exact Option.some.inj ((hdecode x).symm.trans ((congrArg decode h).trans (hdecode y)))
  have h := compatible_stages ha P Q hP hPQ (fun i : t => r i.val) (fun i : t => j i.val)
    (fun i => hr i.val) (hinj.comp Subtype.val_injective)
    (fun i => hne i.val) (fun i => hj i.val)
    (by
      rintro n ⟨i,hi⟩ a ha
      exact hc n ⟨i.val,hi⟩ a.val ha)
    v hv hz hlin N
  apply SeedInvariantScalars.independent_of_joint w
  convert h.comp e he using 1
  funext z
  rcases z with ⟨⟨n,b⟩|i,hi⟩ | a
  · rfl
  · change rationalLift (U (r i-1) (j i)) =
      rationalLift (CompanionBlocks.stage (P 0) (Q 0) (fun i : t => r i.val) (fun i : t => j i.val) (N+1) ⟨i,hi⟩)
    rw [CompanionBlocks.stage,if_pos (show j i ≤ N+1 from (hN _ hi).trans (Nat.le_succ _))]
  · rfl

/-- A pair of reference rows at every index from two onwards and one other row
per remaining exponent, as actual series. -/
def ordinaryFamily {ι : Type*} (P Q : ℕ → ℕ) (r j : ι → ℕ) : (ℕ × Bool) ⊕ ι → LaurentSeries ℂ :=
  Sum.elim (fun z => series (ordinaryCompanion (if z.2 then P z.1 else Q z.1) (z.1+2)))
    (fun i => series (ordinaryCompanion (r i) (j i)))

theorem ordinaryFamily_eq {ι : Type*} (P Q : ℕ → ℕ) (hP : ∀ n,3 ≤ P n) (hPQ : ∀ n,P n < Q n)
    (r j : ι → ℕ) (hr : ∀ i,3 ≤ r i) :
    ordinaryFamily P Q r j = fun i => rationalLift (rational P Q r j i) := by
  funext z
  rcases z with ⟨n,b⟩ | i
  · have hp := hP n
    have hpq := hPQ n
    cases b <;> simp [ordinaryFamily,rational,pair,CompanionBlocks.pair,U,lift_mk,
      Nat.sub_add_cancel (by omega : 1 ≤ P n),Nat.sub_add_cancel (by omega : 1 ≤ Q n)]
  · simp only [ordinaryFamily,rational,Sum.elim_inr,U,rationalLift_apply,lift_mk,
      Nat.sub_add_cancel (by have := hr i; omega : 1 ≤ r i)]


end
end BinomialPowerSums.SignedFreedom.Tower.Later
