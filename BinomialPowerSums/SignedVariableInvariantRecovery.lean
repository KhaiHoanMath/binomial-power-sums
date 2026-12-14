import BinomialPowerSums.SignedVariableInvariantFirst

/-! # Signed variable-index recovery retaining independent invariants

The first signed operation is parabolic.  Higher signed operations are
processed in increasing weight.  Both steps preserve any finite family
fixed by every half-prime operation, including arbitrary ordinary rows.
-/


namespace BinomialPowerSums.Coincident.SignedPrescribed
open PowerSeries PrimeJet CompanionJets Companions HarmonicDigits SignedHarmonicDigits
open WeightedHalfPrimeBlocks
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency false

private theorem cases_empty_nonempty {α : Type*} {P : Prop}
    (h₀ : IsEmpty α → P) (h₁ : Nonempty α → P) : P :=
  (isEmpty_or_nonempty α).elim h₀ h₁

private theorem partition_recovery {K C ι κ : Type*}
    [CommRing K] [CommRing C] [Algebra K C]
    (S : Set ι) (x y : ι → C) (v : κ → C)
    (hfirst : AlgebraicIndependent K
        (Sum.elim (fun i : S ↦ y i.val) (Sum.elim (fun i : (Sᶜ : Set ι) ↦ y i.val) v)) →
      AlgebraicIndependent K
        (Sum.elim (fun i : S ↦ x i.val) (Sum.elim (fun i : (Sᶜ : Set ι) ↦ y i.val) v)))
    (hsecond : AlgebraicIndependent K
        (Sum.elim (fun i : (Sᶜ : Set ι) ↦ y i.val) (Sum.elim (fun i : S ↦ x i.val) v)) →
      AlgebraicIndependent K
        (Sum.elim (fun i : (Sᶜ : Set ι) ↦ x i.val) (Sum.elim (fun i : S ↦ x i.val) v)))
    (h : AlgebraicIndependent K (Sum.elim y v)) :
    AlgebraicIndependent K (Sum.elim x v) := by
  classical
  let e₀ : S ⊕ ((Sᶜ : Set ι) ⊕ κ) ≃ ι ⊕ κ :=
    (Equiv.sumAssoc S (Sᶜ : Set ι) κ).symm.trans
      (Equiv.sumCongr (Equiv.Set.sumCompl S) (Equiv.refl κ))
  have h₀ : AlgebraicIndependent K
      (Sum.elim (fun i : S ↦ y i.val) (Sum.elim (fun i : (Sᶜ : Set ι) ↦ y i.val) v)) := by
    convert h.comp e₀ e₀.injective using 1
    funext z
    rcases z with i|(i|k) <;> rfl
  have h₁ := hfirst h₀
  let perm : (Sᶜ : Set ι) ⊕ (S ⊕ κ) ≃ S ⊕ ((Sᶜ : Set ι) ⊕ κ) :=
    (Equiv.sumAssoc (Sᶜ : Set ι) S κ).symm.trans
      ((Equiv.sumCongr (Equiv.sumComm (Sᶜ : Set ι) S) (Equiv.refl κ)).trans
        (Equiv.sumAssoc S (Sᶜ : Set ι) κ))
  have h₂ : AlgebraicIndependent K
      (Sum.elim (fun i : (Sᶜ : Set ι) ↦ y i.val) (Sum.elim (fun i : S ↦ x i.val) v)) := by
    convert h₁.comp perm perm.injective using 1
    funext z
    rcases z with i|(i|k) <;> rfl
  have h₃ := hsecond h₂
  let e := perm.trans e₀
  apply (algebraicIndependent_equiv e).mp
  convert h₃ using 1
  funext z
  rcases z with i|(i|k) <;> rfl

private theorem map_sum_family {S C ι κ : Type*}
    (f : S → C) (x : ι → S) (y : κ → S) :
    (fun z ↦ f (Sum.elim x y z))=Sum.elim (fun i ↦ f (x i)) (fun k ↦ f (y k)) := by
  funext z
  cases z <;> rfl

private theorem finite_coordinates_joint_invariants {ι κ : Type*} [Finite ι] [Finite κ]
    (s j : ι → ℕ) (hs : ∀ i,2 ≤ s i) (hj : ∀ i,0 < j i)
    (hjs : ∀ i,j i < (s i+1)/2) (v : κ → ℚ⟦X⟧)
    (hv : ∀ k,0 < k → ∀ i,First k (v i) 0)
    (hb : AlgebraicIndependent (field seeds)
      (Sum.elim (fun i ↦ rationalLift (halfReduced (s i)))
        (fun k ↦ rationalLift (v k)))) :
    AlgebraicIndependent (field seeds)
      (Sum.elim (fun i ↦ rationalLift (coordinate (s i) (j i)))
        (fun k ↦ rationalLift (v k))) := by
  classical
  let A : Set ι := {i | j i=1}
  let B := Aᶜ
  apply cases_empty_nonempty (α:=B)
  · intro h
    let : IsEmpty B := h
    have hj1 (i : ι) : j i=1 := by
      by_contra hn
      exact isEmptyElim (⟨i,hn⟩ : B)
    have hh := first_coordinates_joint s
      (fun i ↦ by have := hjs i; rw [hj1 i] at this; omega)
      v (hv 1 (by decide)) hb
    simpa only [hj1] using hh
  · intro h
    let : Nonempty B := h
    have hjB (i : B) : 2 ≤ j i.val := by
      have hne : j i.val≠1 := i.property
      have hpos := hj i.val
      omega
    have hxA (i : A) : First 1 (coordinate (s i.val) 1) (halfReduced (s i.val)) := by
      apply coordinate_first (s i.val) 1 (by have := hs i.val; omega) (by decide)
      have hi : j i.val=1 := i.property
      simpa only [hi] using hjs i.val
    have hred (i : ι) : First 1 (halfReduced (s i)) 2 := by
      have hh := First.of_half (half_reduced_first (s i))
      rw [show (C (2:ℚ) : ℚ⟦X⟧)=2 by norm_cast] at hh
      exact hh
    apply partition_recovery A
      (fun i ↦ rationalLift (coordinate (s i) (j i)))
      (fun i ↦ rationalLift (halfReduced (s i)))
      (fun k ↦ rationalLift (v k)) ?_ ?_ hb
    · intro hsum
      apply first_replace_mixed_joint
        (fun i : A ↦ coordinate (s i.val) (j i.val))
        (fun i : A ↦ halfReduced (s i.val))
        (fun i : B ↦ halfReduced (s i.val)) v
      · intro i
        have hi : j i.val=1 := i.property
        rw [hi]
        exact hxA i
      · exact fun i ↦ hred i.val
      · exact fun i ↦ hred i.val
      · exact hv 1 (by decide)
      · exact hsum
    · intro hstart
      let fixed : A ⊕ κ → ℚ⟦X⟧ :=
        Sum.elim (fun i ↦ coordinate (s i.val) (j i.val)) v
      have hstart' : AlgebraicIndependent (field seeds)
          (Sum.elim (fun i : B ↦ rationalLift (halfReduced (s i.val)))
            (fun k ↦ rationalLift (fixed k))) := by
        simpa only [fixed,map_sum_family] using hstart
      let D : ℕ → PartialPrimeFlow.Operation := fun k ↦
        halfOperation (2*(k+2)-1) (by omega)
      have hfinal : AlgebraicIndependent (field seeds)
          (Sum.elim (fun i : B ↦ rationalLift (coordinate (s i.val) (j i.val)))
            (fun k ↦ rationalLift (fixed k))) := by
        apply GradedPrimeFlow.graded_with_invariants D
          (fun k ↦ halfOperation_silent (2*(k+2)-1) (by omega))
          (fun i : B ↦ j i.val-2)
          (fun i : B ↦ coordinate (s i.val) (j i.val))
          (fun i : B ↦ halfReduced (s i.val)) fixed
        · intro i
          change First (2*(j i.val-2+2)-1)
            (coordinate (s i.val) (j i.val)) (halfReduced (s i.val))
          rw [Nat.sub_add_cancel (hjB i)]
          exact coordinate_first (s i.val) (j i.val)
            (by have := hs i.val; omega) (hj i.val) (hjs i.val)
        · intro k i hik
          exact (coordinate_first (s i.val) (j i.val)
            (by have := hs i.val; omega) (hj i.val) (hjs i.val)).raise
            (by have := hjB i; omega)
        · intro k i
          exact reduced_invariant (s i.val) (k+2) (by omega)
        · intro k z
          cases z with
          | inl i =>
            change First (2*(k+2)-1) (coordinate (s i.val) (j i.val)) 0
            have hi : j i.val=1 := i.property
            rw [hi]
            exact (hxA i).raise (by omega)
          | inr i => exact hv _ (by omega) i
        · exact hstart'
      simpa only [fixed,map_sum_family] using hfinal

private theorem independent_joint_of_mem_adjoin {K L ι κ : Type*}
    [Field K] [Field L] [Algebra K L] [Finite ι] [Finite κ]
    (x y : ι → L) (v : κ → L)
    (h : AlgebraicIndependent K (Sum.elim x v))
    (hxy : ∀ i,x i ∈ Algebra.adjoin K (Set.range (Sum.elim y v))) :
    AlgebraicIndependent K (Sum.elim y v) := by
  apply independent_of_mem_adjoin h
  rintro (i|k)
  · exact hxy i
  · exact Algebra.subset_adjoin (Set.mem_range_self (Sum.inr k))

/-- One chosen admissible positive index at each signed exponent can
be recovered while all supplied independent invariants are retained. -/
theorem finite_variable_companions_joint_invariants {ι κ : Type*} [Finite ι] [Finite κ]
    (s j : ι → ℕ) (hs : ∀ i,2 ≤ s i) (hj : ∀ i,0 < j i)
    (hjs : ∀ i,j i < (s i+1)/2) (v : κ → ℚ⟦X⟧)
    (hv : ∀ k,0 < k → ∀ i,First k (v i) 0)
    (hb : AlgebraicIndependent (field seeds)
      (Sum.elim (fun i ↦ rationalLift (halfReduced (s i)))
        (fun k ↦ rationalLift (v k)))) :
    AlgebraicIndependent (field seeds)
      (Sum.elim (fun i ↦ rationalLift (HalfBlocks.row (s i) (j i)))
        (fun k ↦ rationalLift (v k))) := by
  have hcoord := finite_coordinates_joint_invariants s j hs hj hjs v hv hb
  apply independent_joint_of_mem_adjoin _ _ _ hcoord
  intro i
  apply coordinate_mem _ (s i) (j i) (hs i) (hj i)
  exact Algebra.subset_adjoin (Set.mem_range_self (Sum.inl i))

/-- Any finite signed family can retain an arbitrary, possibly infinite,
independent invariant family during its variable-index recovery. -/
theorem variable_companions_joint_invariants {ι κ : Type*} [Finite ι]
    (s j : ι → ℕ) (hs : ∀ i,2 ≤ s i) (hj : ∀ i,0 < j i)
    (hjs : ∀ i,j i < (s i+1)/2) (v : κ → ℚ⟦X⟧)
    (hv : ∀ k,0 < k → ∀ i,First k (v i) 0)
    (hb : AlgebraicIndependent (field seeds)
      (Sum.elim (fun i ↦ rationalLift (halfReduced (s i)))
        (fun k ↦ rationalLift (v k)))) :
    AlgebraicIndependent (field seeds)
      (Sum.elim (fun i ↦ rationalLift (HalfBlocks.row (s i) (j i)))
        (fun k ↦ rationalLift (v k))) := by
  classical
  apply algebraicIndependent_of_finite_type
  intro a ha
  let t : Set κ := Sum.inr ⁻¹' a
  have ht : t.Finite := Set.Finite.preimage Sum.inr_injective.injOn ha
  let := ht.fintype
  let inc : ι ⊕ t → ι ⊕ κ := Sum.map id Subtype.val
  have hinc : Function.Injective inc :=
    Sum.map_injective.mpr ⟨Function.injective_id,Subtype.val_injective⟩
  have hstart : AlgebraicIndependent (field seeds)
      (Sum.elim (fun i ↦ rationalLift (halfReduced (s i)))
        (fun i : t ↦ rationalLift (v i.val))) := by
    convert hb.comp inc hinc using 1
    funext z
    cases z <;> rfl
  have h := finite_variable_companions_joint_invariants s j hs hj hjs
    (fun i : t ↦ v i.val) (fun k hk i ↦ hv k hk i.val) hstart
  let q : a → ι ⊕ t
    | ⟨Sum.inl i,_⟩ => Sum.inl i
    | ⟨Sum.inr i,hi⟩ => Sum.inr ⟨i,hi⟩
  have hqval (z : a) : inc (q z)=z.val := by
    rcases z with ⟨(i|i),hz⟩ <;> rfl
  have hq : Function.Injective q := by
    intro z w h
    apply Subtype.ext
    rw [← hqval z,← hqval w,h]
  convert h.comp q hq using 1
  funext z
  rcases z with ⟨(i|i),hz⟩ <;> rfl

end
end BinomialPowerSums.Coincident.SignedPrescribed
