import BinomialPowerSums.CompanionBlocksRotatingInfinite
import BinomialPowerSums.CompanionBlocksSignedBatches
import BinomialPowerSums.MixedTowerVariableIndices

/-!
# Varying ordinary pairs with infinitely many prescribed signed rows

The changing ordinary references preserve all finite independent odd
invariants with zero constant coefficient. Consequently the signed
recovery also applies with changing ordinary pairs.
-/

namespace BinomialPowerSums.Coincident.CompanionBlocks.Rotating.Mixed

variable {σ τ : Type*}

open PowerSeries PrimeJet SharedPrime CompanionJets Companions
open HarmonicDigits SignedHarmonicDigits SignedPrescribed
open PrescribedMixed SignedExtension
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false

local notation "L" => LaurentSeries ℂ

variable (P Q : ℕ → ℕ) (hP : ∀ n,3 ≤ P n) (hPQ : ∀ n,P n < Q n)
    (r d : σ → ℕ) (hr : ∀ i,3 ≤ r i) (hinj : Function.Injective r)
    (hne : ∀ i,r i ≠ P 0 ∧ r i ≠ Q 0) (hd : ∀ i,0 < d i) (hc : Compatible P Q r d)

private theorem independent_sum_left_replace {K A ι κ : Type*}
    [CommRing K] [CommRing A] [Algebra K A]
    {x y : ι → A} (v : κ → A) (hxy : ∀ i,x i=y i)
    (h : AlgebraicIndependent K (Sum.elim x v)) :
    AlgebraicIndependent K (Sum.elim y v) := by
  have he : x=y := funext hxy
  rw [← he]
  exact h

private theorem actual_signed_row (r k : ℕ) (hr : 1 ≤ r) :
    rationalLift (HalfBlocks.row (r-1) k)=series (alternatingCompanion r k) := by
  change (liftQ (mk (alternatingCompanion (r-1+1) k)) : L)=_
  rw [Nat.sub_add_cancel hr]
  exact lift_mk (alternatingCompanion r k)

private theorem supported (i : (ℕ × Bool) ⊕ σ) :
    Supported HalfBlocks.m 0 (rationalLift (rational P Q r d i)) := by
  rcases i with ⟨n,b⟩ | i
  · cases b <;> exact CrossConstants.ordinary_supported_half _ _
  · exact CrossConstants.ordinary_supported_half _ _

include hP hPQ hr hinj hne hd hc

private theorem reduced_joint_from_differences {ι : Type*} [Finite ι]
    (s : ℕ) (t : ι → ℕ)
    (hlin : LinearIndependent ℚ (differences s t)) :
    AlgebraicIndependent (field seeds)
      (Sum.elim (fun i ↦ rationalLift (halfReduced (parameters s t i)))
        (ordinaryFamily P Q r d)) := by
  rw [ordinaryFamily_eq P Q hP hPQ r d hr]
  let w := rational P Q r d
  have h := joint_odd P Q hP hPQ r d hr hinj hne hd hc
    (differences s t) (differences_law s t) (differences_zero s t) hlin
  have hswap : AlgebraicIndependent (field seeds)
      (Sum.elim (fun i ↦ rationalLift (differences s t i))
        (fun i ↦ rationalLift (w i))) := by
    convert h.comp (Equiv.sumComm ι ((ℕ × Bool) ⊕ σ))
      (Equiv.sumComm ι ((ℕ × Bool) ⊕ σ)).injective using 1
    funext z
    cases z <;> rfl
  have hdiff := SeedInvariantScalars.independent_of_joint w hswap
  have hred := relative_reduced_family w
    (supported P Q r d) s t hdiff
  have hOrd : AlgebraicIndependent (field seeds) (fun i ↦ rationalLift (w i)) :=
    h.comp Sum.inl Sum.inl_injective
  have hm : Set.range (fun i ↦ rationalLift (w i)) ⊆
      Set.range (algebraMap (SeedInvariantScalars.extendedField w) L) := by
    rintro _ ⟨i,rfl⟩
    exact ⟨⟨_,SeedInvariantScalars.invariant_field_mem w i⟩,rfl⟩
  exact hOrd.sumElim_of_tower (S:=SeedInvariantScalars.extendedField w) hm hred

/-- Relative variable-index signed recovery retains the entire ordinary
tower, including its repeated exponents. -/
private theorem joint_from_differences {ι : Type*} [Finite ι]
    (s : ℕ) (t : ι → ℕ) (j : Option ι → ℕ)
    (hs : 2 ≤ s) (ht : ∀ i,2 ≤ t i) (hj : ∀ i,0 < j i)
    (hjs : ∀ i,j i < (parameters s t i+1)/2)
    (hlin : LinearIndependent ℚ (differences s t)) :
    AlgebraicIndependent (field seeds)
      (Sum.elim (fun i ↦ rationalLift (HalfBlocks.row (parameters s t i) (j i)))
        (ordinaryFamily P Q r d)) := by
  have h := reduced_joint_from_differences P Q hP hPQ r d hr hinj hne hd hc s t hlin
  rw [ordinaryFamily_eq P Q hP hPQ r d hr] at h ⊢
  apply variable_companions_joint_invariants (parameters s t) j
    (by rintro (_|i); exact hs; exact ht i) hj hjs (rational P Q r d) ?_
    h
  intro k hk i
  rcases i with ⟨n,b⟩ | i
  · cases b <;> exact CrossConstants.ordinary_weighted_half_constant _ _ k hk
  · exact CrossConstants.ordinary_weighted_half_constant _ _ k hk

/-- An actual finite signed quotient certificate suffices for variable
indices jointly with all repeated ordinary blocks. -/
private theorem joint_of_reduced {n : ℕ}
    (s j : Fin n → ℕ) (hs : ∀ i,2 ≤ s i)
    (hj : ∀ i,0 < j i) (hjs : ∀ i,j i < (s i+1)/2)
    (hlin : LinearIndependent ℚ (fun i ↦ halfReduced (s i))) :
    AlgebraicIndependent (field seeds)
      (Sum.elim (fun i ↦ rationalLift (HalfBlocks.row (s i) (j i)))
        (ordinaryFamily P Q r d)) := by
  classical
  cases n with
  | zero =>
    have ho := rotating_pairs P Q hP hPQ r d hr hinj hne hd hc
    convert ho.comp (Equiv.emptySum (Fin 0) ((ℕ × Bool) ⊕ σ))
      (Equiv.emptySum (Fin 0) ((ℕ × Bool) ⊕ σ)).injective using 1
    funext z
    cases z with
    | inl i => exact Fin.elim0 i
    | inr i => rfl
  | succ n =>
    let jo : Option (Fin n) → ℕ := fun o ↦ o.elim (j 0) (fun i ↦ j i.succ)
    have h := joint_from_differences P Q hP hPQ r d hr hinj hne hd hc (s 0)
      (fun i : Fin n ↦ s i.succ) jo (hs 0) (fun i ↦ hs i.succ)
      (by rintro (_|i); exact hj 0; exact hj i.succ)
      (by rintro (_|i); exact hjs 0; exact hjs i.succ)
      (differences_of_reduced_independence s hlin)
    let e := Equiv.sumCongr (finSuccEquiv n) (Equiv.refl ((ℕ × Bool) ⊕ σ))
    convert h.comp e e.injective using 1
    funext z
    cases z with
    | inl i => refine Fin.cases ?_ (fun i ↦ ?_) i <;> rfl
    | inr i => rfl

/-- The actual-exponent form of variable-index recovery. The conversion
acts on the signed values before the independent families are joined. -/
theorem actual_joint_of_reduced {n : ℕ}
    (e j : Fin n → ℕ) (he : ∀ i,3 ≤ e i)
    (hj : ∀ i,0 < j i) (hje : ∀ i,j i < e i/2)
    (hlin : LinearIndependent ℚ (fun i ↦ halfReduced (e i-1))) :
    AlgebraicIndependent (field seeds)
      (Sum.elim (fun i ↦ series (alternatingCompanion (e i) (j i)))
        (ordinaryFamily P Q r d)) := by
  have h := joint_of_reduced P Q hP hPQ r d hr hinj hne hd hc (fun i ↦ e i-1) j
    (fun i ↦ by have := he i; omega) hj
    (fun i ↦ by
      simpa only [Nat.sub_add_cancel (by have := he i; omega : 1 ≤ e i)] using hje i)
    hlin
  apply independent_sum_left_replace (ordinaryFamily P Q r d) ?_ h
  intro i
  exact actual_signed_row (e i) (j i) (by have := he i; omega)

/-- No finiteness restriction on either sign. -/
theorem arbitrary_of_reduced
    (e j : τ → ℕ) (hj : ∀ i,0 < j i) (hje : ∀ i,j i < e i/2)
    (hlin : LinearIndependent ℚ (fun i => halfReduced (e i-1))) :
    AlgebraicIndependent (field seeds)
      (Sum.elim (fun i => series (alternatingCompanion (e i) (j i)))
        (ordinaryFamily P Q r d)) := by
  classical
  apply algebraicIndependent_of_finite_type
  intro s hs
  let t : Set τ := Sum.inl ⁻¹' s
  have ht : t.Finite := hs.preimage Sum.inl_injective.injOn
  let := ht.fintype
  let n := Fintype.card t
  let E : t ≃ Fin n := Fintype.equivFin _
  let a : Fin n → τ := Subtype.val ∘ E.symm
  have ha : Function.Injective a := Subtype.val_injective.comp E.symm.injective
  have h := actual_joint_of_reduced P Q hP hPQ r d hr hinj hne hd hc (e ∘ a) (j ∘ a)
    (fun i => by have := hj (a i); have := hje (a i); dsimp; omega)
    (fun i => hj (a i)) (fun i => hje (a i)) (hlin.comp a ha)
  let f : s → Fin n ⊕ ((ℕ × Bool) ⊕ σ) := fun z => match z with
    | ⟨Sum.inl i,hi⟩ => Sum.inl (E ⟨i,hi⟩)
    | ⟨Sum.inr i,_⟩ => Sum.inr i
  have hf : Function.Injective f := by
    have hdecode (x : s) : Sum.map a id (f x)=x.val := by
      rcases x with ⟨i|i,hi⟩
      · simp [a,f]
      · rfl
    intro x y hxy
    apply Subtype.ext
    rw [← hdecode x,← hdecode y,hxy]
  convert h.comp f hf using 1
  funext z
  rcases z with ⟨i|i,hi⟩
  · simp [a,f]
  · rfl

/-- Arbitrary consecutive batches after an initial block of up to six
terms. The separation thresholds depend only on the signed exponents
and the block lengths. -/
theorem batches
    (b e j : ℕ → ℕ) (hb : StrictMono b) (hfirst : b 0 ≤ 6)
    (he : StrictMono e) (hgap : Spacing b e)
    (hj : ∀ i,0 < j i) (hje : ∀ i,j i < e i/2) :
    AlgebraicIndependent (field seeds)
      (Sum.elim (fun i => series (alternatingCompanion (e i) (j i)))
        (ordinaryFamily P Q r d)) :=
  arbitrary_of_reduced P Q hP hPQ r d hr hinj hne hd hc e j hj hje
    (SignedExtension.independent b e hb hfirst he
      (fun i => by have := hj i; have := hje i; omega) hgap)

end
end BinomialPowerSums.Coincident.CompanionBlocks.Rotating.Mixed
