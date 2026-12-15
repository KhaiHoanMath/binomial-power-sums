import BinomialPowerSums.SignedFreedomRank
import BinomialPowerSums.SignedFreedomTowerAssembly

/-!
# Signed harmonic quotients over the ordinary tower

The zero-constant differences are ordinary invariants. Once the
ordinary rows have been included we restore the common reference
quotient and use the half-prime operations for the signed rows.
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

section Relative
variable (w : ν → ℚ⟦X⟧) (hmem : ∀ i, Supported HalfBlocks.m 0 (rationalLift (w i)))
    (hjoint : ∀ (n : ℕ) (u : Fin n → ℚ⟦X⟧), (∀ i,OddDigitLaw.EventualLaw (u i)) →
      (∀ i,coeff 0 (u i) = 0) → LinearIndependent ℚ u →
      AlgebraicIndependent E (Sum.elim (fun i => rationalLift (w i))
        (fun i => rationalLift (u i))))
include hmem hjoint

private theorem reduced_fin {n : ℕ} (s : Fin n → ℕ) (hs : ∀ i,3 ≤ s i)
    (hi : Function.Injective s) :
    AlgebraicIndependent E
      (Sum.elim (fun i => rationalLift (halfReduced (s i)))
        (fun i => rationalLift (w i))) := by
  cases n with
  | zero =>
    have h : AlgebraicIndependent E (fun i => rationalLift (w i)) :=
      (hjoint 0 (fun i => nomatch i) (fun i => nomatch i) (fun i => nomatch i)
        linearIndependent_empty_type).comp Sum.inl Sum.inl_injective
    convert h.comp (Equiv.emptySum (Fin 0) _) (Equiv.emptySum (Fin 0) _).injective using 1
    funext z
    cases z with
    | inl i => exact Fin.elim0 i
    | inr i => rfl
  | succ n =>
    let t := fun i : Fin n => s i.succ
    let u := differences (s 0) t
    have hlin := differences_of_reduced_independence s (reduced_independent s hs hi)
    have h := hjoint n u
      (differences_law _ _) (differences_zero _ _) hlin
    have ha : AlgebraicIndependent E (Sum.elim (fun i => rationalLift (u i))
        (fun i => rationalLift (w i))) := by
      let e := Equiv.sumComm (Fin n) ν
      convert h.comp e e.injective using 1
      funext z
      cases z <;> rfl
    have hred := relative_reduced_family w hmem (s 0) t
      (SeedInvariantScalars.independent_of_joint w ha)
    have hw : AlgebraicIndependent E (fun i => rationalLift (w i)) :=
      h.comp Sum.inl Sum.inl_injective
    have hm : Set.range (fun i => rationalLift (w i)) ⊆
        Set.range (algebraMap (SeedInvariantScalars.extendedField w) L) := by
      rintro _ ⟨i,rfl⟩
      exact ⟨⟨_,SeedInvariantScalars.invariant_field_mem w i⟩,rfl⟩
    have hsum := hw.sumElim_of_tower (S:=SeedInvariantScalars.extendedField w) hm hred
    let e := Equiv.sumCongr (finSuccEquiv n) (Equiv.refl ν)
    convert hsum.comp e e.injective using 1
    funext z
    cases z with
    | inl i => refine Fin.cases ?_ (fun i => ?_) i <;> rfl
    | inr i => rfl

/-- To retain an arbitrary family while restoring the harmonic quotients,
it suffices to retain it with every finite independent family of odd
harmonic differences. -/
theorem reduced_of_joint (s : ι → ℕ) (hs : ∀ i,3 ≤ s i) (hi : Function.Injective s) :
    AlgebraicIndependent E
      (Sum.elim (fun i => rationalLift (halfReduced (s i)))
        (fun i => rationalLift (w i))) := by
  classical
  apply algebraicIndependent_of_finite_type
  intro T hT
  let A : Set ι := Sum.inl ⁻¹' T
  have hA : A.Finite := hT.preimage Sum.inl_injective.injOn
  let := hA.fintype
  let e := Fintype.equivFin A
  let f : Fin (Fintype.card A) → ι := Subtype.val ∘ e.symm
  have hf : Function.Injective f := Subtype.val_injective.comp e.symm.injective
  have h := reduced_fin w hmem hjoint (s ∘ f)
    (fun i => hs _) (hi.comp hf)
  let q : T → Fin (Fintype.card A) ⊕ ν
    | ⟨Sum.inl i,ht⟩ => Sum.inl (e ⟨i,ht⟩)
    | ⟨Sum.inr i,_⟩ => Sum.inr i
  have hq : Function.Injective q := by
    have hval (z : T) : Sum.map f id (q z) = z.val := by
      rcases z with ⟨i|i,_⟩
      · simp [q,f]
      · rfl
    intro x y hxy
    apply Subtype.ext
    rw [← hval,← hval,hxy]
  convert h.comp q hq using 1
  funext z
  rcases z with ⟨i|i,_⟩
  · simp [q,f]
  · rfl

end Relative

open CompanionBlocks.Rotating

variable (P Q : ℕ → ℕ) (hP : ∀ n,3 ≤ P n) (hPQ : ∀ n,P n < Q n)
    (r d : ν → ℕ) (hr : ∀ i,3 ≤ r i) (hinj : Function.Injective r)
    (hne : ∀ i,r i ≠ P 0 ∧ r i ≠ Q 0) (hd : ∀ i,0 < d i)
    (hc : Compatible P Q r d)

include hP hPQ hr hinj hne hd hc

/-- Any distinct signed exponents supply independent harmonic
quotients jointly with the varying ordinary pairs and extra rows. -/
theorem reduced_mixed (s : ι → ℕ) (hs : ∀ i,3 ≤ s i) (hi : Function.Injective s) :
    AlgebraicIndependent E
      (Sum.elim (fun i => rationalLift (halfReduced (s i)))
        (fun i => rationalLift (rational P Q r d i))) := by
  apply reduced_of_joint
  · rintro (⟨m,b⟩|i)
    · cases b <;> exact CrossConstants.ordinary_supported_half _ _
    · exact CrossConstants.ordinary_supported_half _ _
  · intro n u hu hz hl
    exact joint_odd P Q hP hPQ r d hr hinj hne hd hc u hu hz hl
  · exact hs
  · exact hi

/-- One chosen terminal companion at every distinct signed exponent,
plus one earlier extra row at each selected index from two onwards,
jointly with both ordinary blocks. All indexing types can be infinite. -/
theorem mixed (e j : ι → ℕ) (he : Function.Injective e)
    (hj : ∀ i,0 < j i) (hw : ∀ i,j i < e i/2) (a : κ → ι) (k : κ → ℕ)
    (hk : ∀ i,2 ≤ k i) (hkj : ∀ i,k i < j (a i)) (hki : Function.Injective k) :
    AlgebraicIndependent E
      (Sum.elim (fun i => series (Companions.alternatingCompanion (e i) (j i)))
        (Sum.elim (fun i => series (Companions.alternatingCompanion (e (a i)) (k i)))
          (ordinaryFamily P Q r d))) := by
  let s := fun i => e i - 1
  have hs (i) : 3 ≤ s i := by dsimp [s]; have := hj i; have := hw i; omega
  have heq (i) : s i + 1 = e i := by dsimp [s]; have := hj i; have := hw i; omega
  have hsi : Function.Injective s := by
    intro i l hil
    apply he
    rw [← heq i,← heq l,hil]
  have h := rows_of_reduced s j hs hj (fun i => by rw [heq]; exact hw i) a k hk hkj hki
    (rational P Q r d)
    (by
      rintro m hm (⟨n,b⟩|i)
      · cases b <;> exact CrossConstants.ordinary_weighted_half_constant _ _ m hm
      · exact CrossConstants.ordinary_weighted_half_constant _ _ m hm)
    (reduced_mixed P Q hP hPQ r d hr hinj hne hd hc s hs hsi)
  rw [ordinaryFamily_eq P Q hP hPQ r d hr]
  have hrow (i m) : rationalLift (HalfBlocks.row (s i) m) =
      series (Companions.alternatingCompanion (e i) m) := by
    rw [HalfBlocks.row,heq,rationalLift_apply,lift_mk]
  simpa only [rows,hrow] using h

/-- One chosen terminal companion at every distinct signed exponent,
plus two earlier extra rows at each selected index from two onwards,
jointly with both ordinary blocks. All indexing types can be infinite. -/
theorem paired (e j : ι → ℕ) (he : Function.Injective e)
    (hj : ∀ i,0 < j i) (hw : ∀ i,j i < e i/2) (a b : κ → ι) (k : κ → ℕ)
    (hab : ∀ i,e (a i) < e (b i))
    (hk : ∀ i,2 ≤ k i) (ha : ∀ i,k i < j (a i)) (hb : ∀ i,k i < j (b i)) (hki : Function.Injective k) :
    AlgebraicIndependent E
      (Sum.elim (fun i => series (Companions.alternatingCompanion (e i) (j i)))
        (Sum.elim (fun z : κ × Bool => series (Companions.alternatingCompanion
          (e (choose a b z)) (index k z)))
          (ordinaryFamily P Q r d))) := by
  let s := fun i => e i - 1
  have hs (i) : 3 ≤ s i := by dsimp [s]; have := hj i; have := hw i; omega
  have heq (i) : s i + 1 = e i := by dsimp [s]; have := hj i; have := hw i; omega
  have hsi : Function.Injective s := by
    intro i l hil
    apply he
    rw [← heq i,← heq l,hil]
  have hab' (i) : s (a i) < s (b i) := by
    have h := hab i
    rw [← heq,← heq] at h
    exact Nat.lt_of_succ_lt_succ h
  have h := pairs_of_reduced s j hs hj (fun i => by rw [heq]; exact hw i) a b k hab' hk ha hb hki
    (rational P Q r d)
    (by
      rintro m hm (⟨n,b⟩|i)
      · cases b <;> exact CrossConstants.ordinary_weighted_half_constant _ _ m hm
      · exact CrossConstants.ordinary_weighted_half_constant _ _ m hm)
    (reduced_mixed P Q hP hPQ r d hr hinj hne hd hc s hs hsi)
  rw [ordinaryFamily_eq P Q hP hPQ r d hr]
  have hrow (i m) : rationalLift (HalfBlocks.row (s i) m) =
      series (Companions.alternatingCompanion (e i) m) := by
    rw [HalfBlocks.row,heq,rationalLift_apply,lift_mk]
  simpa only [rows,hrow] using h

local instance mixedSeedBaseAlgebra : Algebra (RatFunc ℂ) E :=
  (field seeds).toSubalgebra.algebra
local instance mixedSeedBaseTower : IsScalarTower (RatFunc ℂ) E L :=
  .of_algebraMap_eq (R:=RatFunc ℂ) (S:=E) (A:=L) fun _ => rfl

/-- The mixed simultaneous result including all ordinary and signed seeds. -/
theorem mixed_with_seeds (e j : ι → ℕ) (he : Function.Injective e)
    (hj : ∀ i,0 < j i) (hw : ∀ i,j i < e i/2) (a : κ → ι) (k : κ → ℕ)
    (hk : ∀ i,2 ≤ k i) (hkj : ∀ i,k i < j (a i)) (hki : Function.Injective k) :
    AlgebraicIndependent (RatFunc ℂ)
      (Sum.elim
        (Sum.elim (fun i => series (Companions.alternatingCompanion (e i) (j i)))
          (Sum.elim (fun i => series (Companions.alternatingCompanion (e (a i)) (k i)))
            (ordinaryFamily P Q r d)))
        (fun f : Label => series (f.companion f.seedIndex))) := by
  apply LucasRelations.seeds_independent.sumElim_of_tower (S:=E) _
    (mixed P Q hP hPQ r d hr hinj hne hd hc e j he hj hw a k hk hkj hki)
  rintro _ ⟨f,rfl⟩
  exact ⟨⟨_,IntermediateField.subset_adjoin _ _ ⟨f,f.seedIndex,rfl,0,rfl⟩⟩,rfl⟩

/-- The paired simultaneous result including all ordinary and signed seeds. -/
theorem paired_with_seeds (e j : ι → ℕ) (he : Function.Injective e)
    (hj : ∀ i,0 < j i) (hw : ∀ i,j i < e i/2) (a b : κ → ι) (k : κ → ℕ)
    (hab : ∀ i,e (a i) < e (b i))
    (hk : ∀ i,2 ≤ k i) (ha : ∀ i,k i < j (a i)) (hb : ∀ i,k i < j (b i)) (hki : Function.Injective k) :
    AlgebraicIndependent (RatFunc ℂ)
      (Sum.elim
        (Sum.elim (fun i => series (Companions.alternatingCompanion (e i) (j i)))
          (Sum.elim (fun z : κ × Bool => series (Companions.alternatingCompanion
          (e (choose a b z)) (index k z)))
            (ordinaryFamily P Q r d)))
        (fun f : Label => series (f.companion f.seedIndex))) := by
  apply LucasRelations.seeds_independent.sumElim_of_tower (S:=E) _
    (paired P Q hP hPQ r d hr hinj hne hd hc e j he hj hw a b k hab hk ha hb hki)
  rintro _ ⟨f,rfl⟩
  exact ⟨⟨_,IntermediateField.subset_adjoin _ _ ⟨f,f.seedIndex,rfl,0,rfl⟩⟩,rfl⟩

end
end BinomialPowerSums.SignedFreedom.Tower
