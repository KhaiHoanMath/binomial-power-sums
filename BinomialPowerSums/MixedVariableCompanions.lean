import BinomialPowerSums.OrdinaryVariableOddInvariants
import BinomialPowerSums.SignedVariableInvariantRecovery
import BinomialPowerSums.SignedPrescribedSextic

/-! # Both signs with independently prescribed companion indices

The ordinary family may be finite or infinite and has one selected
positive companion at each distinct exponent at least five.  The signed
family has at most six distinct exponents, with its own admissible positive
index at every exponent.  The two index assignments are independent, and
no condition separates ordinary exponents from signed exponents.
-/


namespace BinomialPowerSums.Coincident.MixedVariable
open PowerSeries PrimeJet SharedPrime CompanionJets Companions HarmonicDigits SignedHarmonicDigits
open SignedPrescribed
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

local notation "L" => LaurentSeries ℂ
local instance mixedVariableSeedBaseAlgebra : Algebra (RatFunc ℂ) (field seeds) :=
  (field seeds).toSubalgebra.algebra
local instance mixedVariableSeedBaseTower : IsScalarTower (RatFunc ℂ) (field seeds) L :=
  .of_algebraMap_eq (R:=RatFunc ℂ) (S:=field seeds) (A:=L) fun _ ↦ rfl

/-- Relative recovery from the actual signed harmonic differences. -/
theorem finite_joint_from_differences {ι κ : Type*} [Finite ι] [Finite κ]
    (r j : ι → ℕ) (hr : ∀ i,5 ≤ r i) (hinj : Function.Injective r)
    (hj : ∀ i,0 < j i) (s : ℕ) (t : κ → ℕ) (k : Option κ → ℕ)
    (hs : 2 ≤ s) (ht : ∀ i,2 ≤ t i) (hk : ∀ i,0 < k i)
    (hks : ∀ i,k i < (parameters s t i+1)/2)
    (hlin : LinearIndependent ℚ (differences s t)) :
    AlgebraicIndependent (field seeds)
      (Sum.elim (fun o ↦ rationalLift (HalfBlocks.row (parameters s t o) (k o)))
        (fun i ↦ rationalLift (U (r i-1) (j i)))) := by
  let w : ι → ℚ⟦X⟧ := fun i ↦ U (r i-1) (j i)
  have h := OrdinaryVariable.finite_variable_joint_odd_invariants
    r j hr hinj hj (differences s t) (differences_law s t)
    (differences_zero s t) hlin
  have hswap : AlgebraicIndependent (field seeds)
      (Sum.elim (fun i ↦ rationalLift (differences s t i))
        (fun i ↦ rationalLift (w i))) := by
    convert h.comp (Equiv.sumComm κ ι) (Equiv.sumComm κ ι).injective using 1
    funext z
    cases z <;> rfl
  have hdiff := SeedInvariantScalars.independent_of_joint w hswap
  have hred := relative_reduced_family w
    (fun i ↦ CrossConstants.ordinary_supported_half _ _) s t hdiff
  have hOrd : AlgebraicIndependent (field seeds) (fun i ↦ rationalLift (w i)) :=
    h.comp Sum.inl Sum.inl_injective
  have hm : Set.range (fun i ↦ rationalLift (w i)) ⊆
      Set.range (algebraMap (SeedInvariantScalars.extendedField w) L) := by
    rintro _ ⟨i,rfl⟩
    exact ⟨⟨_,SeedInvariantScalars.invariant_field_mem w i⟩,rfl⟩
  have hstart := hOrd.sumElim_of_tower (S:=SeedInvariantScalars.extendedField w) hm hred
  exact variable_companions_joint_invariants (parameters s t) k
    (by
      rintro (_|i)
      · exact hs
      · exact ht i) hk hks w
    (fun k hk i ↦ CrossConstants.ordinary_weighted_half_constant _ _ k hk) hstart

/-- The mixed argument only needs independence of the finite signed
harmonic quotient family.  Every ordinary index remains prescribed. -/
theorem finite_joint_of_reduced {ι : Type*} [Finite ι] {n : ℕ}
    (r j : ι → ℕ) (hr : ∀ i,5 ≤ r i) (hinj : Function.Injective r)
    (hj : ∀ i,0 < j i) (s k : Fin n → ℕ) (hs : ∀ i,2 ≤ s i)
    (hk : ∀ i,0 < k i) (hks : ∀ i,k i < (s i+1)/2)
    (hlin : LinearIndependent ℚ (fun i ↦ halfReduced (s i))) :
    AlgebraicIndependent (field seeds)
      (Sum.elim (fun i ↦ rationalLift (HalfBlocks.row (s i) (k i)))
        (fun i ↦ rationalLift (U (r i-1) (j i)))) := by
  classical
  cases n with
  | zero =>
    let v : Empty → ℚ⟦X⟧ := fun i ↦ nomatch i
    have h := OrdinaryVariable.finite_variable_joint_odd_invariants
      r j hr hinj hj v (fun i ↦ nomatch i) (fun i ↦ nomatch i)
      linearIndependent_empty_type
    have hOrd := h.comp Sum.inl Sum.inl_injective
    convert hOrd.comp (Equiv.emptySum (Fin 0) ι) (Equiv.emptySum (Fin 0) ι).injective using 1
    funext z
    cases z with
    | inl i => exact Fin.elim0 i
    | inr i => rfl
  | succ n =>
    let ko : Option (Fin n) → ℕ := fun o ↦ o.elim (k 0) (fun i ↦ k i.succ)
    have h := finite_joint_from_differences r j hr hinj hj (s 0)
      (fun i : Fin n ↦ s i.succ) ko (hs 0) (fun i ↦ hs i.succ)
      (by
        rintro (_|i)
        · exact hk 0
        · exact hk i.succ)
      (by
        rintro (_|i)
        · exact hks 0
        · exact hks i.succ)
      (differences_of_reduced_independence s hlin)
    let e := Equiv.sumCongr (finSuccEquiv n) (Equiv.refl ι)
    convert h.comp e e.injective using 1
    funext z
    cases z with
    | inl i => refine Fin.cases ?_ (fun i ↦ ?_) i <;> rfl
    | inr i => rfl

/-- Every finite ordinary variable-index family coexists with up to six
signed companions, each with its own prescribed admissible positive index. -/
theorem finite_at_most_six {ι : Type*} [Finite ι] {n : ℕ} (hn : n ≤ 6)
    (r j : ι → ℕ) (hr : ∀ i,5 ≤ r i) (hinj : Function.Injective r)
    (hj : ∀ i,0 < j i) (e k : Fin n → ℕ) (he : Function.Injective e)
    (hk : ∀ i,0 < k i) (hke : ∀ i,k i < e i/2) :
    AlgebraicIndependent (field seeds)
      (Sum.elim (fun i ↦ series (alternatingCompanion (e i) (k i)))
        (fun i ↦ series (ordinaryCompanion (r i) (j i)))) := by
  have hmin (i : Fin n) : 4 ≤ e i := by have := hk i; have := hke i; omega
  have hei : Function.Injective (fun i ↦ e i-1) := by
    intro i l hil
    apply he
    have hi := hmin i
    have hl := hmin l
    change e i-1=e l-1 at hil
    omega
  have h := finite_joint_of_reduced r j hr hinj hj (fun i ↦ e i-1) k
    (fun i ↦ by have := hmin i; omega) hk
    (fun i ↦ by
      simpa only [Nat.sub_add_cancel (by have := hmin i; omega : 1 ≤ e i)] using hke i)
    (reduced_at_most_six hn (fun i ↦ e i-1) hei (fun i ↦ by have := hmin i; omega))
  convert h using 1
  funext z
  cases z with
  | inl i =>
    simp only [Sum.elim_inl,HalfBlocks.row,rationalLift_apply,lift_mk,
      Nat.sub_add_cancel (by have := hmin i; omega : 1 ≤ e i)]
  | inr i =>
    simp only [Sum.elim_inr,U,rationalLift_apply,lift_mk,
      Nat.sub_add_cancel (by have := hr i; omega : 1 ≤ r i)]

/-- The ordinary family may be infinite.  Both signs have separately
prescribed companion indices, and the signed cardinality is at most six.
The ordinary and signed exponent sets may overlap. -/
theorem at_most_six {ι : Type*} {n : ℕ} (hn : n ≤ 6)
    (r j : ι → ℕ) (hr : ∀ i,5 ≤ r i) (hinj : Function.Injective r)
    (hj : ∀ i,0 < j i) (e k : Fin n → ℕ) (he : Function.Injective e)
    (hk : ∀ i,0 < k i) (hke : ∀ i,k i < e i/2) :
    AlgebraicIndependent (field seeds)
      (Sum.elim (fun i ↦ series (alternatingCompanion (e i) (k i)))
        (fun i ↦ series (ordinaryCompanion (r i) (j i)))) := by
  classical
  apply algebraicIndependent_of_finite_type
  intro s hs
  let t : Set ι := Sum.inr ⁻¹' s
  have ht : t.Finite := Set.Finite.preimage Sum.inr_injective.injOn hs
  let := ht.fintype
  let q : s → Fin n ⊕ t
    | ⟨Sum.inl i,_⟩ => Sum.inl i
    | ⟨Sum.inr i,hi⟩ => Sum.inr ⟨i,hi⟩
  have hqval (z : s) : Sum.map id Subtype.val (q z)=z.val := by
    rcases z with ⟨(i|i),hz⟩ <;> rfl
  have hq : Function.Injective q := by
    intro z w h
    apply Subtype.ext
    rw [← hqval z,← hqval w,h]
  have h := finite_at_most_six hn (fun i : t ↦ r i.val) (fun i ↦ j i.val)
    (fun i ↦ hr i.val) (hinj.comp Subtype.val_injective) (fun i ↦ hj i.val)
    e k he hk hke
  convert h.comp q hq using 1
  funext z
  rcases z with ⟨(i|i),hz⟩ <;> rfl

/-- All seed values of both signs remain jointly independent with the
mixed variable-index family over the rational function field. -/
theorem at_most_six_with_seeds {ι : Type*} {n : ℕ} (hn : n ≤ 6)
    (r j : ι → ℕ) (hr : ∀ i,5 ≤ r i) (hinj : Function.Injective r)
    (hj : ∀ i,0 < j i) (e k : Fin n → ℕ) (he : Function.Injective e)
    (hk : ∀ i,0 < k i) (hke : ∀ i,k i < e i/2) :
    AlgebraicIndependent (RatFunc ℂ)
      (Sum.elim (Sum.elim (fun i ↦ series (alternatingCompanion (e i) (k i)))
        (fun i ↦ series (ordinaryCompanion (r i) (j i))))
        (fun f : Label ↦ series (f.companion f.seedIndex))) := by
  apply LucasRelations.seeds_independent.sumElim_of_tower (S:=field seeds) _
    (at_most_six hn r j hr hinj hj e k he hk hke)
  rintro _ ⟨f,rfl⟩
  exact ⟨⟨_,IntermediateField.subset_adjoin _ _ ⟨f,f.seedIndex,rfl,0,rfl⟩⟩,rfl⟩

end
end BinomialPowerSums.Coincident.MixedVariable
