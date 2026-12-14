import BinomialPowerSums.OrdinaryVariableInvariants
import BinomialPowerSums.OrdinaryVariableAllIndices
import BinomialPowerSums.SignedVariableInvariants

/-! # Joint prescribed companion indices in both signs

Ordinary rows retain all signed harmonic differences throughout their
individually graded recovery. Relative signed recovery then adjoins the
chosen alternating rows, each at its own independently prescribed index.
The ordinary family can be infinite. The harmonic independence premise
is discharged by the exact and uniform results in the endpoint module.
-/

namespace BinomialPowerSums.Coincident.MixedVariable
open PowerSeries PrimeJet SharedPrime CompanionJets Companions HarmonicDigits SignedHarmonicDigits
open SignedPrescribed
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

local notation "E" => field seeds
local notation "L" => LaurentSeries ℂ

/-- Finite simultaneous recovery, with individual indices on both signs,
from the signed harmonic differences at an arbitrary reference. -/
theorem finite_from_differences {ι κ : Type*} [Finite ι] [Finite κ]
    (r j : κ → ℕ) (hr : ∀ i,5 ≤ r i) (hinj : Function.Injective r)
    (hj : ∀ i,0 < j i)
    (s : ℕ) (t : ι → ℕ) (hs : 2 ≤ s) (ht : ∀ i,2 ≤ t i)
    (k : Option ι → ℕ) (hk : ∀ i,0 < k i)
    (hkt : ∀ i,k i < (parameters s t i+1)/2)
    (hlin : LinearIndependent ℚ (differences s t)) :
    AlgebraicIndependent E
      (Sum.elim (fun i ↦ rationalLift (HalfBlocks.row (parameters s t i) (k i)))
        (fun a ↦ rationalLift (U (r a-1) (j a)))) := by
  let w : κ → ℚ⟦X⟧ := fun a ↦ U (r a-1) (j a)
  have h := OrdinaryVariable.finite_joint_odd_invariants r j hr hinj hj
    (differences s t) (differences_law s t) (differences_zero s t) hlin
  have hswap : AlgebraicIndependent E
      (Sum.elim (fun i ↦ rationalLift (differences s t i))
        (fun a ↦ rationalLift (w a))) := by
    convert h.comp (Equiv.sumComm ι κ) (Equiv.sumComm ι κ).injective using 1
    funext z
    cases z <;> rfl
  have hd := SeedInvariantScalars.independent_of_joint w hswap
  have hred := relative_reduced_family w
    (fun a ↦ CrossConstants.ordinary_supported_half (r a-1) (j a)) s t hd
  have hord : AlgebraicIndependent E (fun a ↦ rationalLift (w a)) :=
    h.comp Sum.inl Sum.inl_injective
  have hm : Set.range (fun a ↦ rationalLift (w a)) ⊆
      Set.range (algebraMap (SeedInvariantScalars.extendedField w) L) := by
    rintro _ ⟨a,rfl⟩
    exact ⟨⟨_,SeedInvariantScalars.invariant_field_mem w a⟩,rfl⟩
  have hredjoint := hord.sumElim_of_tower
    (S:=SeedInvariantScalars.extendedField w) hm hred
  apply variable_companions_with_invariants (parameters s t) k
    (fun o ↦ by cases o with | none => exact hs | some i => exact ht i)
    hk hkt w (fun a ↦ CrossConstants.ordinary_half_constant (r a-1) (j a))
  exact hredjoint

/-- An arbitrary ordinary family, finite or infinite, coexists with the
finite signed family. Every companion index is chosen independently. -/
theorem from_differences {ι κ : Type*} [Finite ι]
    (r j : κ → ℕ) (hr : ∀ i,5 ≤ r i) (hinj : Function.Injective r)
    (hj : ∀ i,0 < j i)
    (s : ℕ) (t : ι → ℕ) (hs : 2 ≤ s) (ht : ∀ i,2 ≤ t i)
    (k : Option ι → ℕ) (hk : ∀ i,0 < k i)
    (hkt : ∀ i,k i < (parameters s t i+1)/2)
    (hlin : LinearIndependent ℚ (differences s t)) :
    AlgebraicIndependent E
      (Sum.elim (fun i ↦ series (alternatingCompanion (parameters s t i+1) (k i)))
        (fun a ↦ series (ordinaryCompanion (r a) (j a)))) := by
  classical
  apply algebraicIndependent_of_finite_type
  intro S hS
  let O : Set κ := Sum.inr ⁻¹' S
  have hO : O.Finite := Set.Finite.preimage Sum.inr_injective.injOn hS
  let : Fintype O := hO.fintype
  let q : S → Option ι ⊕ O := fun z ↦ match z with
    | ⟨.inl i,_⟩ => .inl i
    | ⟨.inr a,ha⟩ => .inr ⟨a,ha⟩
  have hq (z : S) : Sum.map id Subtype.val (q z)=z.val := by
    rcases z with ⟨i|a,hz⟩ <;> rfl
  have hqi : Function.Injective q := by
    intro z w hzw
    apply Subtype.ext
    rw [← hq z,← hq w,hzw]
  have h := finite_from_differences (fun a : O ↦ r a.val) (fun a : O ↦ j a.val)
    (fun a ↦ hr a.val) (hinj.comp Subtype.val_injective) (fun a ↦ hj a.val)
    s t hs ht k hk hkt hlin
  convert h.comp q hqi using 1
  funext z
  rcases z with ⟨i|a,hz⟩
  · simp only [q,HalfBlocks.row,rationalLift_apply,lift_mk,Sum.elim_inl]
  · simp only [q,U,rationalLift_apply,lift_mk,Sum.elim_inr,
      Nat.sub_add_cancel (by have := hr a; omega : 1 ≤ r a)]

/-- Reduced harmonic independence suffices for arbitrary prescribed
mixed companion indices, without a common index on either sign. -/
theorem of_reduced_independence {κ : Type*} {n : ℕ}
    (r j : κ → ℕ) (hr : ∀ i,5 ≤ r i) (hinj : Function.Injective r)
    (hj : ∀ i,0 < j i)
    (s k : Fin n → ℕ) (hs : ∀ i,2 ≤ s i) (hk : ∀ i,0 < k i)
    (hks : ∀ i,k i < (s i+1)/2)
    (hlin : LinearIndependent ℚ (fun i ↦ halfReduced (s i))) :
    AlgebraicIndependent E
      (Sum.elim (fun i ↦ series (alternatingCompanion (s i+1) (k i)))
        (fun a ↦ series (ordinaryCompanion (r a) (j a)))) := by
  classical
  cases n with
  | zero =>
    have h := OrdinaryVariable.variable_positive_indices r j hr hinj hj
    convert h.comp (Equiv.emptySum (Fin 0) κ) (Equiv.emptySum (Fin 0) κ).injective using 1
    funext z
    cases z with
    | inl i => exact Fin.elim0 i
    | inr a => rfl
  | succ n =>
    let k' : Option (Fin n) → ℕ := fun o ↦ k ((finSuccEquiv n).symm o)
    have hp (o : Option (Fin n)) :
        parameters (s 0) (fun i : Fin n ↦ s i.succ) o = s ((finSuccEquiv n).symm o) := by
      cases o <;> rfl
    have h := from_differences r j hr hinj hj (s 0) (fun i : Fin n ↦ s i.succ)
      (hs 0) (fun i ↦ hs i.succ) k' (fun o ↦ hk _)
      (fun o ↦ by simpa only [hp] using hks ((finSuccEquiv n).symm o))
      (differences_of_reduced_independence s hlin)
    let e := Equiv.sumCongr (finSuccEquiv n) (Equiv.refl κ)
    convert h.comp e e.injective using 1
    funext z
    cases z with
    | inl i =>
      change series (alternatingCompanion (s i+1) (k i)) =
        series (alternatingCompanion
          (parameters (s 0) (fun i : Fin n ↦ s i.succ) ((finSuccEquiv n) i)+1)
          (k' ((finSuccEquiv n) i)))
      rw [hp]
      simp only [k',Equiv.symm_apply_apply]
    | inr a => rfl

end
end BinomialPowerSums.Coincident.MixedVariable
