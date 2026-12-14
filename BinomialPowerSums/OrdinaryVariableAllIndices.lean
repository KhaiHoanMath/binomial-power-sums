import BinomialPowerSums.OrdinaryFirstVariableStage
import BinomialPowerSums.OrdinaryVariableIndices

/-! # Prescribed ordinary exponents at arbitrary individual positive indices

First-index rows are recovered with their harmonic reference retained.
The later rows can then be recovered in increasing index. The exponent
is distinct across the family, and the index is chosen independently at
each exponent. No lower asymptotic bound or common-index condition is used.
-/

namespace BinomialPowerSums.Coincident.OrdinaryVariable
open PowerSeries PrimeJet SharedPrime CompanionJets Companions
open HarmonicDigits HigherIndex WeightedPrimeBlocks FullPrimeBlocks
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

local notation "L" => LaurentSeries ℂ

local instance seedBaseAlgebra : Algebra (RatFunc ℂ) (field seeds) :=
  (field seeds).toSubalgebra.algebra

local instance seedBaseTower : IsScalarTower (RatFunc ℂ) (field seeds) L :=
  .of_algebraMap_eq (R:=RatFunc ℂ) (S:=field seeds) (A:=L) fun _ ↦ rfl

/-- Finite arbitrary distinct exponents at least five with independently
chosen positive companion indices. Auxiliary deformation rows are allowed. -/
theorem finite_variable_positive_indices {ι : Type*} [Finite ι]
    (r j : ι → ℕ) (hr : ∀ i,5 ≤ r i) (hinj : Function.Injective r)
    (hj : ∀ i,0 < j i) :
    AlgebraicIndependent (field seeds)
      (fun i ↦ rationalLift (U (r i-1) (j i))) := by
  classical
  have hlin : LinearIndependent ℚ (fun i ↦ affineHarmonic (r i)) :=
    OrdinaryPrescribedComplete.affine_independent.comp
      (fun i ↦ (⟨r i,hr i⟩ : {r : ℕ // 5 ≤ r}))
      (fun i k h ↦ hinj (congrArg Subtype.val h))
  have hvel : AlgebraicIndependent (field seeds)
      (fun i ↦ rationalLift (affineHarmonic (r i))) :=
    (velocities_independent r (fun i ↦ by have := hr i; omega) hlin).comp
      some (Option.some_injective _)
  let s : Set ι := {i | j i=1}
  let t : Set ι := sᶜ
  have hold : AlgebraicIndependent (field seeds)
      (Sum.elim (fun i : s ↦ rationalLift (affineHarmonic (r i.val)))
        (fun i : t ↦ rationalLift (affineHarmonic (r i.val)))) := by
    convert hvel.comp (Equiv.Set.sumCompl s) (Equiv.Set.sumCompl s).injective using 1
    funext z
    cases z <;> rfl
  have hfirst := recover_first_stage (fun i : s ↦ r i.val) (fun i ↦ hr i.val)
    (fun i : t ↦ affineHarmonic (r i.val))
    (fun i ↦ WeightedPrimeBlocks.First.of_full
      (affineHarmonic_first (r i.val) (by have := hr i.val; omega))) hold
  let v : Option s → ℚ⟦X⟧ :=
    fun o ↦ o.elim HarmonicDigits.a (fun i ↦ U (r i.val-1) 1)
  have hstart : AlgebraicIndependent (field seeds)
      (Sum.elim (fun i : t ↦ rationalLift (affineHarmonic (r i.val)))
        (fun o ↦ rationalLift (v o))) := by
    convert hfirst.comp (Equiv.sumComm t (Option s))
      (Equiv.sumComm t (Option s)).injective using 1
    funext z
    cases z <;> rfl
  have hv : ∀ k,2 ≤ k → ∀ o,WeightedPrimeBlocks.First (2*k-1) (v o) 0 := by
    intro k hk o
    cases o with
    | none => exact reference_invariant k hk
    | some i => exact row_invariant (by decide) (by omega : 1 < k)
  have hhigher := finite_with_invariants (fun i : t ↦ r i.val)
    (fun i : t ↦ j i.val) (fun i ↦ hr i.val)
    (fun i ↦ by
      have hne : j i.val≠1 := i.property
      have hp := hj i.val
      omega)
    v ⟨none,rfl⟩ hv hstart
  let q : s ⊕ t → t ⊕ Option s := Sum.elim (fun i ↦ Sum.inr (some i)) Sum.inl
  have hq : Function.Injective q := by
    intro i k hik
    cases i <;> cases k <;> simp_all [q]
  have hjoin : AlgebraicIndependent (field seeds)
      (Sum.elim (fun i : s ↦ rationalLift (U (r i.val-1) 1))
        (fun i : t ↦ rationalLift (U (r i.val-1) (j i.val)))) := by
    convert hhigher.comp q hq using 1
    funext z
    cases z <;> rfl
  apply (algebraicIndependent_equiv (Equiv.Set.sumCompl s)).mp
  convert hjoin using 1
  funext z
  cases z with
  | inl i =>
    change rationalLift (U (r i.val-1) (j i.val))=rationalLift (U (r i.val-1) 1)
    rw [show j i.val=1 from i.property]
  | inr i => rfl

/-- Any prescribed distinct ordinary exponents at least five, finite
or infinite, admit independently chosen positive companion indices. -/
theorem variable_positive_indices {ι : Type*}
    (r j : ι → ℕ) (hr : ∀ i,5 ≤ r i) (hinj : Function.Injective r)
    (hj : ∀ i,0 < j i) :
    AlgebraicIndependent (field seeds)
      (fun i ↦ series (ordinaryCompanion (r i) (j i))) := by
  apply algebraicIndependent_of_finite_type
  intro s hs
  let := hs.fintype
  have h := finite_variable_positive_indices (fun i : s ↦ r i.val)
    (fun i : s ↦ j i.val) (fun i ↦ hr i.val)
    (hinj.comp Subtype.val_injective) (fun i ↦ hj i.val)
  convert h using 1
  funext i
  simp only [U,rationalLift_apply,lift_mk,
    Nat.sub_add_cancel (by have := hr i.val; omega : 1 ≤ r i.val)]

/-- The same variable-index family coexists with every ordinary and
alternating seed value over the rational function field. -/
theorem variable_positive_indices_and_all_seeds {ι : Type*}
    (r j : ι → ℕ) (hr : ∀ i,5 ≤ r i) (hinj : Function.Injective r)
    (hj : ∀ i,0 < j i) :
    AlgebraicIndependent (RatFunc ℂ)
      (Sum.elim (fun i ↦ series (ordinaryCompanion (r i) (j i)))
        (fun f : Label ↦ series (f.companion f.seedIndex))) := by
  apply LucasRelations.seeds_independent.sumElim_of_tower
    (S:=field seeds) _ (variable_positive_indices r j hr hinj hj)
  rintro _ ⟨f,rfl⟩
  refine ⟨⟨_,IntermediateField.subset_adjoin _ _ ?_⟩,rfl⟩
  exact ⟨f,f.seedIndex,rfl,0,rfl⟩

end
end BinomialPowerSums.Coincident.OrdinaryVariable
