import BinomialPowerSums.GeneralCompanionAnchorStage
import BinomialPowerSums.OrdinaryPrescribedComplete
import Mathlib.Logic.Equiv.Set

/-!
# One complete ordinary companion block with prescribed other indices

One prescribed exponent is retained at every positive companion index.
Every other distinct prescribed exponent has its own index at least two.
There is no cutoff on the exponents or bound on the number of other
exponents. The fixed exponent's harmonic velocity is retained throughout
the induction, instead of being consumed at the first recovered row.
-/

namespace BinomialPowerSums.Coincident.GeneralCompanionAnchor

open PowerSeries PrimeJet SharedPrime CompanionJets Companions
open HarmonicDigits HigherIndex WeightedPrimeBlocks FullPrimeBlocks
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

local notation "L" => LaurentSeries ℂ

private def optionSum (α β : Type*) : Option (α ⊕ β) ≃ Option α ⊕ β where
  toFun o := match o with
    | none => .inl none
    | some (.inl a) => .inl (some a)
    | some (.inr b) => .inr b
  invFun o := match o with
    | .inl none => none
    | .inl (some a) => some (.inl a)
    | .inr b => some (.inr b)
  left_inv := by rintro (_ | (a | b)) <;> rfl
  right_inv := by rintro ((_ | a) | b) <;> rfl

private def sumSwap (α β γ : Type*) : α ⊕ (β ⊕ γ) ≃ β ⊕ (α ⊕ γ) :=
  (Equiv.sumAssoc α β γ).symm.trans
    ((Equiv.sumCongr (Equiv.sumComm α β) (Equiv.refl γ)).trans
      (Equiv.sumAssoc β α γ))

private def grow (α : Type*) (k : ℕ) : Fin (k+1) ⊕ α ≃ Option (Fin k ⊕ α) :=
  (Equiv.sumCongr finSuccEquivLast (Equiv.refl α)).trans (optionSum (Fin k) α).symm

def retained (anchor : ℕ) : Fin 2 → ℚ⟦X⟧ :=
  ![HarmonicDigits.a,affineHarmonic anchor]

def stage {ι : Type*} (r j : ι → ℕ) (k : ℕ) (i : ι) : ℚ⟦X⟧ :=
  if j i ≤ k then U (r i-1) (j i) else affineHarmonic (r i)

def family {ι : Type*} (anchor : ℕ) (r j : ι → ℕ) (k : ℕ) :
    Fin k ⊕ (ι ⊕ Fin 2) → ℚ⟦X⟧ :=
  Sum.elim (fun n => U (anchor-1) (n.val+1))
    (Sum.elim (stage r j k) (retained anchor))

theorem harmonic_start {ι : Type*} (anchor : ℕ) (hanchor : 5 ≤ anchor)
    (r : ι → ℕ) (hr : ∀ i,5 ≤ r i) (hinj : Function.Injective r)
    (hne : ∀ i,r i ≠ anchor) :
    AlgebraicIndependent (field seeds)
      (Sum.elim (fun i => rationalLift (affineHarmonic (r i)))
        (fun q => rationalLift (retained anchor q))) := by
  let R : Option ι → ℕ := fun o => o.elim anchor r
  have hR : Function.Injective R := by
    intro o p h
    cases o with
    | none =>
      cases p with
      | none => rfl
      | some i => exact False.elim (hne i h.symm)
    | some i =>
      cases p with
      | none => exact False.elim (hne i h)
      | some k => exact congrArg some (hinj h)
  have hRge (o : Option ι) : 5 ≤ R o := by cases o; exact hanchor; exact hr _
  have hlin : LinearIndependent ℚ (fun o => affineHarmonic (R o)) :=
    OrdinaryPrescribedComplete.affine_independent.comp
      (fun o => (⟨R o,hRge o⟩ : {r : ℕ // 5 ≤ r}))
      (fun o p h => hR (congrArg Subtype.val h))
  have hv := velocities_independent R (fun o => by have := hRge o; omega) hlin
  let e : ι ⊕ Fin 2 → Option (Option ι) :=
    Sum.elim (fun i => some (some i)) (fun q => if q=0 then none else some none)
  have he : Function.Injective e := by
    intro x y h
    cases x with
    | inl i =>
      cases y with
      | inl k => simpa [e] using h
      | inr q => fin_cases q <;> simp [e] at h
    | inr q =>
      cases y with
      | inl i => fin_cases q <;> simp [e] at h
      | inr p => fin_cases q <;> fin_cases p <;> simp_all [e]
  convert hv.comp e he using 1
  funext z
  cases z with
  | inl i => rfl
  | inr q => fin_cases q <;> rfl

/-- The induction retains all lower anchor rows, every unused velocity,
and both harmonic references. Selected rows are recovered in increasing
order of their individually prescribed indices. -/
theorem finite_stages {ι : Type*} [Finite ι]
    (anchor : ℕ) (hanchor : 5 ≤ anchor) (r j : ι → ℕ)
    (hr : ∀ i,5 ≤ r i) (hinj : Function.Injective r)
    (hne : ∀ i,r i ≠ anchor) (hj : ∀ i,2 ≤ j i) (k : ℕ) :
    AlgebraicIndependent (field seeds) (fun z => rationalLift (family anchor r j k z)) := by
  classical
  induction k with
  | zero =>
    have h := (harmonic_start anchor hanchor r hr hinj hne).comp
      (Equiv.emptySum (Fin 0) (ι ⊕ Fin 2))
      (Equiv.emptySum (Fin 0) (ι ⊕ Fin 2)).injective
    convert h using 1
    funext z
    rcases z with n | (i | q)
    · exact Fin.elim0 n
    · simp only [family,Sum.elim_inr,Sum.elim_inl,stage,
        if_neg (by have := hj i; omega : ¬ j i ≤ 0)]
      rfl
    · rfl
  | succ k ih =>
    by_cases hk : k=0
    · subst k
      have hv (z : Fin 0 ⊕ (ι ⊕ Fin 2)) :
          WeightedPrimeBlocks.First 2 (family anchor r j 0 z) 0 := by
        rcases z with n | (i | q)
        · exact Fin.elim0 n
        · simp only [family,Sum.elim_inr,Sum.elim_inl,stage,
            if_neg (by have := hj i; omega : ¬ j i ≤ 0)]
          exact (WeightedPrimeBlocks.First.of_full
            (affineHarmonic_first (r i) (by have := hr i; omega))).raise (by decide)
        · fin_cases q
          · exact (WeightedPrimeBlocks.First.of_full a_first).raise (by decide)
          · exact (WeightedPrimeBlocks.First.of_full
              (affineHarmonic_first anchor (by omega))).raise (by decide)
      have hnew := GradedPrimeFlow.constant_replace
        (operation 2 (by decide)) (operation_silent 2 (by decide))
        (U (anchor-1) 1) (C (amplitude (anchor-1) 1)*F (anchor-1))
        (family anchor r j 0) (row_first (anchor-1) 1 (by decide))
        (row_velocity_invariant (anchor-1) 1 2 (by decide)) hv
        (SeedInvariantScalars.seedRing_mem _ (row_velocity_mem (anchor-1) 1 (by omega)))
        (row_velocity_ne_zero (anchor-1) 1) ih
      convert hnew.comp (grow (ι ⊕ Fin 2) 0) (grow (ι ⊕ Fin 2) 0).injective using 1
      funext z
      rcases z with n | (i | q)
      · fin_cases n
        rfl
      · change rationalLift (stage r j 1 i) = rationalLift (stage r j 0 i)
        simp only [stage,if_neg (by have := hj i; omega : ¬ j i ≤ 1),
          if_neg (by have := hj i; omega : ¬ j i ≤ 0)]
      · rfl
    have hkj : 2 ≤ k+1 := by omega
    let s : Set ι := {i | j i=k+1}
    let t : Set ι := sᶜ
    let rest : Fin k ⊕ (t ⊕ Fin 2) → ℚ⟦X⟧ :=
      Sum.elim (fun n => U (anchor-1) (n.val+1))
        (Sum.elim (fun i => stage r j k i.val) (retained anchor))
    let e : s ⊕ (Fin k ⊕ (t ⊕ Fin 2)) ≃ Fin k ⊕ (ι ⊕ Fin 2) :=
      (sumSwap s (Fin k) (t ⊕ Fin 2)).trans
        (Equiv.sumCongr (Equiv.refl (Fin k))
          ((Equiv.sumAssoc s t (Fin 2)).symm.trans
            (Equiv.sumCongr (Equiv.Set.sumCompl s) (Equiv.refl (Fin 2)))))
    have heOld : (fun z => rationalLift (family anchor r j k z)) ∘ e =
        Sum.elim (fun i : s => rationalLift (affineHarmonic (r i.val)))
          (fun z => rationalLift (rest z)) := by
      funext z
      rcases z with i | (n | (i | q))
      · change rationalLift (stage r j k i.val) = rationalLift (affineHarmonic (r i.val))
        have hi : j i.val=k+1 := i.property
        have hnot : ¬ j i.val ≤ k := by omega
        rw [stage,if_neg hnot]
      · rfl
      · rfl
      · rfl
    have hold : AlgebraicIndependent (field seeds)
        (Sum.elim (fun i : s => rationalLift (affineHarmonic (r i.val)))
          (fun z => rationalLift (rest z))) := by
      rw [← heOld]
      exact ih.comp e e.injective
    have hrest (z : Fin k ⊕ (t ⊕ Fin 2)) :
        WeightedPrimeBlocks.First (2*(k+1)-1) (rest z) 0 := by
      rcases z with n | (i | q)
      · exact row_invariant (by omega) (by have := n.isLt; omega)
      · change WeightedPrimeBlocks.First _ (stage r j k i.val) 0
        by_cases h : j i.val ≤ k
        · simp only [stage,if_pos h]
          exact row_invariant (by have := hj i.val; omega) (by omega)
        · simp only [stage,if_neg h]
          exact harmonic_invariant (k+1) (r i.val) hkj (by have := hr i.val; omega)
      · fin_cases q
        · exact reference_invariant (k+1) hkj
        · exact harmonic_invariant (k+1) anchor hkj (by omega)
    have hnew := recover_stage anchor (k+1) hanchor hkj
      (fun i : s => r i.val) (fun i => hr i.val) rest
      ⟨Sum.inr (Sum.inr 0),rfl⟩ ⟨Sum.inr (Sum.inr 1),rfl⟩ hrest hold
    let nextOld : Fin k ⊕ (ι ⊕ Fin 2) → ℚ⟦X⟧ :=
      Sum.elim (fun n => U (anchor-1) (n.val+1))
        (Sum.elim (stage r j (k+1)) (retained anchor))
    have hopt : AlgebraicIndependent (field seeds)
        (fun o : Option (Fin k ⊕ (ι ⊕ Fin 2)) =>
          rationalLift (o.elim (U (anchor-1) (k+1)) nextOld)) := by
      apply (algebraicIndependent_equiv (Equiv.optionCongr e)).mp
      convert hnew.comp (optionSum s (Fin k ⊕ (t ⊕ Fin 2)))
        (optionSum s (Fin k ⊕ (t ⊕ Fin 2))).injective using 1
      funext o
      rcases o with _ | (i | (n | (i | q)))
      · rfl
      · change rationalLift (stage r j (k+1) i.val) =
          rationalLift (U (r i.val-1) (k+1))
        have hi : j i.val=k+1 := i.property
        simp only [stage,hi,le_refl,if_true]
      · rfl
      · change rationalLift (stage r j (k+1) i.val) = rationalLift (stage r j k i.val)
        have hi : j i.val ≠ k+1 := i.property
        have he : (j i.val ≤ k+1) ↔ (j i.val ≤ k) := by omega
        simp only [stage,he]
      · rfl
    convert hopt.comp (grow (ι ⊕ Fin 2) k) (grow (ι ⊕ Fin 2) k).injective using 1
    funext z
    rcases z with n | (i | q)
    · refine Fin.lastCases ?_ (fun m => ?_) n
      · simp [grow,optionSum,family,Fin.val_last]
      · simp [grow,optionSum,family,nextOld]
    · rfl
    · rfl

/-- A complete finite prefix of the fixed exponent's positive companion
block coexists with arbitrarily many other prescribed distinct exponents,
each at its own independently prescribed index at least two. -/
theorem finite_block_and_variable_indices {ι : Type*} [Finite ι]
    (anchor : ℕ) (hanchor : 5 ≤ anchor) (n : ℕ) (r j : ι → ℕ)
    (hr : ∀ i,5 ≤ r i) (hinj : Function.Injective r)
    (hne : ∀ i,r i ≠ anchor) (hj : ∀ i,2 ≤ j i) :
    AlgebraicIndependent (field seeds)
      (Sum.elim (fun q : Fin n => rationalLift (U (anchor-1) (q.val+1)))
        (fun i => rationalLift (U (r i-1) (j i)))) := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  let N := max n (Finset.univ.sup j)
  have hn : n ≤ N := le_max_left _ _
  have hN (i : ι) : j i ≤ N :=
    (Finset.le_sup (f := j) (Finset.mem_univ i)).trans (le_max_right _ _)
  let e : Fin n ⊕ ι → Fin N ⊕ (ι ⊕ Fin 2) := Sum.map (Fin.castLE hn) Sum.inl
  have he : Function.Injective e := Sum.map_injective.mpr ⟨
    fun q p h => Fin.ext (congrArg (fun x : Fin N => x.val) h),Sum.inl_injective⟩
  convert (finite_stages anchor hanchor r j hr hinj hne hj N).comp e he using 1
  funext z
  cases z with
  | inl q => rfl
  | inr i =>
    change rationalLift (U (r i-1) (j i)) = rationalLift (stage r j N i)
    rw [stage,if_pos (hN i)]

/-- The same theorem for the original rational sequence series. The
anchor prefix may be taken large enough to contain its entire canonical
companion block. -/
theorem finite_actual_block {ι : Type*} [Finite ι]
    (anchor : ℕ) (hanchor : 5 ≤ anchor) (n : ℕ) (r j : ι → ℕ)
    (hr : ∀ i,5 ≤ r i) (hinj : Function.Injective r)
    (hne : ∀ i,r i ≠ anchor) (hj : ∀ i,2 ≤ j i) :
    AlgebraicIndependent (field seeds)
      (Sum.elim (fun q : Fin n => series (ordinaryCompanion anchor (q.val+1)))
        (fun i => series (ordinaryCompanion (r i) (j i)))) := by
  have h := finite_block_and_variable_indices anchor hanchor n r j hr hinj hne hj
  convert h using 1
  funext z
  cases z with
  | inl q => simp only [Sum.elim_inl,U,rationalLift_apply,lift_mk,
      Nat.sub_add_cancel (by omega : 1 ≤ anchor)]
  | inr i => simp only [Sum.elim_inr,U,rationalLift_apply,lift_mk,
      Nat.sub_add_cancel (by have := hr i; omega : 1 ≤ r i)]

local instance seedBaseAlgebra : Algebra (RatFunc ℂ) (field seeds) :=
  (field seeds).toSubalgebra.algebra

local instance seedBaseTower : IsScalarTower (RatFunc ℂ) (field seeds) L :=
  .of_algebraMap_eq (R := RatFunc ℂ) (S := field seeds) (A := L) fun _ => rfl

/-- The anchor block and variable-index family coexist with every
ordinary and alternating seed value over the original rational function
field. Taking the anchor prefix through its admissible range includes
every intermediate companion in that prescribed space. -/
theorem finite_actual_block_and_all_seeds {ι : Type*} [Finite ι]
    (anchor : ℕ) (hanchor : 5 ≤ anchor) (n : ℕ) (r j : ι → ℕ)
    (hr : ∀ i,5 ≤ r i) (hinj : Function.Injective r)
    (hne : ∀ i,r i ≠ anchor) (hj : ∀ i,2 ≤ j i) :
    AlgebraicIndependent (RatFunc ℂ)
      (Sum.elim (Sum.elim
        (fun q : Fin n => series (ordinaryCompanion anchor (q.val+1)))
        (fun i => series (ordinaryCompanion (r i) (j i))))
        (fun f : Label => series (f.companion f.seedIndex))) := by
  apply LucasRelations.seeds_independent.sumElim_of_tower (S := field seeds) _
    (finite_actual_block anchor hanchor n r j hr hinj hne hj)
  rintro _ ⟨f,rfl⟩
  refine ⟨⟨_,IntermediateField.subset_adjoin _ _ ?_⟩,rfl⟩
  exact ⟨f,f.seedIndex,rfl,0,rfl⟩

end
end BinomialPowerSums.Coincident.GeneralCompanionAnchor
