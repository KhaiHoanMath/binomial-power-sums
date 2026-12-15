import BinomialPowerSums.OrdinaryVariableStage
import BinomialPowerSums.OrdinaryPrescribedComplete
import Mathlib.Logic.Equiv.Set

-- SOURCE: BinomialPowerSums/GeneralCompanionAnchorStage.lean

/-!
# Recovering a companion stage while preserving one exponent's velocity

A fixed prescribed ordinary exponent supplies the distinguished
cancelling coordinate. Its harmonic velocity is retained as an invariant.
Every other selected exponent consumes its own unused harmonic velocity.
The even prime weight then recovers the original companion rows. This
permits the fixed exponent to be used again at later indices.
-/

namespace BinomialPowerSums.Coincident.GeneralCompanionAnchor

open PowerSeries PrimeJet SharedPrime CompanionJets Companions OrdinaryVariable
open HarmonicDigits HigherIndex WeightedPrimeBlocks FullPrimeBlocks
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

local notation "L" => LaurentSeries ℂ

theorem velocity_decomposition (r : ℕ) :
    HarmonicDigits.normalized r-HarmonicDigits.normalized 3 = affineHarmonic r+C ((r:ℚ)-3)*HarmonicDigits.a := by
  simp only [affineHarmonic,HarmonicDigits.a,map_sub,map_natCast,map_ofNat]
  ring

theorem velocity_ne_zero (r : ℕ) (hr : 5 ≤ r) : HarmonicDigits.normalized r-HarmonicDigits.normalized 3 ≠ 0 := by
  intro h
  have hc := congrArg (coeff 1) h
  rw [map_sub,normalized_one,normalized_one,map_zero] at hc
  have hr' : (5:ℚ) ≤ r := by exact_mod_cast hr
  norm_num at hc
  linarith

private theorem lifted_constant_mem (A : Subalgebra (field seeds) L) (q : ℚ) :
    rationalLift (C q) ∈ A := by
  rw [rationalLift_C]
  exact A.algebraMap_mem (⟨_,SubfieldClass.ratCast_mem (field seeds) q⟩ : field seeds)

/-- Translating each unused velocity by a multiple of the retained
harmonic reference preserves joint algebraic independence. -/
theorem uncorrected_velocities {ι κ : Type*} [Finite ι] [Finite κ]
    (r : ι → ℕ) (v : κ → ℚ⟦X⟧) (ha : ∃ k,v k=HarmonicDigits.a)
    (hi : AlgebraicIndependent (field seeds)
      (Sum.elim (fun i => rationalLift (affineHarmonic (r i)))
        (fun k => rationalLift (v k)))) :
    AlgebraicIndependent (field seeds)
      (Sum.elim (fun i => rationalLift (HarmonicDigits.normalized (r i)-HarmonicDigits.normalized 3))
        (fun k => rationalLift (v k))) := by
  apply independent_of_mem_adjoin hi
  let A := Algebra.adjoin (field seeds) (Set.range
    (Sum.elim (fun i => rationalLift (HarmonicDigits.normalized (r i)-HarmonicDigits.normalized 3))
      (fun k => rationalLift (v k))))
  have hm (i : ι ⊕ κ) :
      Sum.elim (fun i => rationalLift (HarmonicDigits.normalized (r i)-HarmonicDigits.normalized 3))
        (fun k => rationalLift (v k)) i ∈ A :=
    Algebra.subset_adjoin (Set.mem_range_self i)
  obtain ⟨a,ha⟩ := ha
  have hamem : rationalLift HarmonicDigits.a ∈ A := ha ▸ hm (Sum.inr a)
  rintro (i|k)
  · have he : affineHarmonic (r i) =
        (HarmonicDigits.normalized (r i)-HarmonicDigits.normalized 3)-C ((r i:ℚ)-3)*HarmonicDigits.a := by
      rw [velocity_decomposition]
      ring
    change rationalLift (affineHarmonic (r i)) ∈ A
    rw [he,map_sub,map_mul]
    exact A.sub_mem (hm (Sum.inl i)) (A.mul_mem (lifted_constant_mem A _) hamem)
  · exact hm (Sum.inr k)

/-- Recover an arbitrary group at a higher index, while preserving the
reference `a`, the fixed exponent's velocity, and every supplied invariant.
The fixed exponent itself is recovered again at this stage. -/
theorem recover_stage {ι κ : Type*} [Finite ι] [Finite κ]
    (anchor j : ℕ) (hanchor : 5 ≤ anchor) (hj : 2 ≤ j)
    (r : ι → ℕ) (hr : ∀ i,5 ≤ r i)
    (v : κ → ℚ⟦X⟧) (ha : ∃ k,v k=HarmonicDigits.a)
    (hanchorv : ∃ k,v k=affineHarmonic anchor)
    (hv : ∀ k,WeightedPrimeBlocks.First (2*j-1) (v k) 0)
    (hi : AlgebraicIndependent (field seeds)
      (Sum.elim (fun i => rationalLift (affineHarmonic (r i)))
        (fun k => rationalLift (v k)))) :
    AlgebraicIndependent (field seeds)
      (Sum.elim (fun o : Option ι => rationalLift
        (o.elim (U (anchor-1) j) (fun i => U (r i-1) j)))
        (fun k => rationalLift (v k))) := by
  have hamem : liftQ HarmonicDigits.a ∈ SeedInvariantScalars.coefficientRing v := by
    obtain ⟨k,hk⟩ := ha
    rw [← hk]
    exact SeedInvariantScalars.invariant_mem v k
  have hhmem : liftQ (affineHarmonic anchor) ∈ SeedInvariantScalars.coefficientRing v := by
    obtain ⟨k,hk⟩ := hanchorv
    rw [← hk]
    exact SeedInvariantScalars.invariant_mem v k
  have hvelmem : liftQ (HarmonicDigits.normalized anchor-HarmonicDigits.normalized 3) ∈
      SeedInvariantScalars.coefficientRing v := by
    rw [velocity_decomposition,map_add,map_mul]
    exact add_mem hhmem (mul_mem (by
      rw [liftQ,PowerSeries.map_C]
      exact (SeedInvariantScalars.coefficientRing v).algebraMap_mem _) hamem)
  have hvel0 : WeightedPrimeBlocks.First (2*j-1) (HarmonicDigits.normalized anchor-HarmonicDigits.normalized 3) 0 := by
    rw [velocity_decomposition]
    simpa only [zero_mul,mul_zero,zero_add,add_zero] using
      (harmonic_invariant j anchor hj (by omega)).add
        ((WeightedPrimeBlocks.First.rational_constant (by omega : 0 < 2*j-1)
          ((anchor:ℚ)-3)).mul (reference_invariant j hj))
  have hx : WeightedPrimeBlocks.First (2*j-1) (coordinate j (anchor-1))
      (HarmonicDigits.normalized anchor-HarmonicDigits.normalized 3) := by
    simpa only [Nat.sub_add_cancel (by omega : 1 ≤ anchor)] using
      coordinate_first j (anchor-1) (by omega) (by omega)
  have hy (i : ι) : WeightedPrimeBlocks.First (2*j-1) (coordinate j (r i-1))
      (HarmonicDigits.normalized (r i)-HarmonicDigits.normalized 3) := by
    simpa only [Nat.sub_add_cancel (by have := hr i; omega : 1 ≤ r i)] using
      coordinate_first j (r i-1) (by omega) (by have := hr i; omega)
  have hb (i : ι) : WeightedPrimeBlocks.First (2*j-1)
      (HarmonicDigits.normalized (r i)-HarmonicDigits.normalized 3) 0 := by
    rw [velocity_decomposition]
    simpa only [zero_mul,mul_zero,zero_add,add_zero] using
      (harmonic_invariant j (r i) hj (by have := hr i; omega)).add
        ((WeightedPrimeBlocks.First.rational_constant (by omega : 0 < 2*j-1)
          ((r i:ℚ)-3)).mul (reference_invariant j hj))
  have hodd := GradedPrimeFlow.affine_replace
    (operation (2*j-1) (by omega)) (operation_silent _ (by omega))
    (coordinate j (anchor-1)) (HarmonicDigits.normalized anchor-HarmonicDigits.normalized 3)
    (fun i => coordinate j (r i-1)) (fun i => HarmonicDigits.normalized (r i)-HarmonicDigits.normalized 3) v
    hx hvel0 hy hb hv hvelmem (velocity_ne_zero anchor hanchor)
    (uncorrected_velocities r v ha hi)
  let z : Option ι ⊕ κ → ℚ⟦X⟧ :=
    Sum.elim (fun o => o.elim (coordinate j (anchor-1))
      (fun i => coordinate j (r i-1))) v
  have hz : AlgebraicIndependent (field seeds) (fun i => rationalLift (z i)) := by
    convert hodd using 1
    funext i
    cases i <;> rfl
  have hz0 : ∀ i,WeightedPrimeBlocks.First (2*j) (z i) 0 := by
    rintro ((_ | i) | k)
    · exact hx.raise (by omega)
    · exact (hy i).raise (by omega)
    · exact (hv k).raise (by omega)
  have heven := GradedPrimeFlow.constant_replace
    (operation (2*j) (by omega)) (operation_silent _ (by omega))
    (U 2 j) (C (amplitude 2 j)*F 2) z
    (row_first 2 j (by omega)) (row_velocity_invariant 2 j (2*j) (by omega)) hz0
    (SeedInvariantScalars.seedRing_mem z (row_velocity_mem 2 j (by decide)))
    (row_velocity_ne_zero 2 j) hz
  let e : Option (Option ι) ⊕ κ → Option (Option ι ⊕ κ) :=
    Sum.elim (fun o => o.elim none (fun i => some (Sum.inl i)))
      (fun k => some (Sum.inr k))
  have he : Function.Injective e := by
    intro i k hik
    cases i with
    | inl i =>
      cases k with
      | inl k => cases i <;> cases k <;> simp_all [e]
      | inr k => cases i <;> simp_all [e]
    | inr i =>
      cases k with
      | inl k => cases k <;> simp_all [e]
      | inr k => simp_all [e]
  let original : Option (Option ι) ⊕ κ → L :=
    Sum.elim (fun o => rationalLift (o.elim (U 2 j)
      (fun o => o.elim (U (anchor-1) j) (fun i => U (r i-1) j))))
      (fun k => rationalLift (v k))
  have hfull : AlgebraicIndependent (field seeds) original := by
    apply independent_of_mem_adjoin (heven.comp e he)
    let A := Algebra.adjoin (field seeds) (Set.range original)
    have hm (i) : original i ∈ A := Algebra.subset_adjoin (Set.mem_range_self i)
    rintro ((_ | (_ | i)) | k)
    · exact hm (Sum.inl none)
    · exact OrdinaryVariable.lifted_coordinate_mem A j (anchor-1) (by omega)
        (hm (Sum.inl none)) (hm (Sum.inl (some none)))
    · exact OrdinaryVariable.lifted_coordinate_mem A j (r i-1)
        (by have := hr i; omega) (hm (Sum.inl none))
        (hm (Sum.inl (some (some i))))
    · exact hm (Sum.inr k)
  let q : Option ι ⊕ κ → Option (Option ι) ⊕ κ := Sum.map some id
  have hq : Function.Injective q :=
    Sum.map_injective.mpr ⟨Option.some_injective _,Function.injective_id⟩
  convert hfull.comp q hq using 1
  funext i
  cases i <;> rfl

end
end BinomialPowerSums.Coincident.GeneralCompanionAnchor


-- SOURCE: BinomialPowerSums/GeneralCompanionAnchorTower.lean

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


-- SOURCE: BinomialPowerSums/GeneralCompanionAnchorFirst.lean

/-!
# The first companion stage with a retained harmonic velocity

For a fixed ordinary exponent `anchor`, subtract its normalized first
coordinate from every other exponent's coordinate. Subtracting the
quadratic reference term `((r-anchor)/2) * a^2` leaves the weight-one
velocity `H_r-H_anchor`. This permits the harmonic velocity of the fixed
exponent to remain among the invariants. The weight-two operation then
recovers the original first companions together with the reference `a`.
-/

namespace BinomialPowerSums.Coincident.GeneralCompanionAnchor.First
open PowerSeries PrimeJet SharedPrime CompanionJets Companions
open HarmonicDigits HigherIndex WeightedPrimeBlocks FullPrimeBlocks
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

local notation "L" => LaurentSeries ℂ

/-- The scaling of an original row in a normalized cancelling coordinate. -/
def rowScaling (j s : ℕ) : ℚ⟦X⟧ := C ((amplitude s j)⁻¹)*inverse (s+1)

theorem coordinate_eq (j s : ℕ) :
    coordinate j s = rowScaling j s*U s j-rowScaling j 2*U 2 j := by
  have h2 : (2:ℚ)^(2*j) ≠ 0 := pow_ne_zero _ (by norm_num)
  have ha := (amplitude_pos 2 j).ne'
  have hb := (amplitude_pos s j).ne'
  have hcs : C ((2^(2*j)*amplitude 2 j*amplitude s j)⁻¹) *
      C (2^(2*j)*amplitude 2 j) = C ((amplitude s j)⁻¹) := by
    rw [← map_mul]
    congr 1
    field_simp [h2,ha,hb]
  have hca : C ((2^(2*j)*amplitude 2 j*amplitude s j)⁻¹) *
      C (2^(2*j)*amplitude s j) = C ((amplitude 2 j)⁻¹) := by
    rw [← map_mul]
    congr 1
    field_simp [h2,ha,hb]
  have h3 : inverse 3*F 2=1 := by rw [seed_eq]; exact inverse_seed 3
  have hs : inverse (s+1)*F s=1 := by rw [seed_eq]; exact inverse_seed (s+1)
  unfold coordinate HigherIndex.scaling SharedPrime.W rowScaling
  rw [first_amplitude,first_amplitude]
  calc
    _ = (C ((2^(2*j)*amplitude 2 j*amplitude s j)⁻¹)*C (2^(2*j)*amplitude 2 j))*
        ((inverse 3*F 2)*inverse (s+1)*U s j) -
        (C ((2^(2*j)*amplitude 2 j*amplitude s j)⁻¹)*C (2^(2*j)*amplitude s j))*
        ((inverse (s+1)*F s)*inverse 3*U 2 j) := by ring
    _ = _ := by rw [hcs,hca,h3,hs]; ring

theorem lifted_scaling_mem (A : Subalgebra (field seeds) L)
    (j s : ℕ) (hs : 2 ≤ s) : rationalLift (rowScaling j s) ∈ A := by
  have hf : rationalLift (F s) ∈ field seeds := SharedPrime.seed_mem hs
  have hm : rationalLift (inverse (s+1))*rationalLift (F s)=1 := by
    rw [← map_mul,seed_eq,inverse_seed,map_one]
  have he : rationalLift (inverse (s+1))=(rationalLift (F s))⁻¹ :=
    (mul_eq_one_iff_eq_inv₀ (right_ne_zero_of_mul_eq_one hm)).mp hm
  rw [rowScaling,map_mul,rationalLift_C,he]
  apply A.mul_mem
  · exact A.algebraMap_mem
      (⟨_,SubfieldClass.ratCast_mem (field seeds) _⟩ : field seeds)
  · exact A.algebraMap_mem (⟨_,inv_mem hf⟩ : field seeds)

/-- The difference of two normalized coordinates is generated by their
original rows; the auxiliary cubic row cancels. -/
theorem relative_coordinate_mem (A : Subalgebra (field seeds) L)
    (j s t : ℕ) (hs : 2 ≤ s) (ht : 2 ≤ t)
    (hu : rationalLift (U s j) ∈ A) (hv : rationalLift (U t j) ∈ A) :
    rationalLift (coordinate j s-coordinate j t) ∈ A := by
  have he : coordinate j s-coordinate j t =
      rowScaling j s*U s j-rowScaling j t*U t j := by
    rw [coordinate_eq,coordinate_eq]
    ring
  rw [he,map_sub,map_mul,map_mul]
  exact A.sub_mem (A.mul_mem (lifted_scaling_mem A j s hs) hu)
    (A.mul_mem (lifted_scaling_mem A j t ht) hv)

/-- The first-stage relative coordinate with its quadratic correction. -/
def relative (anchor r : ℕ) : ℚ⟦X⟧ :=
  coordinate 1 (r-1)-coordinate 1 (anchor-1)-
    C (((r:ℚ)-anchor)/2)*HarmonicDigits.a^2

theorem relative_first (anchor r : ℕ) (hanchor : 5 ≤ anchor) (hr : 5 ≤ r) :
    WeightedPrimeBlocks.First 1 (relative anchor r)
      (affineHarmonic r-affineHarmonic anchor) := by
  have hx : WeightedPrimeBlocks.First 1 (coordinate 1 (r-1))
      (HarmonicDigits.normalized r-HarmonicDigits.normalized 3) := by
    simpa only [Nat.sub_add_cancel (by omega : 1 ≤ r)] using
      coordinate_first 1 (r-1) (by decide) (by omega)
  have hy : WeightedPrimeBlocks.First 1 (coordinate 1 (anchor-1))
      (HarmonicDigits.normalized anchor-HarmonicDigits.normalized 3) := by
    simpa only [Nat.sub_add_cancel (by omega : 1 ≤ anchor)] using
      coordinate_first 1 (anchor-1) (by decide) (by omega)
  have ha : WeightedPrimeBlocks.First 1 HarmonicDigits.a 1 :=
    WeightedPrimeBlocks.First.of_full a_first
  have hc : (2:ℚ⟦X⟧)*C (((r:ℚ)-anchor)/2)=C ((r:ℚ)-anchor) := by
    rw [show (2:ℚ⟦X⟧)=C (2:ℚ) by rw [map_ofNat],← map_mul]
    congr 1
    ring
  have h := (hx.sub hy).sub ((WeightedPrimeBlocks.First.rational_constant
    (by decide : 0 < 1) (((r:ℚ)-anchor)/2)).mul (ha.mul ha))
  convert h using 1
  · simp only [relative,pow_two]
  · simp only [zero_mul,zero_add,one_mul,mul_one]
    rw [velocity_decomposition,velocity_decomposition]
    have hcoef : C ((r:ℚ)-3)-C ((anchor:ℚ)-3) =
        (2:ℚ⟦X⟧)*C (((r:ℚ)-anchor)/2) := by
      rw [hc,← map_sub]
      congr 1
      ring
    calc
      _ = (affineHarmonic r+C ((r:ℚ)-3)*HarmonicDigits.a)-
          (affineHarmonic anchor+C ((anchor:ℚ)-3)*HarmonicDigits.a)-
          (C ((r:ℚ)-3)-C ((anchor:ℚ)-3))*HarmonicDigits.a := by ring
      _ = _ := by rw [hcoef]; ring

private theorem independent_sub_reference
    {K E ι κ : Type*} [Field K] [Field E] [Algebra K E]
    [Finite ι] [Finite κ]
    (x : ι → E) (y : κ → E) (a : E) (ha : ∃ k,y k=a)
    (hi : AlgebraicIndependent K (Sum.elim x y)) :
    AlgebraicIndependent K (Sum.elim (fun i => x i-a) y) := by
  apply independent_of_mem_adjoin hi
  let A := Algebra.adjoin K (Set.range (Sum.elim (fun i => x i-a) y))
  have hm (i : ι ⊕ κ) : Sum.elim (fun i => x i-a) y i ∈ A :=
    Algebra.subset_adjoin (Set.mem_range_self i)
  obtain ⟨k,hk⟩ := ha
  have hamem : a ∈ A := hk ▸ hm (Sum.inr k)
  rintro (i|j)
  · change x i ∈ A
    simpa only [Sum.elim_inl,sub_add_cancel] using A.add_mem (hm (Sum.inl i)) hamem
  · exact hm (Sum.inr j)

theorem relative_velocities {ι κ : Type*} [Finite ι] [Finite κ]
    (anchor : ℕ) (r : ι → ℕ) (v : κ → ℚ⟦X⟧)
    (hanchorv : ∃ k,v k=affineHarmonic anchor)
    (hi : AlgebraicIndependent (field seeds)
      (Sum.elim (fun i => rationalLift (affineHarmonic (r i)))
        (fun k => rationalLift (v k)))) :
    AlgebraicIndependent (field seeds)
      (Sum.elim (fun i => rationalLift (affineHarmonic (r i)-affineHarmonic anchor))
        (fun k => rationalLift (v k))) := by
  obtain ⟨k,hk⟩ := hanchorv
  simpa only [map_sub] using independent_sub_reference
    (fun i => rationalLift (affineHarmonic (r i)))
    (fun k => rationalLift (v k)) (rationalLift (affineHarmonic anchor))
    ⟨k,congrArg rationalLift hk⟩ hi

/-- Recover all selected first companions, the anchor first companion,
and the harmonic reference, while retaining the anchor harmonic velocity
and every supplied invariant. -/
theorem recover_first {ι κ : Type*} [Finite ι] [Finite κ]
    (anchor : ℕ) (hanchor : 5 ≤ anchor) (r : ι → ℕ) (hr : ∀ i,5 ≤ r i)
    (v : κ → ℚ⟦X⟧) (hanchorv : ∃ k,v k=affineHarmonic anchor)
    (hv : ∀ k,WeightedPrimeBlocks.First 1 (v k) 0)
    (hi : AlgebraicIndependent (field seeds)
      (Sum.elim (fun i => rationalLift (affineHarmonic (r i)))
        (fun k => rationalLift (v k)))) :
    AlgebraicIndependent (field seeds)
      (Sum.elim (fun o : Option (Option ι) => rationalLift
        (o.elim (U (anchor-1) 1) (fun o =>
          o.elim HarmonicDigits.a (fun i => U (r i-1) 1))))
        (fun k => rationalLift (v k))) := by
  have ha : WeightedPrimeBlocks.First 1 HarmonicDigits.a 1 :=
    WeightedPrimeBlocks.First.of_full a_first
  have hb (i : ι) : WeightedPrimeBlocks.First 1
      (affineHarmonic (r i)-affineHarmonic anchor) 0 := by
    simpa only [sub_self] using
      (WeightedPrimeBlocks.First.of_full
        (affineHarmonic_first (r i) (by have := hr i; omega))).sub
      (WeightedPrimeBlocks.First.of_full (affineHarmonic_first anchor (by omega)))
  have hone : liftQ (1:ℚ⟦X⟧) ∈ SeedInvariantScalars.coefficientRing v := by
    rw [map_one]
    exact one_mem _
  have hodd := GradedPrimeFlow.affine_replace
    (operation 1 (by decide)) (operation_silent 1 (by decide))
    HarmonicDigits.a 1 (fun i => relative anchor (r i))
    (fun i => affineHarmonic (r i)-affineHarmonic anchor) v ha
    (WeightedPrimeBlocks.First.const (by decide) (one_mem _))
    (fun i => relative_first anchor (r i) hanchor (hr i)) hb hv hone one_ne_zero
    (relative_velocities anchor r v hanchorv hi)
  let z : Option ι ⊕ κ → ℚ⟦X⟧ :=
    Sum.elim (fun o => o.elim HarmonicDigits.a (fun i => relative anchor (r i))) v
  have hz : AlgebraicIndependent (field seeds) (fun i => rationalLift (z i)) := by
    convert hodd using 1
    funext i
    cases i <;> rfl
  have hz0 : ∀ i,WeightedPrimeBlocks.First 2 (z i) 0 := by
    rintro ((_ | i) | k)
    · exact ha.raise (by decide)
    · exact (relative_first anchor (r i) hanchor (hr i)).raise (by decide)
    · exact (hv k).raise (by decide)
  have heven := GradedPrimeFlow.constant_replace
    (operation 2 (by decide)) (operation_silent 2 (by decide))
    (U (anchor-1) 1) (C (amplitude (anchor-1) 1)*F (anchor-1)) z
    (row_first (anchor-1) 1 (by decide))
    (row_velocity_invariant (anchor-1) 1 2 (by decide)) hz0
    (SeedInvariantScalars.seedRing_mem z (row_velocity_mem (anchor-1) 1 (by omega)))
    (row_velocity_ne_zero (anchor-1) 1) hz
  let e : Option (Option ι) ⊕ κ → Option (Option ι ⊕ κ) :=
    Sum.elim (fun o => o.elim none (fun i => some (Sum.inl i)))
      (fun k => some (Sum.inr k))
  have he : Function.Injective e := by
    intro i k hik
    cases i with
    | inl i =>
      cases k with
      | inl k => cases i <;> cases k <;> simp_all [e]
      | inr k => cases i <;> simp_all [e]
    | inr i =>
      cases k with
      | inl k => cases k <;> simp_all [e]
      | inr k => simp_all [e]
  apply independent_of_mem_adjoin (heven.comp e he)
  let original : Option (Option ι) ⊕ κ → L :=
    Sum.elim (fun o => rationalLift (o.elim (U (anchor-1) 1)
      (fun o => o.elim HarmonicDigits.a (fun i => U (r i-1) 1))))
      (fun k => rationalLift (v k))
  let A := Algebra.adjoin (field seeds) (Set.range original)
  have hm (i) : original i ∈ A := Algebra.subset_adjoin (Set.mem_range_self i)
  rintro ((_ | (_ | i)) | k)
  · exact hm (Sum.inl none)
  · exact hm (Sum.inl (some none))
  · change rationalLift (relative anchor (r i)) ∈ A
    rw [relative,map_sub,map_mul,map_pow]
    have hc : rationalLift (C (((r i:ℚ)-anchor)/2)) ∈ A := by
      rw [rationalLift_C]
      exact A.algebraMap_mem (⟨_,SubfieldClass.ratCast_mem (field seeds) _⟩ : field seeds)
    exact A.sub_mem (relative_coordinate_mem A 1 (r i-1) (anchor-1)
      (by have := hr i; omega) (by omega)
      (hm (Sum.inl (some (some i)))) (hm (Sum.inl none)))
      (A.mul_mem hc (A.pow_mem (hm (Sum.inl (some none))) 2))
  · exact hm (Sum.inr k)

end
end BinomialPowerSums.Coincident.GeneralCompanionAnchor.First


-- SOURCE: BinomialPowerSums/GeneralCompanionAnchorPositive.lean

/-! # The initial stage for arbitrary positive prescribed indices -/

namespace BinomialPowerSums.Coincident.GeneralCompanionAnchor

open PowerSeries PrimeJet SharedPrime CompanionJets Companions
open HarmonicDigits HigherIndex WeightedPrimeBlocks FullPrimeBlocks
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

theorem positive_initial {ι : Type*} [Finite ι]
    (anchor : ℕ) (hanchor : 5 ≤ anchor) (r j : ι → ℕ)
    (hr : ∀ i,5 ≤ r i) (hinj : Function.Injective r)
    (hne : ∀ i,r i ≠ anchor) (hj : ∀ i,0 < j i) :
    AlgebraicIndependent (field seeds)
      (fun z => rationalLift (family anchor r j 1 z)) := by
  classical
  let s : Set ι := {i | j i=1}
  let t : Set ι := sᶜ
  let v : t ⊕ Unit → ℚ⟦X⟧ :=
    Sum.elim (fun i => affineHarmonic (r i.val)) (fun _ => affineHarmonic anchor)
  let es : s ⊕ (t ⊕ Unit) ≃ ι ⊕ Unit :=
    (Equiv.sumAssoc s t Unit).symm.trans
      (Equiv.sumCongr (Equiv.Set.sumCompl s) (Equiv.refl Unit))
  let q : ι ⊕ Unit → ι ⊕ Fin 2 := Sum.map id (fun _ => 1)
  have hq : Function.Injective q :=
    Sum.map_injective.mpr ⟨Function.injective_id,fun _ _ _ => Subsingleton.elim _ _⟩
  have hold : AlgebraicIndependent (field seeds)
      (Sum.elim (fun i : s => rationalLift (affineHarmonic (r i.val)))
        (fun z => rationalLift (v z))) := by
    convert ((harmonic_start anchor hanchor r hr hinj hne).comp q hq).comp es es.injective using 1
    funext z
    rcases z with i | (i | u) <;> rfl
  have hv (z : t ⊕ Unit) : WeightedPrimeBlocks.First 1 (v z) 0 := by
    cases z with
    | inl i =>
      exact WeightedPrimeBlocks.First.of_full
        (affineHarmonic_first (r i.val) (by have := hr i.val; omega))
    | inr u =>
      exact WeightedPrimeBlocks.First.of_full
        (affineHarmonic_first anchor (by omega))
  have hnew := First.recover_first anchor hanchor (fun i : s => r i.val)
    (fun i => hr i.val) v ⟨Sum.inr (),rfl⟩ hv hold
  let f : Fin 1 ⊕ ((s ⊕ t) ⊕ Fin 2) → Option (Option s) ⊕ (t ⊕ Unit) :=
    Sum.elim (fun _ => Sum.inl none)
      (Sum.elim (Sum.elim (fun i => Sum.inl (some (some i))) (fun i => Sum.inr (Sum.inl i)))
        (fun q => if q=0 then Sum.inl (some none) else Sum.inr (Sum.inr ())))
  have hf : Function.Injective f := by
    intro x y h
    rcases x with a | ((i | i) | a)
      <;> rcases y with b | ((k | k) | b)
      <;> (try fin_cases a)
      <;> (try fin_cases b)
      <;> simp_all [f]
  let e : Fin 1 ⊕ ((s ⊕ t) ⊕ Fin 2) ≃ Fin 1 ⊕ (ι ⊕ Fin 2) :=
    Equiv.sumCongr (Equiv.refl (Fin 1))
      (Equiv.sumCongr (Equiv.Set.sumCompl s) (Equiv.refl (Fin 2)))
  apply (algebraicIndependent_equiv e).mp
  convert hnew.comp f hf using 1
  funext z
  rcases z with n | ((i | i) | q)
  · fin_cases n
    rfl
  · change rationalLift (stage r j 1 i.val) = rationalLift (U (r i.val-1) 1)
    have hi : j i.val=1 := i.property
    simp only [stage,hi,le_refl,if_true]
  · change rationalLift (stage r j 1 i.val) = rationalLift (affineHarmonic (r i.val))
    have hi : j i.val ≠ 1 := i.property
    have hnot : ¬ j i.val ≤ 1 := by have := hj i.val; omega
    rw [stage,if_neg hnot]
  · fin_cases q <;> rfl

end
end BinomialPowerSums.Coincident.GeneralCompanionAnchor


-- SOURCE: BinomialPowerSums/GeneralCompanionAnchorAllIndices.lean

/-!
# One full ordinary companion block with arbitrary positive background indices

A prescribed ordinary exponent at least five may contribute its entire
positive companion prefix. Arbitrarily many other distinct prescribed
exponents at least five may each contribute one companion at any positive
index, including the first. All these values are jointly algebraically
independent over the field generated by every derivative of the labeled
ordinary and alternating seeds (exponents at least three). The first
stage uses the corrected relative coordinates; the later stages retain
both harmonic references.
-/

namespace BinomialPowerSums.Coincident.GeneralCompanionAnchor.Positive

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

/-- The induction retains all lower anchor rows, every unused velocity,
and both harmonic references. Selected rows are recovered in increasing
order of their individually prescribed indices. -/
theorem finite_stages {ι : Type*} [Finite ι]
    (anchor : ℕ) (hanchor : 5 ≤ anchor) (r j : ι → ℕ)
    (hr : ∀ i,5 ≤ r i) (hinj : Function.Injective r)
    (hne : ∀ i,r i ≠ anchor) (hj : ∀ i,0 < j i) (k : ℕ) :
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
      exact positive_initial anchor hanchor r j hr hinj hne hj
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
each at its own independently prescribed positive index. -/
theorem finite_block_and_variable_indices {ι : Type*} [Finite ι]
    (anchor : ℕ) (hanchor : 5 ≤ anchor) (n : ℕ) (r j : ι → ℕ)
    (hr : ∀ i,5 ≤ r i) (hinj : Function.Injective r)
    (hne : ∀ i,r i ≠ anchor) (hj : ∀ i,0 < j i) :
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
    (hne : ∀ i,r i ≠ anchor) (hj : ∀ i,0 < j i) :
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
    (hne : ∀ i,r i ≠ anchor) (hj : ∀ i,0 < j i) :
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
end BinomialPowerSums.Coincident.GeneralCompanionAnchor.Positive


-- SOURCE: BinomialPowerSums/GeneralCompanionAnchorInfinite.lean

/-!
# Every positive companion of one anchor, with an arbitrary distinct-exponent family

Finite character upgrades the proved finite prefixes to the entire
positive companion family at the anchor exponent. The other exponents
may be indexed by any type and each has its own positive companion
index. Independence holds over the field of all derivatives of the
labeled seeds (ordinary and alternating exponents at least three), and
jointly with all of their values over `C(z)`.
-/

namespace BinomialPowerSums.Coincident.GeneralCompanionAnchor.Positive

open PrimeJet CompanionJets Companions
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- Finite prefixes on the natural-number side and finite restrictions
on the other side suffice for the full sum-indexed family. -/
private theorem independent_sum_nat_of_finite_prefix
    {K E ι : Type*} [Field K] [Field E] [Algebra K E]
    (u : ℕ → E) (v : ι → E)
    (h : ∀ (N : ℕ) (t : Set ι), t.Finite →
      AlgebraicIndependent K
        (Sum.elim (fun q : Fin N => u q.val) (fun i : t => v i.val))) :
    AlgebraicIndependent K (Sum.elim u v) := by
  classical
  apply algebraicIndependent_of_finite_type
  intro s hs
  let t : Set ι := Sum.inr ⁻¹' s
  have ht : t.Finite := hs.preimage Sum.inr_injective.injOn
  let bound : ℕ ⊕ ι → ℕ := Sum.elim Nat.succ (fun _ => 0)
  let N := hs.toFinset.sup bound
  have hN (n : ℕ) (hn : Sum.inl n ∈ s) : n < N := by
    have hb : n+1 ≤ N := Finset.le_sup (f := bound) (hs.mem_toFinset.mpr hn)
    exact lt_of_lt_of_le (Nat.lt_succ_self n) hb
  let e : s → Fin N ⊕ t := fun z => match z with
    | ⟨Sum.inl n,hn⟩ => Sum.inl ⟨n,hN n hn⟩
    | ⟨Sum.inr i,hi⟩ => Sum.inr ⟨i,hi⟩
  have heval (z : s) :
      Sum.map (fun q : Fin N => q.val) (fun i : t => i.val) (e z) = z.val := by
    rcases z with ⟨n | i,hz⟩ <;> rfl
  have he : Function.Injective e := by
    intro x y hxy
    apply Subtype.ext
    rw [← heval x,← heval y,hxy]
  convert (h N t ht).comp e he using 1
  funext z
  rcases z with ⟨n | i,hz⟩ <;> rfl

/-- All positive companions at the anchor and one individually chosen
positive companion at each of any family of other distinct exponents. -/
theorem all_indices_and_variable_indices {ι : Type*}
    (anchor : ℕ) (hanchor : 5 ≤ anchor) (r j : ι → ℕ)
    (hr : ∀ i,5 ≤ r i) (hinj : Function.Injective r)
    (hne : ∀ i,r i ≠ anchor) (hj : ∀ i,0 < j i) :
    AlgebraicIndependent (field seeds)
      (Sum.elim (fun n : ℕ => series (ordinaryCompanion anchor (n+1)))
        (fun i => series (ordinaryCompanion (r i) (j i)))) := by
  apply independent_sum_nat_of_finite_prefix
  intro N t ht
  let := ht.fintype
  exact finite_actual_block anchor hanchor N
    (fun i : t => r i.val) (fun i : t => j i.val)
    (fun i => hr i.val) (hinj.comp Subtype.val_injective)
    (fun i => hne i.val) (fun i => hj i.val)

local instance infiniteSeedBaseAlgebra : Algebra (RatFunc ℂ) (field seeds) :=
  (field seeds).toSubalgebra.algebra

local instance infiniteSeedBaseTower :
    IsScalarTower (RatFunc ℂ) (field seeds) (LaurentSeries ℂ) :=
  .of_algebraMap_eq (R := RatFunc ℂ) (S := field seeds) (A := LaurentSeries ℂ) fun _ => rfl

/-- The entire anchor family and arbitrary background family coexist
with all labeled ordinary and alternating seed values over the original
base. The labels have exponents at least three. -/
theorem all_indices_and_variable_indices_and_all_seeds {ι : Type*}
    (anchor : ℕ) (hanchor : 5 ≤ anchor) (r j : ι → ℕ)
    (hr : ∀ i,5 ≤ r i) (hinj : Function.Injective r)
    (hne : ∀ i,r i ≠ anchor) (hj : ∀ i,0 < j i) :
    AlgebraicIndependent (RatFunc ℂ)
      (Sum.elim (Sum.elim
        (fun n : ℕ => series (ordinaryCompanion anchor (n+1)))
        (fun i => series (ordinaryCompanion (r i) (j i))))
        (fun f : Label => series (f.companion f.seedIndex))) := by
  apply LucasRelations.seeds_independent.sumElim_of_tower (S := field seeds) _
    (all_indices_and_variable_indices anchor hanchor r j hr hinj hne hj)
  rintro _ ⟨f,rfl⟩
  refine ⟨⟨_,IntermediateField.subset_adjoin _ _ ?_⟩,rfl⟩
  exact ⟨f,f.seedIndex,rfl,0,rfl⟩

end
end BinomialPowerSums.Coincident.GeneralCompanionAnchor.Positive
