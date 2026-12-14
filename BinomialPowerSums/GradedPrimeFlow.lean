import BinomialPowerSums.SeedInvariantScalars
import Mathlib.Logic.Equiv.Set

/-! # Replacing independent velocities in increasing prime weight

The coordinates may have different weights.  At each weight all
coordinates of that weight are replaced simultaneously, while the
unused independent velocities remain in the coefficient field.
The fixed invariant family may be infinite.
-/

namespace BinomialPowerSums.GradedPrimeFlow
open PowerSeries PrimeJet FullPrimeBlocks PartialPrimeFlow
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false

local notation "L" => LaurentSeries ℂ

/-- Replace one entire group of independent invariant velocities by
their coordinates, retaining every supplied invariant. -/
theorem replace {ι κ : Type*} (D : Operation) (hD : D.Silent seedCoefficientRing)
    (x y : ι → ℚ⟦X⟧) (v : κ → ℚ⟦X⟧)
    (hx : ∀ i,D.graph (x i) (y i)) (hy : ∀ i,D.graph (y i) 0)
    (hv : ∀ i,D.graph (v i) 0)
    (hi : AlgebraicIndependent (field seeds)
      (Sum.elim (fun i ↦ (liftQ (y i) : L)) (fun i ↦ (liftQ (v i) : L)))) :
    AlgebraicIndependent (field seeds)
      (Sum.elim (fun i ↦ (liftQ (x i) : L)) (fun i ↦ (liftQ (v i) : L))) := by
  have hyE := SeedInvariantScalars.independent_of_joint v hi
  have hyP : AlgebraicIndependent (SeedInvariantScalars.coefficientRing v)
      (fun i ↦ liftQ (y i)) := by
    apply AlgebraicIndependent.of_comp
      (IsScalarTower.toAlgHom (SeedInvariantScalars.coefficientRing v) ℂ⟦X⟧ L)
    exact SeedInvariantScalars.independent_over_ring v hyE
  have hxP := D.linear_independent (SeedInvariantScalars.coefficientRing v)
    (SeedInvariantScalars.silent v D hD hv) x y hx hy hyP
  have hxL := hxP.map' (f:=IsScalarTower.toAlgHom
    (SeedInvariantScalars.coefficientRing v) ℂ⟦X⟧ L)
    (IsFractionRing.injective ℂ⟦X⟧ L)
  have hxE := SeedInvariantScalars.independent_over_field v hxL
  have hvE := hi.comp Sum.inr Sum.inr_injective
  have hm : Set.range (fun i ↦ (liftQ (v i) : L)) ⊆
      Set.range (algebraMap (SeedInvariantScalars.extendedField v) L) := by
    rintro _ ⟨i,rfl⟩
    exact ⟨⟨_,SeedInvariantScalars.invariant_field_mem v i⟩,rfl⟩
  exact hvE.sumElim_of_tower (S:=SeedInvariantScalars.extendedField v) hm hxE

/-- Different grades can be processed together.  An operation fixes
every earlier coordinate and every velocity, and sends the coordinates
of its own grade to their independent velocities. -/
theorem graded_with_invariants {ι κ : Type*} [Finite ι]
    (D : ℕ → Operation) (hD : ∀ k,(D k).Silent seedCoefficientRing)
    (w : ι → ℕ) (x y : ι → ℚ⟦X⟧) (v : κ → ℚ⟦X⟧)
    (hx : ∀ i,(D (w i)).graph (x i) (y i))
    (hlower : ∀ k i,w i < k → (D k).graph (x i) 0)
    (hy : ∀ k i,(D k).graph (y i) 0)
    (hv : ∀ k i,(D k).graph (v i) 0)
    (hi : AlgebraicIndependent (field seeds)
      (Sum.elim (fun i ↦ (liftQ (y i) : L)) (fun i ↦ (liftQ (v i) : L)))) :
    AlgebraicIndependent (field seeds)
      (Sum.elim (fun i ↦ (liftQ (x i) : L)) (fun i ↦ (liftQ (v i) : L))) := by
  classical
  let stage : ℕ → ι → ℚ⟦X⟧ := fun k i ↦ if w i < k then x i else y i
  have hstage (k : ℕ) : AlgebraicIndependent (field seeds)
      (Sum.elim (fun i ↦ (liftQ (stage k i) : L)) (fun i ↦ (liftQ (v i) : L))) := by
    induction k with
    | zero => simpa only [stage,Nat.not_lt_zero,if_false] using hi
    | succ k ih =>
      let s : Set ι := {i | w i=k}
      let t : Set ι := sᶜ
      let rest : t ⊕ κ → ℚ⟦X⟧ := Sum.elim (fun i ↦ stage k i.val) v
      let e : s ⊕ (t ⊕ κ) ≃ ι ⊕ κ :=
        (Equiv.sumAssoc s t κ).symm.trans
          (Equiv.sumCongr (Equiv.Set.sumCompl s) (Equiv.refl κ))
      have heOld : (Sum.elim (fun i ↦ (liftQ (stage k i) : L))
          (fun i ↦ (liftQ (v i) : L))) ∘ e =
          Sum.elim (fun i : s ↦ (liftQ (y i.val) : L))
            (fun i ↦ (liftQ (rest i) : L)) := by
        funext z
        rcases z with i|(i|i)
        · change (liftQ (stage k i.val) : L) = liftQ (y i.val)
          have hw : w i.val=k := i.property
          simp only [stage,hw,lt_self_iff_false,if_false]
        · rfl
        · rfl
      have hold : AlgebraicIndependent (field seeds)
          (Sum.elim (fun i : s ↦ (liftQ (y i.val) : L))
            (fun i ↦ (liftQ (rest i) : L))) := by
        rw [← heOld]
        exact ih.comp e e.injective
      have hrest (z : t ⊕ κ) : (D k).graph (rest z) 0 := by
        cases z with
        | inl i =>
          change (D k).graph (stage k i.val) 0
          by_cases hw : w i.val < k
          · simp only [stage,if_pos hw]
            exact hlower k i.val hw
          · simp only [stage,if_neg hw]
            exact hy k i.val
        | inr i => exact hv k i
      have hnew := replace (D k) (hD k) (fun i : s ↦ x i.val)
        (fun i : s ↦ y i.val) rest
        (fun i ↦ by have hw : w i.val=k := i.property; rw [← hw]; exact hx i.val)
        (fun i ↦ hy k i.val) hrest hold
      have heNew : (Sum.elim (fun i ↦ (liftQ (stage (k+1) i) : L))
          (fun i ↦ (liftQ (v i) : L))) ∘ e =
          Sum.elim (fun i : s ↦ (liftQ (x i.val) : L))
            (fun i ↦ (liftQ (rest i) : L)) := by
        funext z
        rcases z with i|(i|i)
        · change (liftQ (stage (k+1) i.val) : L) = liftQ (x i.val)
          have hw : w i.val=k := i.property
          simp only [stage,hw,Nat.lt_succ_self,if_true]
        · change (liftQ (stage (k+1) i.val) : L) = liftQ (stage k i.val)
          have hw : w i.val≠k := i.property
          have he : (w i.val < k+1) ↔ (w i.val < k) := by omega
          simp only [stage,he]
        · rfl
      apply (algebraicIndependent_equiv e).mp
      rw [heNew]
      exact hnew
  let : Fintype ι := Fintype.ofFinite ι
  let N := Finset.univ.sup w+1
  have hN (i : ι) : w i < N := by
    have h := Finset.le_sup (f:=w) (Finset.mem_univ i)
    omega
  have he : (Sum.elim (fun i ↦ (liftQ (stage N i) : L))
      (fun i ↦ (liftQ (v i) : L))) =
      Sum.elim (fun i ↦ (liftQ (x i) : L)) (fun i ↦ (liftQ (v i) : L)) := by
    funext z
    cases z with
    | inl i => simp only [Sum.elim_inl,stage,if_pos (hN i)]
    | inr i => rfl
  rw [← he]
  exact hstage N

/-- The version with no additional fixed invariants. -/
theorem graded {ι : Type*} [Finite ι]
    (D : ℕ → Operation) (hD : ∀ k,(D k).Silent seedCoefficientRing)
    (w : ι → ℕ) (x y : ι → ℚ⟦X⟧)
    (hx : ∀ i,(D (w i)).graph (x i) (y i))
    (hlower : ∀ k i,w i < k → (D k).graph (x i) 0)
    (hy : ∀ k i,(D k).graph (y i) 0)
    (hi : AlgebraicIndependent (field seeds) (fun i ↦ (liftQ (y i) : L))) :
    AlgebraicIndependent (field seeds) (fun i ↦ (liftQ (x i) : L)) := by
  let v : Empty → ℚ⟦X⟧ := fun i ↦ nomatch i
  have hsum : AlgebraicIndependent (field seeds)
      (Sum.elim (fun i ↦ (liftQ (y i) : L)) (fun i ↦ (liftQ (v i) : L))) := by
    have h := hi.comp (Equiv.sumEmpty ι Empty) (Equiv.sumEmpty ι Empty).injective
    convert h using 1
    funext z
    cases z with
    | inl i => rfl
    | inr i => exact isEmptyElim i
  exact (graded_with_invariants D hD w x y v hx hlower hy
    (fun _ i ↦ nomatch i) hsum).comp Sum.inl Sum.inl_injective

end
end BinomialPowerSums.GradedPrimeFlow
