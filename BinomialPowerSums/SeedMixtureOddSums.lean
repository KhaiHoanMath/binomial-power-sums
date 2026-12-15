import BinomialPowerSums.SeedMixtureOddRelative
import BinomialPowerSums.SeedMixtureSeparation

/-!
# Consecutive independent derivatives of a single mixed observation

Each seed contributes one derivative to the bound. Every seed in the
simultaneous two-jet family contributes one more. Separation recovers
these coordinates from the sum. A first algebraic relation among the
successive derivatives would bound the transcendence degree too early.
-/

namespace BinomialPowerSums.SeedMixture.OddSeeds

open PrimeJet CompanionJets Set
open scoped PowerSeries LaurentSeries RatFunc Classical
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

local notation "K" => RatFunc ℂ
local notation "L" => LaurentSeries ℂ

local instance : CharZero L := charZero_of_injective_algebraMap (algebraMap ℂ L).injective

private theorem lower {F M : Type} [Field F] [Field M] [Algebra F M] [CharZero M]
    (D : Derivation ℤ M M) (hb : StableBase F D)
    (y : ℕ → M) (hy : ∀ i, D (y i) = y (i+1))
    (hg : IntermediateField.adjoin F (range y) = ⊤) (s : ℕ)
    (hs : (s:Cardinal) ≤ Algebra.trdeg F M) :
    AlgebraicIndependent F (fun i : Fin s => y i.val) := by
  have hind (n : ℕ) (hn : n ≤ s) : AlgebraicIndepOn F y (Iio n) := by
    induction n with
    | zero =>
      rw [show Iio (0 : ℕ) = ∅ by ext; simp]
      exact algebraicIndependent_empty_type_iff.mpr (algebraMap F M).injective
    | succ n ih =>
      rw [show Iio (n+1) = insert n (Iio n) by ext; simp]
      apply (ih (Nat.le_of_succ_le hn)).insert
      intro ha
      have hle := hs.trans (trdeg_le_of_isAlgebraic_jet D hb hy hg ha)
      exact (not_lt_of_ge hle) (Nat.cast_lt.mpr hn)
  exact (hind s le_rfl).comp (fun i : Fin s => (⟨i,i.isLt⟩ : Iio s))
    (fun _ _ h => Fin.ext (congrArg Subtype.val h))

private theorem initial_of_coordinates {ι : Type} [Fintype ι]
    {F M : Type} [Field F] [Field M] [Algebra F M] [CharZero M]
    (D : Derivation ℤ M M) (hK : StableBase F D)
    (y : ℕ → M) (hy : ∀ n, D (y n) = y (n+1))
    (x : ι → M) (hx : AlgebraicIndependent F x)
    (hm : ∀ E : IntermediateField F M, (∀ a ∈ E, D a ∈ E) →
      y 0 ∈ E → ∀ i, x i ∈ E) :
    AlgebraicIndependent F (fun i : Fin (Fintype.card ι) => y i.val) := by
  let E := IntermediateField.adjoin F (range y)
  have hj (i : ℕ) : y i ∈ E := IntermediateField.subset_adjoin _ _ (mem_range_self i)
  have hd : ∀ a ∈ E, D a ∈ E := by
    intro a ha
    refine deriv_adjoin_mem D hK (le_refl E) ?_ ha
    rintro _ ⟨i,rfl⟩
    rw [hy]
    exact hj _
  let d := restrictDerivation D E hd
  let z (i : ℕ) : E := ⟨y i,hj i⟩
  have he : ∀ i, d (z i) = z (i+1) := fun i => Subtype.ext (hy i)
  have hb : StableBase F d := by
    intro a
    obtain ⟨b,h⟩ := hK a
    exact ⟨b,Subtype.ext h⟩
  have hg : IntermediateField.adjoin F (range z) = ⊤ := by
    apply IntermediateField.lift_injective E
    rw [IntermediateField.lift_adjoin,← Set.range_comp,IntermediateField.lift_top]
    rfl
  let w (i : ι) : E := ⟨x i,hm E hd (hj 0) i⟩
  have hi : AlgebraicIndependent F w := AlgebraicIndependent.of_comp E.val hx
  have hl := lower d hb z he hg (Fintype.card ι) (by simpa using hi.cardinalMk_le_trdeg)
  exact hl.map' (f := E.val) E.val.injective

def observation (s : Finset Label) : ℕ → ℚ := ∑ f ∈ s, f.companion f.seedIndex

/-- For any finite mixture of distinct seeds, the first |s|+|t|
derivatives of the sum are independent if t lists indices of the
two-jet family occurring among the summands. -/
theorem independent_sum (s : Finset Label) (t : Finset ℕ) (ht : ∀ i ∈ t, labels i ∈ s) :
    AlgebraicIndependent K (fun i : Fin (s.card + t.card) =>
      jet (observation s) i.val) := by
  let e : ↥s ⊕ ↥t → ℕ ⊕ Label := Sum.elim (fun f => .inr f.val) (fun i => .inl i.val)
  have he : Function.Injective e := by
    rintro (a|a) (b|b) <;> simp [e]
  have hc : Fintype.card (↥s ⊕ ↥t) = s.card + t.card := by simp
  rw [← hc]
  refine initial_of_coordinates laurentD stable_ratfunc (jet (observation s))
    (laurentD_jet _) _ (all_seeds.comp e he) ?_
  intro E hd hu i
  have hm := (separate E hd id Function.injective_id
    (fun f => f.companion f.seedIndex) (fun f => f.companion_mem _) s).mp hu
  cases i with
  | inl f => exact hm f.val f.prop 0
  | inr a => exact hm (labels a.val) (ht _ a.prop) 1

/-- In particular, adding N distinct seeds of the two-jet family
gives at least 2N consecutive independent jets of the single sum. -/
theorem two_per_seed (t : Finset ℕ) :
    AlgebraicIndependent K (fun i : Fin (2*t.card) =>
      jet (observation (t.image labels)) i.val) := by
  have h := independent_sum (t.image labels) t
    (fun i hi => Finset.mem_image.mpr ⟨i,hi,rfl⟩)
  rw [Finset.card_image_of_injective _ labels_injective,← two_mul] at h
  exact h

end
end BinomialPowerSums.SeedMixture.OddSeeds
