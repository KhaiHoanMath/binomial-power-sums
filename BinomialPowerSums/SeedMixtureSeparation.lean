import BinomialPowerSums.SeedMixtureSchur

/-!
# Separating arbitrary finite mixtures of recurrence solutions

All exponents at least three and both signs are allowed. If a finite
sum of generating functions belongs to a differential subspace of
ℂ((z)) containing ℂ(z), so does each summand. In particular a family
of sums generates the compositum of the derivative fields of the
projections. No independence of the rows is assumed.
-/

namespace BinomialPowerSums.SeedMixture

open PeriodSubquotient CompanionJets RationalGermDerivativeFields
open scoped RatFunc LaurentSeries Differential
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] FifthComplex.parameter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

local notation "K" => RatFunc ℂ
local notation "L" => LaurentSeries ℂ

variable {ι : Type*}

/-- Separation for distinct labels, modulo any stable rational subspace. -/
theorem separate_subspace (S : Submodule K L) (hS : ComplexSeed.ambient.Stable S)
    (h1 : (1 : L) ∈ S) (f : ι → Label) (hf : Function.Injective f)
    (U : ι → ℕ → ℚ) (hU : ∀ i, (U i : SequenceGerm) ∈ (f i).solutions)
    (s : Finset ι) (hs : (∑ i ∈ s, series (U i)) ∈ S) :
    ∀ i ∈ s, ∀ n, jet (U i) n ∈ S := by
  let φ i := evaluate S (f i) (U i)
  let A i := connection (f i)
  let G := ComplexSeed.ambient.quotient S hS
  have hφ (i) : (A i).Horizontal G (φ i) := evaluate_horizontal S hS h1 _ _ (hU i)
  have hz : ∑ i ∈ s, φ i (vector (f i) 0) = 0 := by
    have he : S.mkQ (∑ i ∈ s, series (U i)) = 0 := (Submodule.Quotient.mk_eq_zero S).mpr hs
    rw [map_sum] at he
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) he
    exact evaluate_all S hS h1 _ _ (hU i) 0
  have ht := separate_evaluations A (fun i => simple (f i))
    (fun _ _ h => inequivalent (hf.ne h)) s (fun i => vector (f i) 0) G φ hφ hz
  intro i hi n
  apply (Submodule.Quotient.mk_eq_zero S).mp
  change S.mkQ (jet (U i) n) = 0
  rw [← evaluate_all S hS h1 _ _ (hU i)]
  induction n with
  | zero => exact ht i hi
  | succ n ih => rw [← step,evaluate_horizontal S hS h1 _ _ (hU i),ih,map_zero]

theorem jet_zero (n : ℕ) : jet (0 : ℕ → ℚ) n = 0 := by
  induction n with
  | zero =>
    have h : PowerSeries.mk (fun _ : ℕ => ((0 : ℚ) : ℂ)) = 0 := by ext; simp
    change HahnSeries.ofPowerSeries ℤ ℂ (PowerSeries.mk (fun _ : ℕ => ((0 : ℚ) : ℂ))) = 0
    rw [h,map_zero]
  | succ n ih => rw [← laurentD_jet,ih,map_zero]

theorem jet_sum (s : Finset ι) (U : ι → ℕ → ℚ) (n : ℕ) :
    jet (∑ i ∈ s, U i) n = ∑ i ∈ s, jet (U i) n := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty,Finset.sum_empty,jet_zero]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi,FifthDerivativeSeparation.jet_sum,ih]

/-- A differential subfield contains a mixed observation if and only
if it contains all derivatives of each of the observed components. -/
theorem separate (E : IntermediateField K L) (hd : ∀ x ∈ E, laurentD x ∈ E)
    (f : ι → Label) (hf : Function.Injective f)
    (U : ι → ℕ → ℚ) (hU : ∀ i, (U i : SequenceGerm) ∈ (f i).solutions)
    (s : Finset ι) :
    series (∑ i ∈ s, U i) ∈ E ↔ ∀ i ∈ s, ∀ n, jet (U i) n ∈ E := by
  change jet _ 0 ∈ E ↔ _
  rw [jet_sum]
  exact ⟨separate_subspace E.toSubalgebra.toSubmodule hd E.one_mem f hf U hU s,
    fun h => E.sum_mem (fun i hi => h i hi 0)⟩

/-- Arbitrary families of observations, each with a finite set of labels
which may vary from one observation to the next. -/
theorem field_of_mixtures {κ : Type*} (s : ι → Finset κ) (f : ι → κ → Label)
    (hf : ∀ i, Function.Injective (f i)) (U : ι → κ → ℕ → ℚ)
    (hU : ∀ i j, (U i j : SequenceGerm) ∈ (f i j).solutions) :
    field (fun i => ∑ j ∈ s i, U i j) =
      field (fun p : Σ i, ↥(s i) => U p.1 p.2.val) := by
  let W (i) := ∑ j ∈ s i, U i j
  let V (p : Σ i, ↥(s i)) := U p.1 p.2.val
  apply le_antisymm
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨⟨i,n⟩,rfl⟩
    change jet (∑ j ∈ s i, U i j) n ∈ field V
    rw [jet_sum]
    exact (field V).sum_mem (fun j hj =>
      IntermediateField.subset_adjoin K _ ⟨(⟨i,⟨j,hj⟩⟩,n),rfl⟩)
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨⟨⟨i,j⟩,n⟩,rfl⟩
    have h : series (W i) ∈ field W :=
      IntermediateField.subset_adjoin K _ ⟨(i,0),rfl⟩
    exact (separate (field W) (FifthDerivativeSeparation.field_stable W)
      (f i) (hf i) (U i) (hU i) (s i)).mp h j.val j.prop n

/-- For a fixed finite set of labels the full derivative field of the
mixtures is the compositum of the individual projected fields. -/
theorem field_eq_iSup {κ : Type*} [Fintype κ]
    (f : κ → Label) (hf : Function.Injective f) (U : κ → ι → ℕ → ℚ)
    (hU : ∀ j i, (U j i : SequenceGerm) ∈ (f j).solutions) :
    field (fun i => ∑ j, U j i) = ⨆ j, field (U j) := by
  let W (i) := ∑ j, U j i
  apply le_antisymm
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨⟨i,n⟩,rfl⟩
    change jet (∑ j, U j i) n ∈ ⨆ j, field (U j)
    rw [jet_sum]
    apply IntermediateField.sum_mem
    intro j _
    exact (le_iSup (fun t => field (U t)) j)
      (show jet (U j i) n ∈ field (U j) from
        IntermediateField.subset_adjoin K _ ⟨(i,n),rfl⟩)
  · apply iSup_le
    intro j
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨⟨i,n⟩,rfl⟩
    have h : series (W i) ∈ field W :=
      IntermediateField.subset_adjoin K _ ⟨(i,0),rfl⟩
    exact (separate (field W) (FifthDerivativeSeparation.field_stable W)
      f hf (fun t => U t i) (fun t => hU t i) Finset.univ).mp h j (Finset.mem_univ _) n

end
end BinomialPowerSums.SeedMixture
