import BinomialPowerSums.CoincidentHigherRecovery
import BinomialPowerSums.CoincidentSelectedInfinite

/-! # Unbounded coincident multiplicity at every prescribed positive index

At each fixed positive companion index, a strictly increasing sequence of
actual ordinary exponents is selected. Every selected companion is inside
its recurrence range. The family is independent over all seed derivatives,
and it coexists with all seeds and the established mixed higher-index towers.

The exponents are selected by the proved infinite-rank argument. They are
not an arbitrary prescribed sequence. The statements below concern each
fixed repeated index separately.
-/
namespace BinomialPowerSums.Coincident.EveryIndex
open PowerSeries Companions CompanionJets PrimeJet SharedPrime HarmonicDigits
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section

private theorem selected_lower_bound (i : ℕ) : i+5 ≤ SelectedInfinite.exponents i := by
  induction i with
  | zero => simpa using SelectedInfinite.exponents_ge_five 0
  | succ i ih =>
    have h := SelectedInfinite.exponents_strictMono (Nat.lt_succ_self i)
    simp only [Nat.succ_eq_add_one] at h ⊢
    omega

/-- Take a tail long enough to place every selected companion inside
its ordinary recurrence range. -/
def exponents (j i : ℕ) : ℕ := SelectedInfinite.exponents (i+2*j)

theorem exponents_strictMono (j : ℕ) : StrictMono (exponents j) := by
  intro a b hab
  exact SelectedInfinite.exponents_strictMono (Nat.add_lt_add_right hab _)

theorem exponents_bound (j i : ℕ) : i+2*j+5 ≤ exponents j i :=
  selected_lower_bound (i+2*j)

theorem exponents_ge_five (j i : ℕ) : 5 ≤ exponents j i :=
  (by omega : 5 ≤ i+2*j+5).trans (exponents_bound j i)

/-- Exact recurrence-range inequality for every selected companion. -/
theorem in_recurrence_range (j i : ℕ) : j < (exponents j i+1)/2 := by
  have h := exponents_bound j i
  omega

theorem invariant_independent (j : ℕ) :
    LinearIndependent ℚ (fun i ↦ affineHarmonic (exponents j i)) :=
  SelectedInfinite.invariant_independent.comp (fun i ↦ i+2*j)
    (fun _ _ h ↦ Nat.add_right_cancel h)

def ordinaryRows (j : ℕ) (i : ℕ) : LaurentSeries ℂ :=
  series (ordinaryCompanion (exponents j i) j)

/-- Every positive companion index admits infinitely many coincident
ordinary rows, independent over all derivatives of all seeds of both families. -/
theorem ordinary_over_all_seed_derivatives (j : ℕ) (hj : 0 < j) :
    AlgebraicIndependent (field seeds) (ordinaryRows j) := by
  by_cases hj1 : j=1
  · subst j
    exact first_companions_of_linearIndependent (exponents 1)
      (exponents_ge_five 1) (invariant_independent 1)
  · exact HigherIndex.companions_of_linearIndependent j (by omega)
      (exponents j) (exponents_ge_five j) (invariant_independent j)

/-- An arbitrary requested finite multiplicity, at an arbitrary positive
index, with every selected exponent in the canonical recurrence range. -/
theorem arbitrarily_many_at_every_positive_index (j N : ℕ) (hj : 0 < j) :
    ∃ e : Fin N → ℕ, Function.Injective e ∧
      (∀ i, 3 ≤ e i ∧ j < (e i+1)/2) ∧
      AlgebraicIndependent (field seeds)
        (fun i ↦ series (ordinaryCompanion (e i) j)) := by
  refine ⟨fun i ↦ exponents j i.val,(exponents_strictMono j).injective.comp Fin.val_injective,
    fun i ↦ ⟨(by decide : 3 ≤ 5).trans (exponents_ge_five j i.val),
      in_recurrence_range j i.val⟩,?_⟩
  exact (ordinary_over_all_seed_derivatives j hj).comp
    (fun i : Fin N ↦ i.val) Fin.val_injective

/-- The infinitely repeated index together with every seed value. -/
def initial (j : ℕ) : ℕ ⊕ Label → LaurentSeries ℂ :=
  Sum.elim (ordinaryRows j) (fun f ↦ series (f.companion f.seedIndex))

theorem all_seeds_independent (j : ℕ) (hj : 0 < j) :
    AlgebraicIndependent (RatFunc ℂ) (initial j) := by
  apply LucasRelations.seeds_independent.sumElim_of_tower
    (S := field seeds) _ (ordinary_over_all_seed_derivatives j hj)
  rintro _ ⟨f,rfl⟩
  refine ⟨⟨_,IntermediateField.subset_adjoin _ _ ?_⟩,rfl⟩
  exact ⟨f,f.seedIndex,rfl,0,rfl⟩

private theorem ordinary_lower (j i : ℕ) : ordinaryRows j i ∈ seeds ∪ lower (j+1) := by
  have he : exponents j i-1+1=exponents j i := Nat.sub_add_cancel
    ((by decide : 1 ≤ 5).trans (exponents_ge_five j i))
  refine .inr ⟨exponents j i-1,j,0,by omega,?_⟩
  change series (ordinaryCompanion (exponents j i-1+1) j) = ordinaryRows j i
  rw [he]
  rfl

private theorem ordinary_below (j i : ℕ) : ordinaryRows j i ∈ MixedPairs.below 1 := by
  let s := exponents j i-3
  have he : s+3=exponents j i := Nat.sub_add_cancel
    ((by decide : 3 ≤ 5).trans (exponents_ge_five j i))
  have hw : j < (s+4)/2 := by
    have h := in_recurrence_range j i
    omega
  let k : Fin (Label.ordinary s).width := ⟨j,hw⟩
  refine .inr ⟨_,k,_,companion_row _ _,
    Prod.Lex.toLex_lt_toLex.mpr (.inl (by decide : 1 < 2)),0,?_⟩
  change series (ordinaryCompanion (s+3) j) = ordinaryRows j i
  rw [he]
  rfl

private theorem initial_lower (j : ℕ) (i : ℕ ⊕ Label) :
    initial j i ∈ seeds ∪ lower (j+1) := by
  cases i with
  | inl i => exact ordinary_lower j i
  | inr f => exact .inl ⟨f,f.seedIndex,rfl,0,rfl⟩

private theorem initial_below (j : ℕ) (i : ℕ ⊕ Label) :
    initial j i ∈ MixedPairs.below 1 := by
  cases i with
  | inl i => exact ordinary_below j i
  | inr f => exact .inl ⟨f,f.seedIndex,rfl,0,rfl⟩

/-- For every fixed positive repeated index j: infinitely many selected
ordinary j-th companions, all seeds, one alternating first companion,
two alternating companions at every index at least two, and two ordinary
companions at every index strictly above j are jointly independent. -/
theorem with_all_seeds_and_mixed_tails (j : ℕ) (hj : 0 < j)
    (a : ℕ) (P Q S T : ℕ → ℕ) (hpq : ∀ i, P i < Q i)
    (hu : ∀ i, i+j+1 < (P i+4)/2)
    (hST : ∀ i, S i < T i) (hw : ∀ i, i+2 < (S i+4)/2) :
    AlgebraicIndependent (RatFunc ℂ) (MixedPairs.combined (initial j) j a P Q S T) :=
  MixedPairs.combine j a P Q S T hpq hu hST hw (all_seeds_independent j hj)
    (initial_lower j) (initial_below j)

end
end BinomialPowerSums.Coincident.EveryIndex
