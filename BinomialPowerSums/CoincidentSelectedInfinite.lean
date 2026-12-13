import BinomialPowerSums.CoincidentHarmonicRank
import BinomialPowerSums.CoincidentFamilyRecovery
import BinomialPowerSums.MixedPairs
import Mathlib.Order.Filter.AtTopBot.Finite
import Mathlib.Order.Filter.Cofinite

/-! # Infinitely many actual companions at one coincident index

The growth of the actual harmonic corrections supplies an infinite
independent selection of ordinary exponents. The prime digit theorem,
parabolic flow, and recovery of the original rows discharge all arithmetic
and independence hypotheses. The selection coexists with both reference
exponents, all seeds, and the established mixed higher-index towers.

The selection is existential: this theorem does not assert independence
for every prescribed infinite set of exponents.
-/
namespace BinomialPowerSums.Coincident.SelectedInfinite
open PowerSeries Filter Companions CompanionJets PrimeJet SharedPrime HarmonicDigits
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section

private theorem exists_selection :
    ∃ e : ℕ → ℕ, StrictMono e ∧ (∀ i, 5 ≤ e i) ∧
      LinearIndependent ℚ (fun i ↦ affineHarmonic (e i)) := by
  obtain ⟨e,he,hr,hlin⟩ := HarmonicRank.exists_independent_affine
  obtain ⟨φ,hφ,hm⟩ := strictMono_subseq_of_tendsto_atTop he.nat_tendsto_atTop
  refine ⟨e ∘ φ,hm,fun i ↦ hr (φ i),?_⟩
  exact hlin.comp φ hφ.injective

/-- A strictly increasing selection of actual exponents at least five. -/
def exponents : ℕ → ℕ := exists_selection.choose

theorem exponents_strictMono : StrictMono exponents := exists_selection.choose_spec.1

theorem exponents_ge_five (i : ℕ) : 5 ≤ exponents i := exists_selection.choose_spec.2.1 i

theorem invariant_independent :
    LinearIndependent ℚ (fun i ↦ affineHarmonic (exponents i)) :=
  exists_selection.choose_spec.2.2

/-- Cubic and quartic first companions, and infinitely many further
ordinary first companions, all at the same companion index one. -/
def ordinaryRows : Option (Option ℕ) → LaurentSeries ℂ := firstCompanionFamily exponents

/-- Infinitely many coincident ordinary first companions are independent
over the field of every derivative of every seed in both families. -/
theorem ordinary_over_all_seed_derivatives :
    AlgebraicIndependent (field seeds) ordinaryRows :=
  full_first_family_of_linearIndependent exponents exponents_ge_five invariant_independent

theorem selected_over_all_seed_derivatives :
    AlgebraicIndependent (field seeds)
      (fun i ↦ series (ordinaryCompanion (exponents i) 1)) :=
  first_companions_of_linearIndependent exponents exponents_ge_five invariant_independent

/-- A uniform finite formulation: the number of coincident ordinary
companions has no upper bound. The exponents are actual distinct integers. -/
theorem arbitrarily_many_coincident_first (N : ℕ) :
    ∃ e : Fin N → ℕ, Function.Injective e ∧ (∀ i, 5 ≤ e i) ∧
      AlgebraicIndependent (field seeds)
        (fun i ↦ series (ordinaryCompanion (e i) 1)) := by
  refine ⟨fun i ↦ exponents i.val,exponents_strictMono.injective.comp Fin.val_injective,
    fun i ↦ exponents_ge_five i.val,?_⟩
  exact selected_over_all_seed_derivatives.comp (fun i : Fin N ↦ i.val) Fin.val_injective

/-- The selected ordinary family together with every seed value. -/
def initial : Option (Option ℕ) ⊕ Label → LaurentSeries ℂ :=
  Sum.elim ordinaryRows (fun f ↦ series (f.companion f.seedIndex))

/-- The infinitely repeated first index is compatible with all seeds
simultaneously; the scalar field here is only `ℂ(z)`. -/
theorem all_seeds_independent : AlgebraicIndependent (RatFunc ℂ) initial := by
  apply LucasRelations.seeds_independent.sumElim_of_tower
    (S := field seeds) _ ordinary_over_all_seed_derivatives
  rintro _ ⟨f,rfl⟩
  refine ⟨⟨_,IntermediateField.subset_adjoin _ _ ?_⟩,rfl⟩
  exact ⟨f,f.seedIndex,rfl,0,rfl⟩

private def exponentAt : Option (Option ℕ) → ℕ :=
  fun o ↦ o.elim 3 (fun o ↦ o.elim 4 exponents)

private theorem exponentAt_ge_three (o : Option (Option ℕ)) : 3 ≤ exponentAt o := by
  rcases o with (_|(_|i))
  · decide
  · decide
  · exact (by decide : 3 ≤ 5).trans (exponents_ge_five i)

private theorem ordinaryRows_eq (o : Option (Option ℕ)) :
    ordinaryRows o = series (ordinaryCompanion (exponentAt o) 1) := by
  rcases o with (_|(_|i))
  · exact lift_mk _
  · exact lift_mk _
  · change (liftQ (mk (ordinaryCompanion (exponents i-1+1) 1)) : LaurentSeries ℂ) = _
    rw [lift_mk,Nat.sub_add_cancel (by have := exponents_ge_five i; omega : 1 ≤ exponents i)]
    rfl

private theorem first_lower (r : ℕ) (hr : 3 ≤ r) :
    series (ordinaryCompanion r 1) ∈ seeds ∪ lower 2 := by
  obtain ⟨s,rfl⟩ : ∃ s, r=s+3 := ⟨r-3,by omega⟩
  exact .inr ⟨s+2,1,0,by decide,rfl⟩

private theorem first_below (r : ℕ) (hr : 3 ≤ r) :
    series (ordinaryCompanion r 1) ∈ MixedPairs.below 1 := by
  obtain ⟨s,rfl⟩ : ∃ s, r=s+3 := ⟨r-3,by omega⟩
  let k : Fin (Label.ordinary s).width := ⟨1,by simp only [Label.width]; omega⟩
  exact .inr ⟨_,k,_,companion_row _ _,
    Prod.Lex.toLex_lt_toLex.mpr (.inl (by decide : 1 < 2)),0,rfl⟩

private theorem initial_lower (i : Option (Option ℕ) ⊕ Label) :
    initial i ∈ seeds ∪ lower 2 := by
  cases i with
  | inl i =>
    change ordinaryRows i ∈ _
    rw [ordinaryRows_eq]
    exact first_lower _ (exponentAt_ge_three i)
  | inr f => exact .inl ⟨f,f.seedIndex,rfl,0,rfl⟩

private theorem initial_below (i : Option (Option ℕ) ⊕ Label) :
    initial i ∈ MixedPairs.below 1 := by
  cases i with
  | inl i =>
    change ordinaryRows i ∈ _
    rw [ordinaryRows_eq]
    exact first_below _ (exponentAt_ge_three i)
  | inr f => exact .inl ⟨f,f.seedIndex,rfl,0,rfl⟩

/-- An actual infinite mixed arrangement: infinitely many ordinary first
companions, one alternating first companion, all seeds of both families,
and two ordinary plus two alternating companions at every index at least two. -/
theorem with_all_seeds_and_mixed_tails (a : ℕ) (P Q S T : ℕ → ℕ)
    (hpq : ∀ i, P i < Q i) (hu : ∀ i, i+2 < (P i+4)/2)
    (hST : ∀ i, S i < T i) (hw : ∀ i, i+2 < (S i+4)/2) :
    AlgebraicIndependent (RatFunc ℂ) (MixedPairs.combined initial 1 a P Q S T) := by
  apply MixedPairs.combine 1 a P Q S T hpq (by simpa [Nat.add_assoc] using hu) hST hw
    all_seeds_independent initial_lower initial_below

end
end BinomialPowerSums.Coincident.SelectedInfinite
