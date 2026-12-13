import BinomialPowerSums.SignedPrescribedConvexity
import BinomialPowerSums.CoincidentMixedSignedRecovery
import BinomialPowerSums.LucasFamilySeeds

/-! # Prescribed alternating triples and arbitrary reference recovery

The reference exponent in the parabolic first flow may be chosen freely.
The same differences recover the reference and all other rows at every
positive index in the recurrence range, also over an invariant ordinary
coefficient field.  Strict coefficient convexity supplies the hypotheses
for every three prescribed alternating exponents.
-/

namespace BinomialPowerSums.Coincident.SignedPrescribed
open PowerSeries PrimeJet SharedPrime CompanionJets Companions HarmonicDigits SignedHarmonicDigits
open WeightedHalfPrimeBlocks
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency false

local instance seedBaseAlgebra : Algebra (RatFunc ℂ) (field seeds) :=
  (field seeds).toSubalgebra.algebra

local instance seedBaseTower : IsScalarTower (RatFunc ℂ) (field seeds) (LaurentSeries ℂ) :=
  .of_algebraMap_eq (R:=RatFunc ℂ) (S:=field seeds) (A:=LaurentSeries ℂ) fun _ ↦ rfl

/-- The odd harmonic corrections relative to an arbitrary reference. -/
def differences {ι : Type*} (s : ℕ) (t : ι → ℕ) (i : ι) : ℚ⟦X⟧ :=
  halfReduced (t i)-halfReduced s

/-- The reference is indexed by `none`; the prescribed additional
parameters are indexed by `some`. -/
def parameters {ι : Type*} (s : ℕ) (t : ι → ℕ) (o : Option ι) : ℕ := o.elim s t

theorem differences_law {ι : Type*} (s : ℕ) (t : ι → ℕ) (i : ι) :
    OddDigitLaw.EventualLaw (differences s t i) :=
  (half_reduced_law (t i)).sub (half_reduced_law s)

@[simp] theorem differences_zero {ι : Type*} (s : ℕ) (t : ι → ℕ) (i : ι) :
    coeff 0 (differences s t i) = 0 := by
  simp only [differences,map_sub,reduced_constant,sub_self]

theorem differences_first {ι : Type*} (s : ℕ) (t : ι → ℕ) (i : ι) :
    HalfBlocks.First (differences s t i) 0 := by
  have hc := (HalfBlocks.Both.const (HarmonicDigits.C_mem (-1) id 0)).toFirst
  have h := (half_reduced_first (t i)).add (hc.mul (half_reduced_first s))
  simpa only [differences,map_neg,map_one,neg_one_mul,zero_mul,zero_add,
    sub_eq_add_neg,add_neg_cancel] using h

/-- The arbitrary reference survives adjoining any half-prime-supported
coefficient family and all the relative odd differences. -/
theorem reference_transcendental_general {κ ι : Type*} (w : κ → ℚ⟦X⟧)
    (hw : ∀ i, Supported HalfBlocks.m 0 (rationalLift (w i))) (s : ℕ) (t : ι → ℕ) :
    Transcendental (Algebra.adjoin (SeedInvariantScalars.extendedField w)
      (Set.range fun i ↦ rationalLift (differences s t i))) (rationalLift (halfReduced s)) := by
  let S : Set (LaurentSeries ℂ) := seeds ∪ Set.range (fun i ↦ rationalLift (w i))
  let T : Set (LaurentSeries ℂ) := Set.range (fun i ↦ rationalLift (differences s t i))
  have hindex : OddDigitLaw.index 0=HalfBlocks.m := by
    funext p
    simp only [OddDigitLaw.index,zero_mul,zero_add,HalfBlocks.m]
  have hj : Jump HalfBlocks.m 0 (halfReduced s) := by
    have h := (half_reduced_law s).jump 0 (fun _ hi ↦ False.elim (by omega))
      (show coeff 0 (halfReduced s) ≠ 0 by rw [reduced_constant]; norm_num)
    rwa [hindex] at h
  have ht : Filter.Tendsto HalfBlocks.m Filter.atTop Filter.atTop := by
    rw [← hindex]
    exact OddDigitLaw.index_tendsto 0
  have htr : Transcendental (field (S ∪ T)) (rationalLift (halfReduced s)) := by
    apply hj.over_field ht
    rintro z ((hz | ⟨i,rfl⟩) | ⟨i,rfl⟩)
    · exact seeds_uniform _ _ z hz
    · exact hw i
    · have h := (differences_law s t i).supported_before 1 0 (by decide)
        (fun n hn ↦ by
          have he : n=0 := by omega
          rw [he,differences_zero])
      rw [hindex] at h
      exact h
  apply transfer htr
  intro b
  have hmem : ∀ z ∈ Algebra.adjoin (SeedInvariantScalars.extendedField w) T,
      z ∈ field (S ∪ T) := by
    intro z hz
    induction hz using Algebra.adjoin_induction with
    | mem z hz => exact IntermediateField.subset_adjoin _ _ (.inr hz)
    | algebraMap z =>
      have hz : z.val ∈ field S := by
        change z.val ∈ field (seeds ∪ Set.range fun i ↦ (liftQ (w i) : LaurentSeries ℂ))
        rw [← SeedInvariantScalars.union_field]
        exact z.property
      exact (IntermediateField.adjoin.mono _ _ _ Set.subset_union_left) hz
    | add a b _ _ ha hb => exact add_mem ha hb
    | mul a b _ _ ha hb => exact mul_mem ha hb
  exact isAlgebraic_algebraMap (A:=LaurentSeries ℂ)
    (⟨b.val,hmem b.val b.property⟩ : field (S ∪ T))

theorem relative_reduced_family {κ ι : Type*} [Finite ι] (w : κ → ℚ⟦X⟧)
    (hw : ∀ i, Supported HalfBlocks.m 0 (rationalLift (w i))) (s : ℕ) (t : ι → ℕ)
    (hb : AlgebraicIndependent (SeedInvariantScalars.extendedField w)
      (fun i ↦ rationalLift (differences s t i))) :
    AlgebraicIndependent (SeedInvariantScalars.extendedField w)
      (fun o ↦ rationalLift (halfReduced (parameters s t o))) := by
  have h := (hb.option_iff_transcendental (rationalLift (halfReduced s))).mpr
    (reference_transcendental_general w hw s t)
  apply independent_of_mem_adjoin h
  let A := Algebra.adjoin (SeedInvariantScalars.extendedField w)
    (Set.range fun o ↦ rationalLift (halfReduced (parameters s t o)))
  have hm (o : Option ι) : rationalLift (halfReduced (parameters s t o)) ∈ A :=
    Algebra.subset_adjoin (Set.mem_range_self o)
  rintro (_|i)
  · exact hm none
  · change rationalLift (differences s t i) ∈ A
    rw [differences,map_sub]
    exact A.sub_mem (hm (some i)) (hm none)

def firstDifferenceCoordinates {ι : Type*} (s : ℕ) (t : ι → ℕ) : Option ι → ℚ⟦X⟧ :=
  fun o ↦ o.elim (coordinate s 1) (fun i ↦ coordinate (t i) 1-coordinate s 1)

theorem relative_first_coordinates_general {κ ι : Type*} (w : κ → ℚ⟦X⟧)
    (hw : ∀ i, HalfBlocks.First (w i) 0) (s : ℕ) (t : ι → ℕ)
    (hs : 3 ≤ s) (ht : ∀ i,3 ≤ t i)
    (hb : AlgebraicIndependent (SeedInvariantScalars.extendedField w)
      (fun i ↦ rationalLift (differences s t i))) :
    AlgebraicIndependent (SeedInvariantScalars.extendedField w)
      (fun o ↦ rationalLift (firstDifferenceCoordinates s t o)) := by
  have hbP : AlgebraicIndependent (SeedInvariantScalars.coefficientRing w)
      (fun i ↦ liftQ (differences s t i)) := by
    apply AlgebraicIndependent.of_comp
      (IsScalarTower.toAlgHom (SeedInvariantScalars.coefficientRing w) ℂ⟦X⟧ (LaurentSeries ℂ))
    exact SeedInvariantScalars.independent_over_ring w hb
  have hx : First 1 (coordinate s 1) (halfReduced s) :=
    coordinate_first s 1 (by omega) (by decide) (by omega)
  have ha : First 1 (halfReduced s) 2 := by
    have h := First.of_half (half_reduced_first s)
    rw [show (C (2:ℚ) : ℚ⟦X⟧)=2 by norm_cast] at h
    exact h
  have h₁ : First 1 1 0 := by
    simpa using First.rational_constant (by decide : 0 < 1) 1
  have hy (i : ι) : First 1 (coordinate (t i) 1-coordinate s 1) (differences s t i) := by
    exact (coordinate_first (t i) 1 (by have := ht i; omega) (by decide)
      (by have := ht i; omega)).sub hx
  have h := (halfOperation 1 (by decide)).parabolic_independent
    (SeedInvariantScalars.coefficientRing w) (relative_half_silent w hw 1 (by decide))
    (coordinate s 1) (halfReduced s) (fun i ↦ coordinate (t i) 1-coordinate s 1)
    (differences s t) hx ha h₁ hy (fun i ↦ First.of_half (differences_first s t i)) hbP
  have hL := h.map' (f:=IsScalarTower.toAlgHom (SeedInvariantScalars.coefficientRing w)
    ℂ⟦X⟧ (LaurentSeries ℂ)) (IsFractionRing.injective ℂ⟦X⟧ (LaurentSeries ℂ))
  apply SeedInvariantScalars.independent_over_field w
  convert hL using 1
  funext o
  cases o <;> rfl

private theorem relative_first_rows_general {κ ι : Type*} [Finite ι] (w : κ → ℚ⟦X⟧)
    (hw : ∀ i, HalfBlocks.First (w i) 0) (s : ℕ) (t : ι → ℕ)
    (hs : 3 ≤ s) (ht : ∀ i,3 ≤ t i)
    (hb : AlgebraicIndependent (SeedInvariantScalars.extendedField w)
      (fun i ↦ rationalLift (differences s t i))) :
    AlgebraicIndependent (SeedInvariantScalars.extendedField w)
      (fun o ↦ rationalLift (HalfBlocks.row (parameters s t o) 1)) := by
  apply independent_of_mem_adjoin (relative_first_coordinates_general w hw s t hs ht hb)
  let A := Algebra.adjoin (SeedInvariantScalars.extendedField w)
    (Set.range fun o ↦ rationalLift (HalfBlocks.row (parameters s t o) 1))
  have hm (o : Option ι) : rationalLift (HalfBlocks.row (parameters s t o) 1) ∈ A :=
    Algebra.subset_adjoin (Set.mem_range_self o)
  have h₀ : rationalLift (coordinate s 1) ∈ A :=
    coordinate_mem (A.restrictScalars (field seeds)) s 1 (by omega) (by decide) (hm none)
  rintro (_|i)
  · exact h₀
  · change rationalLift (coordinate (t i) 1-coordinate s 1) ∈ A
    rw [map_sub]
    exact A.sub_mem (coordinate_mem (A.restrictScalars (field seeds)) (t i) 1
      (by have := ht i; omega) (by decide) (hm (some i))) h₀

private theorem relative_higher_rows_general {κ ι : Type*} [Finite ι] (w : κ → ℚ⟦X⟧)
    (hw : ∀ i, HalfBlocks.First (w i) 0)
    (hws : ∀ i, Supported HalfBlocks.m 0 (rationalLift (w i)))
    (s : ℕ) (t : ι → ℕ) (j : ℕ) (hj : 2 ≤ j)
    (hs : 2 ≤ s) (ht : ∀ i,2 ≤ t i)
    (hjs : j < (s+1)/2) (hjt : ∀ i,j < (t i+1)/2)
    (hb : AlgebraicIndependent (SeedInvariantScalars.extendedField w)
      (fun i ↦ rationalLift (differences s t i))) :
    AlgebraicIndependent (SeedInvariantScalars.extendedField w)
      (fun o ↦ rationalLift (HalfBlocks.row (parameters s t o) j)) := by
  have hbL := relative_reduced_family w hws s t hb
  have hbP : AlgebraicIndependent (SeedInvariantScalars.coefficientRing w)
      (fun o ↦ liftQ (halfReduced (parameters s t o))) := by
    apply AlgebraicIndependent.of_comp
      (IsScalarTower.toAlgHom (SeedInvariantScalars.coefficientRing w) ℂ⟦X⟧ (LaurentSeries ℂ))
    exact SeedInvariantScalars.independent_over_ring w hbL
  have he (o : Option ι) : 2 ≤ parameters s t o := by
    cases o with
    | none => exact hs
    | some i => exact ht i
  have hwj (o : Option ι) : j < (parameters s t o+1)/2 := by
    cases o with
    | none => exact hjs
    | some i => exact hjt i
  have h := (halfOperation (2*j-1) (by omega)).linear_independent
    (SeedInvariantScalars.coefficientRing w) (relative_half_silent w hw (2*j-1) (by omega))
    (fun o ↦ coordinate (parameters s t o) j) (fun o ↦ halfReduced (parameters s t o))
    (fun o ↦ coordinate_first _ j (by have := he o; omega) (by omega) (hwj o))
    (fun o ↦ reduced_invariant _ j hj) hbP
  have hL := h.map' (f:=IsScalarTower.toAlgHom (SeedInvariantScalars.coefficientRing w)
    ℂ⟦X⟧ (LaurentSeries ℂ)) (IsFractionRing.injective ℂ⟦X⟧ (LaurentSeries ℂ))
  have hAI : AlgebraicIndependent (SeedInvariantScalars.extendedField w)
      (fun o ↦ rationalLift (coordinate (parameters s t o) j)) :=
    SeedInvariantScalars.independent_over_field w hL
  apply independent_of_mem_adjoin hAI
  let A := Algebra.adjoin (SeedInvariantScalars.extendedField w)
    (Set.range fun o ↦ rationalLift (HalfBlocks.row (parameters s t o) j))
  intro o
  have hu : rationalLift (HalfBlocks.row (parameters s t o) j) ∈ A :=
    Algebra.subset_adjoin (Set.mem_range_self o)
  exact coordinate_mem (A.restrictScalars (field seeds)) (parameters s t o) j
    (he o) (by omega) hu

/-- Recover any finite prescribed family, including its arbitrary
reference, from independence of the corresponding odd differences. -/
theorem relative_companions_from_differences {κ ι : Type*} [Finite ι] (w : κ → ℚ⟦X⟧)
    (hw : ∀ i, HalfBlocks.First (w i) 0)
    (hws : ∀ i, Supported HalfBlocks.m 0 (rationalLift (w i)))
    (s : ℕ) (t : ι → ℕ) (j : ℕ) (hj : 0 < j)
    (hs : 2 ≤ s) (ht : ∀ i,2 ≤ t i)
    (hjs : j < (s+1)/2) (hjt : ∀ i,j < (t i+1)/2)
    (hb : AlgebraicIndependent (SeedInvariantScalars.extendedField w)
      (fun i ↦ rationalLift (differences s t i))) :
    AlgebraicIndependent (SeedInvariantScalars.extendedField w)
      (fun o ↦ rationalLift (HalfBlocks.row (parameters s t o) j)) := by
  by_cases hj1 : j=1
  · subst j
    exact relative_first_rows_general w hw s t (by omega)
      (fun i ↦ by have := hjt i; omega) hb
  · exact relative_higher_rows_general w hw hws s t j (by omega) hs ht hjs hjt hb

/-- Every three prescribed alternating companions at a common admissible
positive index are algebraically independent over every derivative of
every ordinary and alternating seed. The exponents are `s+1,t+1,u+1`. -/
theorem triple_companions {s t u j : ℕ} (hs : 3 ≤ s) (hst : s < t) (htu : t < u)
    (hj : 0 < j) (hjs : j < (s+1)/2) :
    AlgebraicIndependent (field seeds)
      ![rationalLift (HalfBlocks.row s j),rationalLift (HalfBlocks.row t j),
        rationalLift (HalfBlocks.row u j)] := by
  let w : Empty → ℚ⟦X⟧ := fun e ↦ nomatch e
  have he : SeedInvariantScalars.extendedField w =
      (⊥ : IntermediateField (field seeds) (LaurentSeries ℂ)) := by
    simp [SeedInvariantScalars.extendedField]
    rintro _ ⟨e,_⟩
    cases e
  let : Algebra.IsAlgebraic (field seeds) (SeedInvariantScalars.extendedField w) := by
    constructor
    intro x
    have hx : (x : LaurentSeries ℂ) ∈ (⊥ : IntermediateField (field seeds) (LaurentSeries ℂ)) := by
      rw [← he]
      exact x.property
    obtain ⟨c,hc⟩ := IntermediateField.mem_bot.mp hx
    have hxeq : algebraMap (field seeds) (SeedInvariantScalars.extendedField w) c=x :=
      Subtype.ext hc
    rw [← hxeq]
    exact isAlgebraic_algebraMap c
  have hl : LinearIndependent ℚ (differences s ![t,u]) := by
    have h := reduced_differences_independent (s:=s) (by omega) hst htu
    convert h using 1
    funext i
    fin_cases i <;> rfl
  have hb := OddDigitLaw.independent_of_linearIndependent _ (differences_law s ![t,u]) hl
  have hbE : AlgebraicIndependent (SeedInvariantScalars.extendedField w)
      (fun i ↦ rationalLift (differences s ![t,u] i)) := hb.extendScalars _
  have h := relative_companions_from_differences w (fun e ↦ nomatch e) (fun e ↦ nomatch e)
    s ![t,u] j hj (by omega) (by intro i; fin_cases i <;> dsimp <;> omega) hjs
    (by intro i; fin_cases i <;> dsimp <;> omega) hbE
  have hK := h.restrictScalars (algebraMap (field seeds) (SeedInvariantScalars.extendedField w)).injective
  convert hK.comp (finSuccEquiv 2) (finSuccEquiv 2).injective using 1
  funext i
  fin_cases i <;> rfl

/-- The same result in actual exponent notation, without parameter shifts. -/
theorem actual_triple_companions {r s t j : ℕ} (hr : 4 ≤ r) (hrs : r < s) (hst : s < t)
    (hj : 0 < j) (hjr : j < r/2) :
    AlgebraicIndependent (field seeds)
      ![series (alternatingCompanion r j),series (alternatingCompanion s j),
        series (alternatingCompanion t j)] := by
  have h := triple_companions (s:=r-1) (t:=s-1) (u:=t-1) (j:=j)
    (by omega) (by omega) (by omega) hj (by simpa only [Nat.sub_add_cancel (by omega : 1 ≤ r)] using hjr)
  simpa only [HalfBlocks.row,rationalLift_apply,lift_mk,
    Nat.sub_add_cancel (by omega : 1 ≤ r),Nat.sub_add_cancel (by omega : 1 ≤ s),
    Nat.sub_add_cancel (by omega : 1 ≤ t)] using h

/-- All seed values can be retained over the original rational-function
field together with the prescribed alternating triple. -/
theorem actual_triple_with_seeds {r s t j : ℕ} (hr : 4 ≤ r) (hrs : r < s) (hst : s < t)
    (hj : 0 < j) (hjr : j < r/2) :
    AlgebraicIndependent (RatFunc ℂ)
      (Sum.elim ![series (alternatingCompanion r j),series (alternatingCompanion s j),
        series (alternatingCompanion t j)]
        (fun f : Label ↦ series (f.companion f.seedIndex))) := by
  apply LucasRelations.seeds_independent.sumElim_of_tower (S:=field seeds) _
    (actual_triple_companions hr hrs hst hj hjr)
  rintro _ ⟨f,rfl⟩
  exact ⟨⟨_,IntermediateField.subset_adjoin _ _ ⟨f,f.seedIndex,rfl,0,rfl⟩⟩,rfl⟩

end
end BinomialPowerSums.Coincident.SignedPrescribed
