import BinomialPowerSums.OrdinaryPrescribedComplete
import BinomialPowerSums.CoincidentMixedOrdinary

/-!
# Prescribed ordinary companions over arbitrary odd harmonic differences

The signed reference need not have exponent four. Any rationally independent
family with the odd digit law and zero constant coefficient can be retained
while adjoining every prescribed ordinary exponent at a fixed positive
index. This permits relative recovery using a reference chosen from the
actual prescribed signed family.
-/

namespace BinomialPowerSums.Coincident.MixedOddInvariants

open PowerSeries Filter PrimeJet SharedPrime CompanionJets Companions HarmonicDigits
open HigherIndex SeedInvariantScalars
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section
set_option backward.isDefEq.respectTransparency false

local instance seedBaseAlgebra : Algebra (RatFunc ℂ) (field seeds) :=
  (field seeds).toSubalgebra.algebra

local instance seedBaseTower : IsScalarTower (RatFunc ℂ) (field seeds) (LaurentSeries ℂ) :=
  .of_algebraMap_eq (R := RatFunc ℂ) (S := field seeds) (A := LaurentSeries ℂ) fun _ => rfl

variable {ι κ : Type*}

def generators (v : κ → ℚ⟦X⟧) : Set (LaurentSeries ℂ) :=
  seeds ∪ Set.range (fun i => rationalLift (v i))

theorem velocities_over_invariants (r : ι → ℕ) (v : κ → ℚ⟦X⟧)
    (hv : ∀ i, OddDigitLaw.EventualLaw (v i))
    (hr : ∀ i, 5 ≤ r i)
    (hrlin : LinearIndependent ℚ (fun i => affineHarmonic (r i)))
    (hvlin : LinearIndependent ℚ v) :
    AlgebraicIndependent (extendedField v)
      (fun o => rationalLift (velocities r o)) := by
  apply independent_of_joint
  apply MixedDigits.independent_of_linearIndependent (velocities r) v _ hv
    (velocities_linearIndependent r hrlin) hvlin
  rintro (_|i)
  · exact ((normalized_digitLaw 4 (by decide)).sub
      (normalized_digitLaw 3 (by decide))).eventual
  · exact affineHarmonic_law _ (by have := hr i; omega)

theorem silent (v : κ → ℚ⟦X⟧)
    (hv : ∀ i, OddDigitLaw.EventualLaw (v i)) (hzero : ∀ i, coeff 0 (v i)=0)
    (k : ℕ) (hk : 0 < k) :
    (operation k hk).Silent (SeedInvariantScalars.coefficientRing v) := by
  apply SeedInvariantScalars.silent _ _ (operation_silent k hk)
  intro i
  exact CrossConstants.odd_weighted_full_constant (hv i) (hzero i) k hk

theorem coordinates_independent (r : ι → ℕ) (v : κ → ℚ⟦X⟧)
    (hv : ∀ i, OddDigitLaw.EventualLaw (v i)) (hzero : ∀ i, coeff 0 (v i)=0)
    (j : ℕ) (hj : 0 < j) (hr : ∀ i, 5 ≤ r i)
    (hrlin : LinearIndependent ℚ (fun i => affineHarmonic (r i)))
    (hvlin : LinearIndependent ℚ v) :
    AlgebraicIndependent (extendedField v)
      (fun o => rationalLift (coordinates j r o)) := by
  by_cases hj1 : j=1
  · subst j
    let S := SeedInvariantScalars.coefficientRing v
    let D := operation 1 (by decide)
    have hbL : AlgebraicIndependent (extendedField v)
        (fun i => rationalLift (affineHarmonic (r i))) :=
      (velocities_over_invariants r v hv hr hrlin hvlin).comp
        Option.some (Option.some_injective _)
    have hb : AlgebraicIndependent S (fun i => liftQ (affineHarmonic (r i))) := by
      apply AlgebraicIndependent.of_comp
        (IsScalarTower.toAlgHom S ℂ⟦X⟧ (LaurentSeries ℂ))
      exact independent_over_ring v hbL
    have hx : D.graph (coordinate 1 3) a := by
      change WeightedPrimeBlocks.First 1 (coordinate 1 3)
        (HarmonicDigits.normalized 4-HarmonicDigits.normalized 3)
      exact coordinate_first 1 3 (by decide) (by decide)
    have ha : D.graph a 1 := WeightedPrimeBlocks.First.of_full a_first
    have hh : D.graph (C (1/2)) 0 :=
      WeightedPrimeBlocks.First.rational_constant (by decide) _
    have hy (i) : D.graph (affineCoordinate 1 (r i)) (affineHarmonic (r i)) :=
      affineCoordinate_first 1 (r i) (by decide) (hr i)
    have hz (i) : D.graph (affineHarmonic (r i)) 0 :=
      WeightedPrimeBlocks.First.of_full
        (affineHarmonic_first (r i) (by have := hr i; omega))
    have h := D.unit_parabolic_independent S (silent v hv hzero 1 (by decide))
      (coordinate 1 3) a (fun i => affineCoordinate 1 (r i))
      (fun i => affineHarmonic (r i)) hx ha hh hy hz hb
    have hL := h.map'
      (f := IsScalarTower.toAlgHom S ℂ⟦X⟧ (LaurentSeries ℂ))
      (IsFractionRing.injective ℂ⟦X⟧ (LaurentSeries ℂ))
    have hK := independent_over_field v hL
    convert hK using 1
    funext o
    cases o <;> rfl
  · have hj2 : 2 ≤ j := by omega
    let S := SeedInvariantScalars.coefficientRing v
    have hbL := velocities_over_invariants r v hv hr hrlin hvlin
    have hb : AlgebraicIndependent S (fun o => liftQ (velocities r o)) := by
      apply AlgebraicIndependent.of_comp
        (IsScalarTower.toAlgHom S ℂ⟦X⟧ (LaurentSeries ℂ))
      exact independent_over_ring v hbL
    have hx (o) : WeightedPrimeBlocks.First (2*j-1)
        (coordinates j r o) (velocities r o) := by
      rcases o with (_|i)
      · exact coordinate_first j 3 (by omega) (by decide)
      · exact affineCoordinate_first j (r i) (by omega) (hr i)
    have hz (o) : WeightedPrimeBlocks.First (2*j-1) (velocities r o) 0 := by
      rcases o with (_|i)
      · exact reference_invariant j hj2
      · exact harmonic_invariant j (r i) hj2 (by have := hr i; omega)
    have h := (operation (2*j-1) (by omega)).linear_independent
      S (silent v hv hzero (2*j-1) (by omega))
      (coordinates j r) (velocities r) hx hz hb
    have hL := h.map'
      (f := IsScalarTower.toAlgHom S ℂ⟦X⟧ (LaurentSeries ℂ))
      (IsFractionRing.injective ℂ⟦X⟧ (LaurentSeries ℂ))
    exact independent_over_field v hL

theorem coordinates_over_field (r : ι → ℕ) (v : κ → ℚ⟦X⟧)
    (hv : ∀ i, OddDigitLaw.EventualLaw (v i)) (hzero : ∀ i, coeff 0 (v i)=0)
    (j : ℕ) (hj : 0 < j) (hr : ∀ i, 5 ≤ r i)
    (hrlin : LinearIndependent ℚ (fun i => affineHarmonic (r i)))
    (hvlin : LinearIndependent ℚ v) :
    AlgebraicIndependent (field (generators v))
      (fun o => rationalLift (coordinates j r o)) := by
  have h := coordinates_independent r v hv hzero j hj hr hrlin hvlin
  change AlgebraicIndependent ((extendedField v).restrictScalars (RatFunc ℂ))
    (fun o => rationalLift (coordinates j r o)) at h
  rw [union_field] at h
  exact h

theorem generators_supported (v : κ → ℚ⟦X⟧)
    (hv : ∀ i, OddDigitLaw.EventualLaw (v i)) (hzero : ∀ i, coeff 0 (v i)=0)
    (k : ℕ) : ∀ y ∈ generators v, Supported id k y := by
  rintro y (hy | ⟨i,rfl⟩)
  · exact seeds_uniform id k y hy
  · obtain ⟨f,hf,he⟩ := CrossConstants.odd_supported_full (hv i) (hzero i)
    refine ⟨f,?_,he⟩
    intro d
    filter_upwards [hf d] with p h hp hd n hn
    have h' := h hp hd n hn
    unfold allowance at h' ⊢
    split_ifs at h' ⊢ <;> omega

/-- The two auxiliary reference rows and all prescribed ordinary rows
remain independent over an arbitrary independent odd invariant family. -/
theorem original_family_over_invariants (r : ι → ℕ) (v : κ → ℚ⟦X⟧)
    (hv : ∀ i, OddDigitLaw.EventualLaw (v i)) (hzero : ∀ i, coeff 0 (v i)=0)
    (j : ℕ) (hj : 0 < j) (hr : ∀ i, 5 ≤ r i)
    (hrlin : LinearIndependent ℚ (fun i => affineHarmonic (r i)))
    (hvlin : LinearIndependent ℚ v) :
    AlgebraicIndependent (field (generators v)) (originalFamily j r) := by
  classical
  apply algebraicIndependent_of_finite_type
  intro s hs
  let u : Set ι := (fun i => some (some i)) ⁻¹' s
  have hu : u.Finite := Set.Finite.preimage
    (((Option.some_injective _).comp (Option.some_injective _)).injOn) hs
  let : Fintype u := hu.fintype
  let q : s → Option (Option u)
    | ⟨none,_⟩ => none
    | ⟨some none,_⟩ => some none
    | ⟨some (some i),hi⟩ => some (some ⟨i,hi⟩)
  have hq (z : s) : Option.map (Option.map Subtype.val) (q z)=z.val := by
    rcases z with ⟨(_|(_|i)),hz⟩ <;> rfl
  have hiq : Function.Injective q := by
    intro z w he
    apply Subtype.ext
    rw [← hq z,← hq w,he]
  have h := finite_original_independent_over (S := generators v)
    j hj (fun i : u => r i.val) (fun i => hr i.val)
    (IntermediateField.adjoin.mono _ _ _ Set.subset_union_left)
    (generators_supported v hv hzero (2*j-1))
    (coordinates_over_field (fun i : u => r i.val) v hv hzero j hj
      (fun i => hr i.val) (hrlin.comp Subtype.val Subtype.val_injective) hvlin)
  convert h.comp q hiq using 1
  funext z
  rcases z with ⟨(_|(_|i)),hz⟩ <;> rfl

/-- Every admissible ordinary exponent at a fixed positive index can be
retained while adjoining the arbitrary prescribed odd invariants. -/
theorem all_ordinary_over_invariants (v : κ → ℚ⟦X⟧)
    (hv : ∀ i, OddDigitLaw.EventualLaw (v i)) (hzero : ∀ i, coeff 0 (v i)=0)
    (hvlin : LinearIndependent ℚ v) (j : ℕ) (hj : 0 < j) :
    AlgebraicIndependent (field (generators v))
      (fun n : ℕ => series (ordinaryCompanion (n+2*j+1) j)) := by
  by_cases hj1 : j=1
  · subst j
    have h := original_family_over_invariants (fun n : ℕ => n+5) v hv hzero 1
      (by decide) (by intro n; omega)
      (OrdinaryPrescribed.invariant_independent OrdinaryPrescribedComplete.boundary_nonextension)
      hvlin
    have hi := h.comp OrdinaryPrescribed.firstIndex OrdinaryPrescribed.firstIndex_injective
    convert hi using 1
    funext n
    exact (OrdinaryPrescribed.firstIndex_value n).symm
  · have hr (n : ℕ) : 5 ≤ n+2*j+1 := by omega
    have hlin : LinearIndependent ℚ
        (fun n : ℕ => affineHarmonic (n+2*j+1)) :=
      OrdinaryPrescribedComplete.affine_independent.comp
        (fun n => (⟨n+2*j+1,hr n⟩ : {r : ℕ // 5 ≤ r}))
        (by
          intro a b hab
          have he := congrArg Subtype.val hab
          change a+2*j+1=b+2*j+1 at he
          omega)
    apply companions_of_coordinates_over j hj (fun n : ℕ => n+2*j+1) hr
      (IntermediateField.adjoin.mono _ _ _ Set.subset_union_left)
      (generators_supported v hv hzero (2*j-1))
    exact coordinates_over_field _ v hv hzero j hj hr hlin hvlin

open scoped IntermediateField.algebraAdjoinAdjoin in
/-- All prescribed ordinary exponents and all of the independent odd
invariants form one independent family over every seed derivative. -/
theorem all_ordinary_joint_invariants (v : κ → ℚ⟦X⟧)
    (hv : ∀ i, OddDigitLaw.EventualLaw (v i)) (hzero : ∀ i, coeff 0 (v i)=0)
    (hvlin : LinearIndependent ℚ v) (j : ℕ) (hj : 0 < j) :
    AlgebraicIndependent (field seeds)
      (Sum.elim (fun n : ℕ => series (ordinaryCompanion (n+2*j+1) j))
        (fun i => rationalLift (v i))) := by
  have h : AlgebraicIndependent (extendedField v)
      (fun n : ℕ => series (ordinaryCompanion (n+2*j+1) j)) := by
    exact Eq.mpr (congrArg
      (fun F : IntermediateField (RatFunc ℂ) (LaurentSeries ℂ) =>
        AlgebraicIndependent F
          (fun n : ℕ => series (ordinaryCompanion (n+2*j+1) j)))
      (union_field v))
      (all_ordinary_over_invariants v hv hzero hvlin j hj)
  apply AlgebraicIndependent.sumElim_iff.mpr
  refine ⟨OddDigitLaw.independent_of_linearIndependent v hv hvlin,?_⟩
  change AlgebraicIndependent
    (IntermediateField.adjoin (field seeds) (Set.range fun i => rationalLift (v i))) _ at h
  exact h.restrictScalars (IsFractionRing.injective
    (Algebra.adjoin (field seeds) (Set.range fun i => rationalLift (v i)))
    (IntermediateField.adjoin (field seeds) (Set.range fun i => rationalLift (v i))))

end
end BinomialPowerSums.Coincident.MixedOddInvariants
