import BinomialPowerSums.OrdinaryVariableStage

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
