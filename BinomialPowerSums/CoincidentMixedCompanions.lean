import BinomialPowerSums.CoincidentMixedOrdinary
import BinomialPowerSums.CoincidentMixedSignedRecovery

/-! # Joint recovery of coincident ordinary and alternating companions

The two positive indices are independent parameters. Ordinary recovery
first preserves the affine odd invariants. The half-prime flow then
recovers the alternating companions over the entire ordinary-row field.
-/
namespace BinomialPowerSums.Coincident.MixedCompanions
open PowerSeries PrimeJet SharedPrime CompanionJets Companions HarmonicDigits
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section

def ordinaryRational {ι : Type*} (r : ι → ℕ) (j : ℕ) (i : ι) : ℚ⟦X⟧ := U (r i-1) j

theorem lift_ordinaryRational {ι : Type*} (r : ι → ℕ) (j : ℕ) (i : ι)
    (hr : 1 ≤ r i) : rationalLift (ordinaryRational r j i) =
      series (ordinaryCompanion (r i) j) := by
  rw [ordinaryRational,rationalLift_apply,U,lift_mk,Nat.sub_add_cancel hr]

theorem lift_signedRow (s j : ℕ) : rationalLift (HalfBlocks.row s j) =
    series (alternatingCompanion (s+1) j) := lift_mk _

/-- Both families may have arbitrary cardinality at independently fixed
positive indices. The explicit rational invariant inputs are discharged
by the actual infinite-rank selection theorems. -/
theorem joint_of_linearIndependent {ι κ : Type*} (r : ι → ℕ) (s : κ → ℕ)
    (j k : ℕ) (hj : 0 < j) (hk : 0 < k) (hr : ∀ i, 5 ≤ r i)
    (hs : ∀ i, 2 ≤ s i) (hks : ∀ i, k < (s i+1)/2)
    (hrlin : LinearIndependent ℚ (fun i ↦ affineHarmonic (r i)))
    (hslin : LinearIndependent ℚ (fun i ↦ SignedHarmonicDigits.halfAffine (s i))) :
    AlgebraicIndependent (field seeds)
      (Sum.elim (fun i ↦ series (ordinaryCompanion (r i) j))
        (fun i ↦ series (alternatingCompanion (s i+1) k))) := by
  have h := MixedOrdinary.companions_joint_invariants r s j hj hr hrlin hslin
  let v := ordinaryRational r j
  have hv (i) : rationalLift (v i)=series (ordinaryCompanion (r i) j) :=
    lift_ordinaryRational r j i (by have := hr i; omega)
  have hswap : AlgebraicIndependent (field seeds)
      (Sum.elim (fun i ↦ rationalLift (SignedHarmonicDigits.halfAffine (s i)))
        (fun i ↦ rationalLift (v i))) := by
    convert h.comp (Equiv.sumComm κ ι) (Equiv.sumComm κ ι).injective using 1
    funext z
    cases z with
    | inl i => rfl
    | inr i => exact hv i
  have hb := SeedInvariantScalars.independent_of_joint v hswap
  have hAlt := SignedHarmonicDigits.relative_companions v
    (fun i ↦ CrossConstants.ordinary_half_constant (r i-1) j)
    (fun i ↦ CrossConstants.ordinary_supported_half (r i-1) j)
    k hk s hs hks hb
  have hOrd : AlgebraicIndependent (field seeds) (fun i ↦ rationalLift (v i)) := by
    convert h.comp Sum.inl Sum.inl_injective using 1
    funext i
    exact hv i
  have hm : Set.range (fun i ↦ rationalLift (v i)) ⊆
      Set.range (algebraMap (SeedInvariantScalars.extendedField v) (LaurentSeries ℂ)) := by
    rintro _ ⟨i,rfl⟩
    exact ⟨⟨_,SeedInvariantScalars.invariant_field_mem v i⟩,rfl⟩
  have hsum := hOrd.sumElim_of_tower (S := SeedInvariantScalars.extendedField v) hm hAlt
  convert hsum.comp (Equiv.sumComm ι κ) (Equiv.sumComm ι κ).injective using 1
  funext z
  cases z with
  | inl i => exact (hv i).symm
  | inr i => exact (lift_signedRow (s i) k).symm

end
end BinomialPowerSums.Coincident.MixedCompanions
