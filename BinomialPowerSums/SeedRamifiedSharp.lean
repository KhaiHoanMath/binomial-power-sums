import BinomialPowerSums.SeedRamifiedKernels
import BinomialPowerSums.SeedGaloisSolutions
import BinomialPowerSums.GeometricObstructionTransfer

/-! # Exact residue bounds at zero for all least seed equations

The two explicit restored solution families give upper bounds after
the identity and quadratic covers respectively. Descent and the
length-`r−1` logarithmic obstruction force equality both for ramified
nilpotent frames and for rational residue bounds.
-/

namespace BinomialPowerSums.GeometricObstruction.Ramified

open QuarticJet QuarticJet.Frobenius PrimeJet CompanionJets PeriodSubquotient RelativePeriodAlgebra
open scoped Differential PowerSeries LaurentSeries RatFunc Polynomial
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] rationalParameter baseAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000
local notation "QK" => RatFunc ℚ
local notation "z" => (RatFunc.X : QK)
local instance : Differential L := ⟨laurentD⟩
local instance : CharZero L := charZero_of_injective_algebraMap (algebraMap ℂ L).injective

open PrincipalAnnihilator DifferentialBound SeedSharp
variable {r n : ℕ}

theorem ordinary_fixed_frame (hr : 2 ≤ r)
    (hμ : IsLeast {j | HasRationalOrderAtMost j (primary r)} n)
    {R : Fin (n+1) → QK} (hR : RationalOperatorAnnihilates R (primary r))
    (hl : R (Fin.last n) ≠ 0) :
    HasFrameAt (by decide : 0 < 1) (scalarOperatorConnection (differentialCoefficients R)) (r-1) := by
  apply ordinary_frame_of_kernel hr hμ hR hl
  exact SeedGalois.ordinary_equation r hr (fun i => ofRational (R i))
    (rational_to_complex (a := fun m => (ordinary r m : ℚ))
      (fun m => by simp [ComplexSeed.ordinarySeries]) hR)

/-- The ordinary least operator has a logarithmic frame of exact index `r-1`.
This index is also the least zero multiplicity of a rational residue bound. -/
theorem ordinary_least_index (hr : 2 ≤ r)
    (hμ : IsLeast {j | HasRationalOrderAtMost j (primary r)} n)
    {R : Fin (n+1) → QK} (hR : RationalOperatorAnnihilates R (primary r))
    (hl : R (Fin.last n) ≠ 0) :
    IsLeast {k | HasFrame (scalarOperatorConnection (differentialCoefficients R)) k} (r-1) ∧
    IsLeast {k | ResidueBound (scalarOperatorConnection (differentialCoefficients R)) k} (r-1) := by
  have hf := (ordinary_fixed_frame hr hμ hR hl).hasFrame
  have lower (k) (hk : ResidueBound (scalarOperatorConnection (differentialCoefficients R)) k) :
      r-1 ≤ k := ordinary_residue_lower_bound hr hk hR (.refl _)
  exact ⟨⟨hf,fun k h => lower k (HasFrame.residueBound h)⟩,hf.residueBound,lower⟩

theorem alternating_fixed_frame (hr : 2 ≤ r)
    (hμ : IsLeast {j | HasRationalOrderAtMost j (signedPrimary r)} n)
    {R : Fin (n+1) → QK} (hR : RationalOperatorAnnihilates R (signedPrimary r))
    (hl : R (Fin.last n) ≠ 0) :
    HasFrameAt (by decide : 0 < 2) (scalarOperatorConnection (differentialCoefficients R)) (r-1) := by
  apply alternating_frame_of_kernel hr hμ hR hl
  exact SeedGalois.alternating_equation r hr (fun i => ofRational (R i))
    (rational_to_complex (a := fun m => (alternating r m : ℚ))
      (fun m => by simp [ComplexSeed.alternatingSeries]) hR)

/-- The alternating least operator has a logarithmic frame of exact index `r-1`.
This index is also the least zero multiplicity of a rational residue bound. -/
theorem alternating_least_index (hr : 2 ≤ r)
    (hμ : IsLeast {j | HasRationalOrderAtMost j (signedPrimary r)} n)
    {R : Fin (n+1) → QK} (hR : RationalOperatorAnnihilates R (signedPrimary r))
    (hl : R (Fin.last n) ≠ 0) :
    IsLeast {k | HasFrame (scalarOperatorConnection (differentialCoefficients R)) k} (r-1) ∧
    IsLeast {k | ResidueBound (scalarOperatorConnection (differentialCoefficients R)) k} (r-1) := by
  have hf := (alternating_fixed_frame hr hμ hR hl).hasFrame
  have lower (k) (hk : ResidueBound (scalarOperatorConnection (differentialCoefficients R)) k) :
      r-1 ≤ k := alternating_residue_lower_bound hr hk hR (.refl _)
  exact ⟨⟨hf,fun k h => lower k (HasFrame.residueBound h)⟩,hf.residueBound,lower⟩

end
end BinomialPowerSums.GeometricObstruction.Ramified
