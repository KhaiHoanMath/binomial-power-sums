import BinomialPowerSums.SignedFreedomTowerRetained
import BinomialPowerSums.SignedFreedomLogLaw
import BinomialPowerSums.SignedFreedomLogRank

/-!
# The logarithmic correction of all first signed rows

Use the logarithmic velocity at exponent four as a moving reference
`x`, with nonzero constant derivative 26. Subtract a rational multiple
of `x²` from each scaled first-row difference. Its new velocity is an
invariant linear combination of the logarithmic velocities. These
combinations are independent together with all odd differences.
-/

namespace BinomialPowerSums.SignedFreedom

open PowerSeries Filter PrimeJet SharedPrime CompanionJets Coincident
open HarmonicDigits SignedHarmonicDigits WeightedPrimeBlocks
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

local notation "E" => field seeds
local notation "L" => LaurentSeries ℂ

variable {ι κ ν : Type*}

namespace Digits

theorem log_normalized_law (s : ℕ) : Law (logNormalized s) := by
  filter_upwards [eventually_gt_atTop 2] with p h hp n hn
  exact log_normalized_lucas s p n hp (hp.odd_of_ne_two h.ne') hn

theorem log_normalized_first (s : ℕ) :
    FullPrimeBlocks.First (logNormalized s) (C (coeff 1 (logNormalized s))) :=
  (log_normalized_law s).first

end Digits

open Digits

/-- Independent logarithmic and odd harmonic quotient families may be
chosen at unrelated exponent sets. -/
theorem joint_logarithmic (e : ι → ℕ) (he : ∀ i,3 ≤ e i) (hi : Function.Injective e)
    (s : κ → ℕ) (hs : ∀ i,3 ≤ s i) (hsi : Function.Injective s) :
    AlgebraicIndependent E
      (Sum.elim (fun i => rationalLift (halfReduced (e i)))
        (fun i => rationalLift (logNormalized (s i)))) :=
  joint_velocities e he hi _ (log_normalized_independent s hs hsi)
    (fun i => log_normalized_law (s i))

namespace LogReference

def ratio (s : ℕ) := coeff 1 (logNormalized s) / 26

def velocity (s : ℕ) := logNormalized s - C (ratio s) * logNormalized 3

def moved (s : ℕ) := C (-1/2:ℚ) * (corrected s - corrected 3) -
  C ((ratio s - 1)/52) * logNormalized 3 ^ 2

theorem coeff_one_ref : coeff 1 (logNormalized 3) = 26 := by
  norm_num [log_normalized_one]

theorem velocity_zero (s : ℕ) : coeff 1 (velocity s) = 0 := by
  rw [velocity,map_sub,coeff_C_mul,coeff_one_ref,ratio]
  ring

theorem velocity_law (s : ℕ) (hs : 3 ≤ s)
    (hl : ∀ n,3 ≤ n → Law (logNormalized n)) : Law (velocity s) := by
  simpa only [velocity,PowerSeries.smul_eq_C_mul] using
    (hl s hs).sub ((hl 3 le_rfl).smul (ratio s))

theorem velocity_fixed (s : ℕ) (hs : 3 ≤ s)
    (hl : ∀ n,3 ≤ n → Law (logNormalized n)) : First 1 (velocity s) 0 := by
  have h := (velocity_law s hs hl).first
  rw [velocity_zero,map_zero] at h
  exact .of_full h

theorem reference_first : First 1 (logNormalized 3) (C 26) := by
  rw [← coeff_one_ref]
  exact .of_full (log_normalized_first 3)

theorem moved_first (s : ℕ)
    (hd : FullPrimeBlocks.First (corrected s - corrected 3)
      (C (-2:ℚ) * (logNormalized s - logNormalized 3))) :
    First 1 (moved s) (velocity s) := by
  have h₁ := (First.rational_constant (by decide : 0 < 1) (-1/2)).mul (First.of_full hd)
  have h₂ := (First.rational_constant (by decide : 0 < 1) ((ratio s - 1)/52)).mul
    (reference_first.mul reference_first)
  have hscale : (C (-1/2:ℚ) : ℚ⟦X⟧) * C (-2) = 1 := by rw [←map_mul]; norm_num
  have hratio : (C ((ratio s - 1)/52) : ℚ⟦X⟧) * (C 26 + C 26) = C (ratio s) - 1 := by
    rw [←map_add,←map_mul,show (ratio s-1)/52*(26+26)=ratio s-1 by ring,map_sub,map_one]
  rw [moved,sq]
  convert h₁.sub h₂ using 1
  simp only [velocity,zero_mul,zero_add]
  rw [←mul_assoc,hscale,one_mul, mul_comm (logNormalized 3) (C 26),
    ←add_mul, ←mul_assoc,hratio]
  ring

theorem velocity_independent [Fintype κ] (s : κ → ℕ)
    (hs : ∀ i,4 ≤ s i) (hsi : Function.Injective s) :
    LinearIndependent ℚ (fun i => velocity (s i)) := by
  let t : Option κ → ℕ := fun o => o.elim 3 s
  have ht (o) : 3 ≤ t o := by
    cases o with
    | none => exact le_rfl
    | some i => exact le_trans (by decide) (hs i)
  have hti : Function.Injective t := by
    rintro (_|i) (_|j) h
    · rfl
    · change 3=s j at h
      have := hs j
      omega
    · change s i=3 at h
      have := hs i
      omega
    · exact congrArg some (hsi h)
  have hlin := log_normalized_independent t ht hti
  rw [Fintype.linearIndependent_iff]
  intro a ha i
  let c : Option κ → ℚ := fun o => o.elim (-(∑ k,a k * ratio (s k))) a
  have hc : ∑ o, c o • logNormalized (t o) = 0 := by
    rw [Fintype.sum_option]
    simp only [c,t,Option.elim_none,Option.elim_some,neg_smul,Finset.sum_smul,mul_smul]
    simp only [velocity,smul_sub,Finset.sum_sub_distrib,←PowerSeries.smul_eq_C_mul] at ha
    rw [neg_add_eq_sub]
    exact ha
  exact Fintype.linearIndependent_iff.mp hlin c hc (some i)

theorem moved_independent [Fintype κ] (s : κ → ℕ)
    (hs : ∀ i,4 ≤ s i) (hsi : Function.Injective s)
    (v : ν → ℚ⟦X⟧) (hv : ∀ i,OddDigitLaw.EventualLaw (v i))
    (hz : ∀ i,coeff 0 (v i)=0) (hlin : LinearIndependent ℚ v)
    (hd : ∀ n,4 ≤ n → FullPrimeBlocks.First (corrected n - corrected 3)
      (C (-2:ℚ) * (logNormalized n - logNormalized 3)))
    (hl : ∀ n,3 ≤ n → Law (logNormalized n)) :
    AlgebraicIndependent E (Sum.elim
      (fun o : Option κ => rationalLift (o.elim (logNormalized 3) (fun i => moved (s i))))
      (fun i => rationalLift (v i))) := by
  have hb (i) := velocity_law (s i) (le_trans (by decide) (hs i)) hl
  have h := ShortDigits.independent_of_linearIndependent _ v hb hv
    (velocity_independent s hs hsi) hlin
  have hc : liftQ (C (26:ℚ)) ∈ SeedInvariantScalars.coefficientRing v := by
    rw [liftQ,PowerSeries.map_C]
    exact (SeedInvariantScalars.coefficientRing v).algebraMap_mem _
  have hc₀ : (C (26:ℚ) : ℚ⟦X⟧) ≠ 0 := by
    intro h
    have := congrArg (constantCoeff (R:=ℚ)) h
    norm_num at this
  exact GradedPrimeFlow.affine_replace
    (HigherIndex.operation 1 (by decide)) (HigherIndex.operation_silent 1 (by decide))
    (logNormalized 3) (C 26) (fun i => moved (s i)) (fun i => velocity (s i)) v
    reference_first (First.rational_constant (by decide : 0 < 1) _)
    (fun i => moved_first _ (hd _ (hs i)))
    (fun i => velocity_fixed _ (le_trans (by decide) (hs i)) hl)
    (fun i => CrossConstants.odd_weighted_full_constant (hv i) (hz i) 1 (by decide))
    hc hc₀ h

end LogReference
end
end BinomialPowerSums.SignedFreedom
