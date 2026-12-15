import BinomialPowerSums.SignedFreedomTowerLogFlow
import BinomialPowerSums.SignedFreedomTowerLogExchange

/-!
# Corrected first companions over the odd harmonic quotients

The corrected reference row has a strict double pole at the prime.
Adjoin it after the affine first-prime step and invert the triangular
change of coordinates. Finally restore the common odd reference using
the earlier half-prime jump.
-/

namespace BinomialPowerSums.SignedFreedom

open PowerSeries Filter PrimeJet SharedPrime CompanionJets Coincident
open HarmonicDigits SignedHarmonicDigits WeightedPrimeBlocks
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section
set_option maxHeartbeats 400000

local notation "E" => field seeds
local notation "L" => LaurentSeries ℂ

variable {ι κ ν : Type*}

open Digits

namespace LogReference

private theorem corrected_finite [Fintype κ] [Finite ν] (s : κ → ℕ)
    (hs : ∀ i,4 ≤ s i) (hsi : Function.Injective s)
    (v : ν → ℚ⟦X⟧) (hv : ∀ i,OddDigitLaw.EventualLaw (v i))
    (hz : ∀ i,coeff 0 (v i)=0) (hlin : LinearIndependent ℚ v)
    (hd : ∀ n,4 ≤ n → FullPrimeBlocks.First (corrected n - corrected 3)
      (C (-2:ℚ) * (logNormalized n - logNormalized 3)))
    (hl : ∀ n,3 ≤ n → Law (logNormalized n)) :
    AlgebraicIndependent E (Sum.elim
      (fun o : Option κ => o.elim (rationalLift (corrected 3)) (fun i => rationalLift (corrected (s i))))
      (fun i => rationalLift (v i))) := by
  let x := logNormalized 3
  let w := Sum.elim (fun o : Option κ => rationalLift (o.elim x (fun i => moved (s i))))
    (fun i => rationalLift (v i))
  have h : AlgebraicIndependent E w := moved_independent s hs hsi v hv hz hlin hd hl
  have hnew : AlgebraicIndependent E (fun o : Option (Option κ ⊕ ν) =>
      o.elim (rationalLift (corrected 3)) w) := by
    apply (h.option_iff_transcendental _).mpr
    apply over_adjoin
    apply (corrected_jump (s:=3) le_rfl).over_field tendsto_id
    rintro z (h|⟨((_|i)|i),rfl⟩)
    · exact seeds_uniform _ _ _ h
    · exact Tower.Later.supported reference_first
    · exact Tower.Later.supported (moved_first _ (hd _ (hs i)))
    · exact Tower.Later.supported (.of_full (CrossConstants.odd_full_constant (hv i) (hz i)))
  have hw : AlgebraicIndependent E (fun o : Option (Option κ ⊕ ν) =>
      o.elim (rationalLift (corrected 3)) (Sum.elim
        (fun a : Option κ => a.elim (rationalLift x) (fun i => rationalLift (moved (s i))))
        (fun i => rationalLift (v i)))) := by
    have he : (fun a : Option κ => a.elim (rationalLift x) (fun i => rationalLift (moved (s i)))) =
        (fun a : Option κ => rationalLift (a.elim x (fun i => moved (s i)))) := by
      funext a
      cases a <;> rfl
    rw [he]
    exact hnew
  refine exchange _ _ _ _ _ hw ?_
  intro B i hx hy hg
  have hc (q : ℚ) : rationalLift (C q) ∈ B := by
    rw [rationalLift_C]
    exact B.algebraMap_mem (⟨_,SubfieldClass.ratCast_mem E q⟩ : E)
  simp only [moved,map_sub,map_mul,map_pow]
  exact B.sub_mem (B.mul_mem (hc _) (B.sub_mem hg hy))
    (B.mul_mem (hc _) (B.pow_mem hx 2))

/-- Any finite relation is supported on finitely many nonreference
exponents and at most one occurrence of exponent four. -/
theorem corrected_odd [Finite ν] (s : κ → ℕ)
    (hs : ∀ i,3 ≤ s i) (hsi : Function.Injective s)
    (v : ν → ℚ⟦X⟧) (hv : ∀ i,OddDigitLaw.EventualLaw (v i))
    (hz : ∀ i,coeff 0 (v i)=0) (hlin : LinearIndependent ℚ v)
    (hd : ∀ n,4 ≤ n → FullPrimeBlocks.First (corrected n - corrected 3)
      (C (-2:ℚ) * (logNormalized n - logNormalized 3)))
    (hl : ∀ n,3 ≤ n → Law (logNormalized n)) :
    AlgebraicIndependent E (Sum.elim
      (fun i => rationalLift (corrected (s i))) (fun i => rationalLift (v i))) := by
  exact extend (fun n => rationalLift (corrected n)) s hs hsi (fun i => rationalLift (v i))
    (fun _ _ t ht hti => corrected_finite t ht hti v hv hz hlin hd hl)

end LogReference

/-- Arbitrary corrected first signed rows and arbitrary odd harmonic
quotients coexist, including the two smallest admissible exponents. -/
theorem joint_corrected_from_three (e : ι → ℕ) (he : ∀ i,3 ≤ e i)
    (hi : Function.Injective e) (s : κ → ℕ) (hs : ∀ i,3 ≤ s i)
    (hsi : Function.Injective s)
    (hd : ∀ n,4 ≤ n → FullPrimeBlocks.First (corrected n - corrected 3)
      (C (-2:ℚ) * (logNormalized n - logNormalized 3)))
    (hl : ∀ n,3 ≤ n → Law (logNormalized n)) :
    AlgebraicIndependent E (Sum.elim (fun i => rationalLift (halfReduced (e i)))
      (fun i => rationalLift (corrected (s i)))) :=
  Tower.reduced_of_joint (fun i => corrected (s i))
    (fun i => corrected_supported (hs i))
    (fun _ u hu hz hl' => LogReference.corrected_odd s hs hsi u hu hz hl' hd hl) e he hi

/-- In the range admitting a second signed companion, keep all the
first corrected rows alongside every odd harmonic quotient. -/
theorem joint_corrected_all (e : ι → ℕ) (he : ∀ i,3 ≤ e i)
    (hi : Function.Injective e) (s : κ → ℕ) (hs : ∀ i,5 ≤ s i)
    (hsi : Function.Injective s)
    (hd : ∀ n,4 ≤ n → FullPrimeBlocks.First (corrected n - corrected 3)
      (C (-2:ℚ) * (logNormalized n - logNormalized 3)))
    (hl : ∀ n,3 ≤ n → Law (logNormalized n)) :
    AlgebraicIndependent E (Sum.elim (fun i => rationalLift (halfReduced (e i)))
      (fun i => rationalLift (corrected (s i)))) :=
  joint_corrected_from_three e he hi s (fun i => le_trans (by decide) (hs i)) hsi hd hl

end
end BinomialPowerSums.SignedFreedom
