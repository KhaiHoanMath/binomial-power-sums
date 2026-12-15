import BinomialPowerSums.SeedRamifiedParameters
import BinomialPowerSums.ComplexSeedSimple

/-! # Choosing the full logarithmic families in the two restored kernels -/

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

open Polynomial
local notation "E" => QuarticJet.Frobenius.LogField
local notation "inc" => (@algebraMap (Polynomial L) (RatFunc L)
  (inferInstance : CommSemiring (Polynomial L)) (inferInstance : Semiring (RatFunc L)) inferInstance)

variable {e b n : ℕ} {he : 0 < e} {c : ℂ} {hc : c ≠ 0}

open SeedJordan PrincipalAnnihilator DifferentialBound HarmonicPeriods
open SeedFactorialContinuation SeedScalarProductRankContinuation SeedSharp

/-- Choose independent realizations of a uniformly log-bounded subspace. -/
theorem independent_realizations (W : Submodule ℂ (LogSeries ℂ)) (hn : 0 < n)
    (hrank : Module.finrank ℂ W = n)
    (hd : ∀ f ∈ W, ∀ m k, b ≤ k → (f m).coeff k = 0) :
    ∃ g : Fin n → E, LinearIndependent ℂ g ∧
      (∀ i, ∃ f ∈ W, g i = realize f) ∧
      ∀ i, ∃ p : L[X], g i = inc p ∧ ∀ k, b ≤ k → p.coeff k = 0 := by
  have : FiniteDimensional ℂ W := FiniteDimensional.of_finrank_pos (hrank.symm ▸ hn)
  let B := Module.finBasisOfFinrankEq ℂ W hrank
  let F := realize.comp W.subtype
  have hi : Function.Injective F := by
    intro u v h
    exact Subtype.ext ((realize_inj ⟨b,hd _ u.prop⟩ ⟨b,hd _ v.prop⟩).mp h)
  exact ⟨F ∘ B,B.linearIndependent.map' F (LinearMap.ker_eq_bot.mpr hi),
    fun i => ⟨_,(B i).prop,rfl⟩,fun i => realization_polynomial (hd _ (B i).prop)⟩

theorem rational_to_complex {a : ℕ → ℚ} {u : ℕ → ℂ} (ha : ∀ m, (a m : ℂ) = u m)
    {R : Fin (n+1) → QK} (hR : RationalOperatorAnnihilates R (PowerSeries.mk a)) :
    ∑ j, ofRational (R j) • ComplexSeed.jet u j.val = 0 := by
  have h := operatorValue_complex (R := R) (f := PowerSeries.mk a) («z» := 0)
    (by rw [map_zero]; exact hR)
  have he : PowerSeries.map (Rat.castHom ℂ) (PowerSeries.mk a) = PowerSeries.mk u := by
    ext m
    simp [ha]
  rw [he,map_zero,map_zero] at h
  exact h

variable {r : ℕ}

theorem ordinary_frame_of_kernel (hr : 2 ≤ r)
    (hμ : IsLeast {j | HasRationalOrderAtMost j (primary r)} n)
    {R : Fin (n+1) → QK} (hR : RationalOperatorAnnihilates R (primary r))
    (hl : R (Fin.last n) ≠ 0)
    (hsol : ∀ f ∈ restoredProductSpace r, ∑ j,
      FifthComplex.logarithmAlgebra.algebraMap (ofRational (R j)) *
        (QuarticJet.Frobenius.logDerivative^[j.val]) (realize f) = 0) :
    HasFrameAt (by decide : 0 < 1) (scalarOperatorConnection (differentialCoefficients R)) (r-1) := by
  have hn := hμ.unique (ordinary_least r hr)
  have hpos : 0 < n := by rw [hn]; exact Nat.div_pos (by nlinarith) (by decide)
  have hrank : Module.finrank ℂ (restoredProductSpace (K := ℂ) r) = n := by
    rw [hn]
    obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
    exact restoredProductSpace_finrank s
  obtain ⟨g,hi,hg,hp⟩ := independent_realizations _ hpos hrank
    (fun _ hf => degree_ordinary hr hf)
  refine ordinary_frame hμ hR hl g ?_ hi hp
  intro i
  obtain ⟨f,hf,he⟩ := hg i
  rw [he]
  exact hsol f hf

theorem alternating_frame_of_kernel (hr : 2 ≤ r)
    (hμ : IsLeast {j | HasRationalOrderAtMost j (signedPrimary r)} n)
    {R : Fin (n+1) → QK} (hR : RationalOperatorAnnihilates R (signedPrimary r))
    (hl : R (Fin.last n) ≠ 0)
    (hsol : ∀ f ∈ restoredAlternatingProductSpace r, ∑ j,
      signedMap (ofRational (R j)) *
        (signedDerivative^[j.val]) (realize f) = 0) :
    HasFrameAt (by decide : 0 < 2) (scalarOperatorConnection (differentialCoefficients R)) (r-1) := by
  have hn := hμ.unique (alternating_least r hr)
  have hpos : 0 < n := by rw [hn]; exact Nat.div_pos (by nlinarith) (by decide)
  have hrank : Module.finrank ℂ (restoredAlternatingProductSpace (K := ℂ) r) = n := by
    rw [hn]
    obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
    exact restoredAlternatingProductSpace_finrank s
  obtain ⟨g,hi,hg,hp⟩ := independent_realizations _ hpos hrank
    (fun _ hf => degree_alternating hr hf)
  refine alternating_frame hμ hR hl g ?_ hi hp
  intro i
  obtain ⟨f,hf,he⟩ := hg i
  rw [he]
  exact hsol f hf

end
end BinomialPowerSums.GeometricObstruction.Ramified
