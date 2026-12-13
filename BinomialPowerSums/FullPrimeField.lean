import BinomialPowerSums.FullPrimeJacobian

/-! # Transferring the two-block test to the differential field of the seeds -/
namespace BinomialPowerSums.FullPrimeBlocks
open PowerSeries PrimeJet CompanionJets
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section

variable {x y a b c d : ℚ⟦X⟧}

theorem independent_of_det (h : Directions x a b) (g : Directions y c d)
    (hne : a*d ≠ b*c) (hx : Transcendental (field seeds) (liftQ x : LaurentSeries ℂ)) :
    AlgebraicIndependent (field seeds)
      ![(liftQ x : LaurentSeries ℂ), (liftQ y : LaurentSeries ℂ)] := by
  apply SharedPrime.pair hx
  let B := withSeries x
  let aa : Algebra B (LaurentSeries ℂ) :=
    ((algebraMap ℂ⟦X⟧ (LaurentSeries ℂ)).comp (algebraMap B ℂ⟦X⟧)).toAlgebra
  have ht : Transcendental B (algebraMap ℂ⟦X⟧ (LaurentSeries ℂ) (liftQ y)) :=
    (transcendental_of_det h g hne).ringHom_of_comp_eq (RingHom.id B)
      (algebraMap ℂ⟦X⟧ (LaurentSeries ℂ)) Function.surjective_id
      (IsFractionRing.injective ℂ⟦X⟧ (LaurentSeries ℂ)) rfl
  have halg (f : ℂ⟦X⟧) (hf : f ∈ B) : IsAlgebraic B (f : LaurentSeries ℂ) :=
    isAlgebraic_algebraMap (A := LaurentSeries ℂ) (⟨f,hf⟩ : B)
  have he : ∀ f ∈ coefficientRing window 0, IsAlgebraic B (f : LaurentSeries ℂ) :=
    fun f hf ↦ halg f (B.algebraMap_mem (⟨f,hf⟩ : baseRing))
  have hmem : ∀ z ∈ Algebra.adjoin (field seeds) ({(liftQ x : LaurentSeries ℂ)} :
      Set (LaurentSeries ℂ)), IsAlgebraic B z := by
    intro z hz
    induction hz using Algebra.adjoin_induction with
    | mem z hz =>
      rw [Set.mem_singleton_iff] at hz
      subst z
      exact halg _ (Algebra.subset_adjoin (Set.mem_singleton _))
    | algebraMap u =>
      exact supported_alg he (SharedPrime.seeds_uniform window 0) _ u.property
    | add u v _ _ hu hv => exact hu.add hv
    | mul u v _ _ hu hv => exact hu.mul hv
  exact transfer ht fun b ↦ hmem b.val b.property

end
end BinomialPowerSums.FullPrimeBlocks
