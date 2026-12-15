import BinomialPowerSums.JetProductCriterion
import BinomialPowerSums.JetProductFinite

/-!
# Exact relative degrees from separately realizable group actions

A finite collection with classical images and independent supports
has the full prescribed jet theorem. The same hypotheses give rank
formulas and ordered derivative bases for arbitrary rational linear
observations, even when some recurrence labels appear repeatedly.
For an infinite set it suffices to verify support on each finite subset.
-/

namespace BinomialPowerSums.JetProduct

open CompanionJets Set
open CompanionJets.GermJets RationalGermDerivativeFields
open FifthComplex (K L)
open scoped RatFunc LaurentSeries
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance 2300] prescribedAlgebra
attribute [local instance] tailsBase tailsModule tailsTower
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 8000

section Finite

variable {t : Set Label} [Fintype t] (hc : ∀ i : t, i.val.classicalImage) (hs : Supported t)

include hc hs

theorem supported_basis : IsTranscendenceBasis K (jetTuple t) :=
  (jetTuple_basis_iff t).mpr (independent t hc hs)

theorem supported_trdeg :
    Algebra.trdeg K (jetField t) = ↑(∑ f : t, f.val.contribution) :=
  (prescribed_iff_trdeg t).mp (independent t hc hs)

theorem supported_increments (ord : CompanionIndex t → ℕ)
    (ho : OrderedHomogeneous ord) (hi : Function.Injective ord) :
    Increments K derivatives ord jetLength :=
  (increments_iff_lower_bound ord ho hi).mpr
    ((prescribed_iff_trdeg t).mp (independent t hc hs)).ge

theorem supported_depths (ord : CompanionIndex t → ℕ)
    (ho : OrderedHomogeneous ord) (hi : Function.Injective ord) :
    relativeDepth ord = jetLength :=
  relativeDepth_eq_of_lower_bound ord ho hi (supported_trdeg hc hs).ge

theorem supported_values (B : ∀ f : t, Module.Basis (Fin f.val.width) ℚ f.val.solutions)
    (u : ∀ f : t, Fin f.val.width → ℕ → ℚ)
    (hu : ∀ f j, (u f j : SequenceGerm) = (B f j).val) :
    AlgebraicIndependent K (fun p : CompanionIndex t => series (u p.1 p.2)) :=
  basis_values (independent t hc hs) B u hu

theorem supported_shifted (u : CompanionIndex t → ℕ → ℚ)
    (hu : ∀ i, (u i : SequenceGerm) = (i.1.val.companion i.2 : SequenceGerm))
    (s : CompanionIndex t → ℕ) :
    IsTranscendenceBasis K (initialTuple K (shiftedRows u s) jetLength) :=
  shiftedRows_basis u hu s (independent t hc hs)

variable {I : Type} (u : t → I → ℕ → ℚ) (hu : ∀ f i, (u f i : SequenceGerm) ∈ f.val.solutions)
    (ord : I → ℕ) (hi : Function.Injective ord)

include hu

theorem supported_rank [Fintype I] :
    Algebra.trdeg K (field (observation u)) = ↑(projectionDegree u) :=
  mixed_rank u hu hc (independent t hc hs)

include hi

theorem supported_mixed_steps (s : I → ℕ) :
    Increments K (tail (observation u) s) ord (mixedLength u ord) :=
  shifted_mixed_increments u hu hc (independent t hc hs) ord hi s

theorem supported_mixed_basis (s : I → ℕ) :
    IsTranscendenceBasis K (initialTuple K (tail (observation u) s) (mixedLength u ord)) :=
  mixed_basis u hu hc (independent t hc hs) ord hi s

theorem supported_mixed_independent (s : I → ℕ) :
    AlgebraicIndependent K
      (fun p : Σ i, Fin (mixedLength u ord i) => tail (observation u) s p.1 p.2.val) :=
  mixed_independent u hu hc (independent t hc hs) ord hi s

end Finite

theorem supported_every_finite (t : Set Label)
    (hc : ∀ i : t, i.val.classicalImage) (hs : ∀ s : Set Label, s ⊆ t → s.Finite → Supported s) :
    FiniteTuples t := by
  intro s hst hf
  let : Fintype s := hf.fintype
  exact independent s (fun i => hc ⟨i.val,hst i.prop⟩) (hs s hst hf)

end
end BinomialPowerSums.JetProduct
