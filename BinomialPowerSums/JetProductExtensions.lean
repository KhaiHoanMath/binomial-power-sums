import BinomialPowerSums.JetProductTheorems
import BinomialPowerSums.JetProductValues

/-!
# Rational observations and shifted derivatives

Theorem 1.5 extends to rational combinations across labels. For the
differential field, the rank formula counts the projected germ spaces
separately. Each derivative row can start at its own prescribed order.
-/

namespace BinomialPowerSums.CompanionJets

open Set Module GermJets RationalGermDerivativeFields
open FifthComplex (K L)
open scoped RatFunc LaurentSeries
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance 2300] prescribedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 750000
set_option synthInstance.maxHeartbeats 8000

open JetProduct
attribute [local instance] tailsBase tailsModule tailsTower

/-- Simultaneous independence includes every companion, for every
exponent of either sign, with no distinctness condition on the indices. -/
theorem simultaneous_companions :
    AlgebraicIndependent K (fun i : Σ f : Label, Fin f.width =>
      series (i.1.companion i.2)) :=
  representatives_of_finite_independence Label.companion Label.companion
    (companions_independent_of_jets prescribed_independence)
    (fun _ i => Submodule.subset_span (mem_range_self i))

/-- For an arbitrary family in the rational span of all the solution
spaces, including mixtures across signs, the only obstruction to
algebraic independence is linear dependence of its germs. -/
theorem simultaneous_iff {J : Type} (v : J → ℕ → ℚ)
    (h : ∀ j, (v j : SequenceGerm) ∈ ⨆ f : Label, f.solutions) :
    AlgebraicIndependent K (fun j => series (v j)) ↔
      LinearIndependent ℚ (fun j => (v j : SequenceGerm)) := by
  let u (i : Σ f : Label, Fin f.width) := i.1.companion i.2
  apply independent_iff_germs (u:=u) (v:=v) simultaneous_companions
  have he : (⨆ f : Label, f.solutions) ≤ germSpan u := by
    apply iSup_le
    intro f
    rw [SeedMixture.solutions_eq_span]
    apply Submodule.span_mono
    rintro _ ⟨i,rfl⟩
    exact ⟨⟨f,i⟩,rfl⟩
  apply Submodule.span_le.mpr
  rintro _ ⟨j,rfl⟩
  exact he (h j)

variable {t : Set Label}

theorem shifted_basis (u : CompanionIndex t → ℕ → ℚ)
    (hu : ∀ i, (u i : SequenceGerm) = (i.1.val.companion i.2 : SequenceGerm))
    (s : CompanionIndex t → ℕ) :
    IsTranscendenceBasis K (initialTuple K (shiftedRows u s) jetLength) :=
  (prescribed_tuples t).shifted u hu s

theorem shifted_steps (u : CompanionIndex t → ℕ → ℚ)
    (hu : ∀ i, (u i : SequenceGerm) = (i.1.val.companion i.2 : SequenceGerm))
    (s ord : CompanionIndex t → ℕ) (ho : OrderedHomogeneous ord)
    (hi : Function.Injective ord) :
    Increments K (shiftedRows u s) ord jetLength :=
  same_increments (shiftedRows_single u hu s) (prescribed_increments ord ho hi)

variable [Fintype t] {I : Type} (u : t → I → ℕ → ℚ)
  (hu : ∀ f i, (u f i : SequenceGerm) ∈ f.val.solutions)
  (ord : I → ℕ) (hi : Function.Injective ord)

include hu

theorem observation_trdeg [Fintype I] :
    Algebra.trdeg K (field (observation u)) = ↑(projectionDegree u) :=
  mixed_rank u hu (fun i => i.val.classicalImage_all) (prescribed_basis t).1

include hi

theorem observation_increments (s : I → ℕ) :
    Increments K (tail (observation u) s) ord (mixedLength u ord) :=
  shifted_mixed_increments u hu (fun i => i.val.classicalImage_all)
    (prescribed_basis t).1 ord hi s

theorem observation_basis (s : I → ℕ) :
    IsTranscendenceBasis K (initialTuple K (tail (observation u) s) (mixedLength u ord)) :=
  mixed_basis u hu (fun i => i.val.classicalImage_all) (prescribed_basis t).1 ord hi s

theorem observation_independent (s : I → ℕ) :
    AlgebraicIndependent K
      (fun p : Σ i, Fin (mixedLength u ord i) => tail (observation u) s p.1 p.2.val) :=
  mixed_independent u hu (fun i => i.val.classicalImage_all) (prescribed_basis t).1 ord hi s

end
end BinomialPowerSums.CompanionJets
