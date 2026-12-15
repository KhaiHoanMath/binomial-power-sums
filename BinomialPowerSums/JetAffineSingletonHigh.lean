import BinomialPowerSums.JetAffineSingletonSpaces
import BinomialPowerSums.JetAffineLabels

/-!
# Arbitrary rational lifts independent modulo the homogeneous subspace

Over the homogeneous field the first d jets can be changed by any
rational change of basis of the quotient of recurrence germs by the
Taylor subspace. Derivatives of low rows and finite prefixes are
already in the coefficient field.
-/

namespace BinomialPowerSums.CompanionJets

open Set
open scoped RatFunc LaurentSeries
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance 2300] prescribedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 8000

local notation "K" => RatFunc ℂ
local notation "L" => LaurentSeries ℂ


namespace GermJets

open RationalGermDerivativeFields SeedMixture Module Filter

local notation "G" => Submodule ℚ SequenceGerm


local instance lowBase (f : Label) : Algebra K (lowField f) :=
  (lowField f).toSubalgebra.algebra
local instance lowTower (f : Label) : IsScalarTower K (lowField f) L :=
  IntermediateField.isScalarTower_mid' _

theorem taylor_mem (f : Label) (j : TaylorIndex f) (k : ℕ) :
    jet (taylorSequence f j) k ∈ lowField f := by
  exact IntermediateField.subset_adjoin _ _ ⟨taylorIndex f j,
    by change j.val < f.homogeneous; rw [← taylor_count]; exact j.isLt,k,rfl⟩

theorem low_field (f : Label) : field (taylorSequence f) = lowField f := by
  apply le_antisymm
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨⟨i,k⟩,rfl⟩
    exact taylor_mem f i k
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨i,hi,k,rfl⟩
    exact IntermediateField.subset_adjoin _ _ ⟨(⟨i.val,by rw [taylor_count]; exact hi⟩,k),rfl⟩

variable (f : Label) (hg : f.classicalImage)
include hg

theorem high_spanning {I : Type} [Fintype I] (u : I → ℕ → ℚ)
    (hcard : Fintype.card I = f.width - f.homogeneous)
    (hspan : low f ⊔ germSpan u = f.solutions) :
    AlgebraicIndependent (lowField f) (fun p : I × Fin f.order => jet (u p.1) p.2.val) := by
  let e : I ≃ highRows f := Fintype.equivOfCardEq (hcard.trans (high_count f).symm)
  let z (p : I × Fin f.order) := jet (u p.1) p.2.val
  let T := Algebra.adjoin (lowField f) (range z)
  let v := Sum.elim (taylorSequence f) u
  have hv : germSpan v = f.solutions :=
    (span_sum (taylorSequence f) u).trans hspan
  apply independent_of_mem_adjoin ((high_independent f hg).comp
    (Equiv.prodCongr e (Equiv.refl (Fin f.order))) (Equiv.prodCongr e (Equiv.refl _)).injective)
  rintro ⟨i,k⟩
  have hm : (f.companion (e i).val : SequenceGerm) ∈ germSpan v := by
    rw [hv]; exact f.companion_mem _
  apply jet_mem_of_germ_mem_span (u := f.companion (e i).val) (v := v) hm k.val
    (T.restrictScalars K)
  rintro (j|j) l hl
  · exact T.algebraMap_mem (⟨_,taylor_mem f j l⟩ : lowField f)
  · exact Algebra.subset_adjoin (R := lowField f) (A := L) (s := range z)
      ⟨(j,⟨l,hl.trans_lt k.isLt⟩),rfl⟩

theorem high_partial {I : Type} [Fintype I] (u : I → ℕ → ℚ)
    (hu : germSpan u ≤ f.solutions)
    (hr : finrank ℚ ↥(low f ⊔ germSpan u) = f.homogeneous + Fintype.card I) :
    AlgebraicIndependent (lowField f) (fun p : I × Fin f.order => jet (u p.1) p.2.val) := by
  have := finite_solutions f
  obtain ⟨R,hR,hspan,hcard⟩ := complement (sup_le (low_le f) hu)
  have := finite_subspace hR
  obtain ⟨v,_,hv⟩ := representatives R
  have he : low f ⊔ germSpan (Sum.elim u v) = f.solutions := by
    rw [span_sum,hv,← sup_assoc,hspan]
  have hc : Fintype.card (I ⊕ Fin (finrank ℚ R)) = f.width - f.homogeneous := by
    rw [hr,solution_rank] at hcard
    rw [Fintype.card_sum,Fintype.card_fin]
    omega
  refine (high_spanning f hg _ hc he).comp
    (fun p : I × Fin f.order => (Sum.inl p.1,p.2)) ?_
  rintro ⟨i,k⟩ ⟨j,l⟩ h
  exact Prod.ext (Sum.inl.inj (Prod.mk.inj h).1) (Prod.mk.inj h).2

end GermJets

end
end BinomialPowerSums.CompanionJets
