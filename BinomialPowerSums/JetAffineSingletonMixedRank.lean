import BinomialPowerSums.JetAffineSingletonSubfields
import BinomialPowerSums.JetAffineSingletonRank
import BinomialPowerSums.JetAffineSingleton

/-!
# The degree of sums across labels

For any finite label set with the prescribed total degree and full
individual images, the derivative field of any finite family of
rational mixtures has degree equal to the sum of the projected
rank formulas. Repeated indices and dependent rows are allowed.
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

attribute [local instance] tailsBase tailsModule tailsTower

theorem singleton_field (f : Label) : field f.companion = jetField {f} := by
  apply le_antisymm
  · apply IntermediateField.adjoin.mono
    rintro _ ⟨⟨j,k⟩,rfl⟩
    exact ⟨⟨⟨f,rfl⟩,j⟩,mem_univ _,k,rfl⟩
  · apply IntermediateField.adjoin.mono
    rintro _ ⟨⟨⟨g,hg⟩,j⟩,_,k,rfl⟩
    have he : g = f := hg
    subst g
    exact ⟨(j,k),rfl⟩

theorem full_join (t : Set Label) :
    (⨆ f : t, field f.val.companion) = jetField t := by
  apply le_antisymm
  · refine iSup_le fun f => ?_
    apply IntermediateField.adjoin.mono
    rintro _ ⟨⟨j,k⟩,rfl⟩
    exact ⟨⟨f,j⟩,mem_univ _,k,rfl⟩
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨⟨f,j⟩,_,k,rfl⟩
    exact le_iSup (fun g : t => field g.val.companion) f
      (show jet (f.val.companion j) k ∈ field f.val.companion from
        IntermediateField.subset_adjoin _ _ ⟨(j,k),rfl⟩)

variable {t : Set Label} [Fintype t] {I : Type}
    (u : t → I → ℕ → ℚ)
    (hu : ∀ f i, (u f i : SequenceGerm) ∈ f.val.solutions)
    (hg : ∀ f : t, f.val.classicalImage)
    (hj : AlgebraicIndependent K (jetTuple t))

def projectionDegree := ∑ f : t, degree f.val (u f)

def observation (i : I) := ∑ f : t, u f i

include hu hg hj

theorem mixed_rank [Fintype I] :
    Algebra.trdeg K (field (observation u)) = ↑(projectionDegree u) := by
  unfold observation projectionDegree
  rw [field_eq_iSup (fun f : t => f.val) Subtype.val_injective u hu]
  refine CompositumDegree.subfields (fun f => field (u f)) (fun f => field f.val.companion)
    (fun f => ?_) (fun f => degree f.val (u f)) (fun f => f.val.contribution)
    (fun f => rank_formula f.val _ (hu f) (hg f)) (fun f => ?_) ?_
  · apply field_le_of_germSpan_le
    rw [← solutions_eq_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact hu f i
  · rw [singleton_field]
    exact singleton_trdeg f.val (hg f)
  · rw [full_join]
    exact (prescribed_iff_trdeg t).mp hj

end GermJets

end
end BinomialPowerSums.CompanionJets
