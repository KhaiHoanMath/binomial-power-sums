import BinomialPowerSums.JetProductPVJoin

/-!
# Restriction and surjectivity on the actual solution fields

The inclusion between two solution fields in a common overfield
induces a surjection of differential automorphism groups. Both
directions are recorded directly in terms of the ambient derivative.
-/

namespace BinomialPowerSums.JetProduct

open Set SeedGalois CompanionJets
open FifthComplex (K L)
open scoped Differential RatFunc LaurentSeries
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] FifthComplex.parameter
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 10000

variable {E : Type} [Field E] [Algebra K E] [Differential E]

variable [DifferentialAlgebra K E]

theorem PV.restriction {A B : IntermediateField K E} (ha : PV A) (hb : PV B)
    (hc : ∀ x : E, x′ = 0 → ∃ c : ℂ, x = algebraMap K E (algebraMap ℂ K c))
    (hle : A ≤ B) :
    let ι := IntermediateField.inclusion hle
    (∀ g, Compatible B g → ∃ σ : A ≃ₐ[K] A, ∀ x, g (ι x) = ι (σ x)) ∧
    (∀ σ, Compatible A σ → ∃ g, Compatible B g ∧ ∀ x, g (ι x) = ι (σ x)) := by
  intro ι
  obtain ⟨da,_,ga,hda⟩ := ha.realize
  obtain ⟨db,_,gb,hdb⟩ := hb.realize
  have hi (x : A) : ι x′ = (ι x)′ := by
    exact B.val.injective ((hda x).trans (hdb (ι x)).symm)
  have hc' (x : B) (hx : x′ = 0) : ∃ c : ℂ, x = algebraMap K B (algebraMap ℂ K c) := by
    obtain ⟨c,he⟩ := hc (B.val x) (by rw [← hdb,hx,map_zero])
    exact ⟨c,Subtype.ext he⟩
  obtain ⟨p,hp,he⟩ := JetExtension.restriction ga gb hc' ι hi
  constructor
  · intro g hg
    let τ : automorphisms B := ⟨g,fun x => B.val.injective
      ((hdb (g x)).trans (hg x x′ (hdb x).symm))⟩
    exact ⟨(p τ).val,fun x => (he τ x).symm⟩
  · intro σ hσ
    let τ : automorphisms A := ⟨σ,fun x => A.val.injective
      ((hda (σ x)).trans (hσ x x′ (hda x).symm))⟩
    obtain ⟨g,hg⟩ := hp τ
    refine ⟨g.val,fun x y h => ?_,fun x => ?_⟩
    · have hxy : x′ = y := B.val.injective ((hdb x).trans h)
      exact (hdb (g.val x)).symm.trans (congrArg B.val
        ((g.prop x).trans (congrArg g.val hxy)))
    · have h := he g x
      rw [hg] at h
      exact h.symm

end
end BinomialPowerSums.JetProduct
