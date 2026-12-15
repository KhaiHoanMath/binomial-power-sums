import BinomialPowerSums.JetProductNormalGenerators
import BinomialPowerSums.JetProductNormalJoint

/-!
# Separating the differential automorphisms

Surjectivity on each individual factor and one variation at each
weight suffice. An element witnessing the variation can act on all
factors of greater weight. The ordered product argument eliminates
those actions in descending order.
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

theorem Generates.normalClosure {A : IntermediateField K E} (ha : ∀ x ∈ A, x′ ∈ A)
    {σ : compatibles A ha} (hσ : Generates A σ.val) :
    Subgroup.normalClosure ({σ} : Set (compatibles A ha)) = ⊤ := by
  let C := compatibles A ha
  let H := Subgroup.normalClosure ({σ} : Set C)
  have hh (τ : C) : τ.val ∈ H.map C.subtype := by
    refine hσ (H.map C.subtype) ⟨σ,Subgroup.subset_normalClosure (Set.mem_singleton σ),rfl⟩ ?_ τ.val τ.prop
    rintro g hg _ ⟨a,ha',rfl⟩
    let b : C := ⟨g,hg⟩
    exact ⟨b*a*b⁻¹,Subgroup.Normal.conj_mem (inferInstance : H.Normal) a ha' b,rfl⟩
  apply top_le_iff.mp
  intro τ _
  obtain ⟨a,ha',he⟩ := hh τ
  exact (show a = τ from Subtype.ext he) ▸ ha'

variable {I : Type} [Finite I] (F : I → IntermediateField K E)
local notation "M" => join F univ

/-- A local generator need only fix the factors of strictly smaller weight. -/
theorem independentActions_of_loops {α : Type} [LinearOrder α]
    (w : I → α) (hw : Function.Injective w)
    (hf : ∀ i x, x ∈ F i → x′ ∈ F i) (hm : ∀ x ∈ M, x′ ∈ M)
    (hr : ∀ g, Compatible (M) g → ∀ i, ∃ σ : F i ≃ₐ[K] F i,
      ∀ x, g (inc F i x) = inc F i (σ x))
    (hs : ∀ i σ, Compatible (F i) σ → ∃ g, Compatible (M) g ∧
      ∀ x, g (inc F i x) = inc F i (σ x))
    (hv : ∀ i, ∃ (g : M ≃ₐ[K] M) (σ : F i ≃ₐ[K] F i),
      Compatible (M) g ∧ (∀ x, g (inc F i x) = inc F i (σ x)) ∧
      (∀ j, w j < w i → ∀ x, g (inc F j x) = inc F j x) ∧ Generates (F i) σ) :
    IndependentActions F := by
  classical
  have hs' (i : I) (σ : component F hf i) : ∃ u ∈ joint F hf hm, u i = σ := by
    obtain ⟨g,hg,h⟩ := hs i σ.val σ.prop
    obtain ⟨u,hu,he⟩ := joint_mem F hf hm hr hg
    exact ⟨u,hu,Subtype.ext (AlgEquiv.ext fun x =>
      (inc F i).injective ((he i x).symm.trans (h x)))⟩
  have hv' (i : I) : ∃ u ∈ joint F hf hm, (∀ j, w j < w i → u j = 1) ∧
      Subgroup.normalClosure ({u i} : Set (component F hf i)) = ⊤ := by
    obtain ⟨g,σ,hg,he,hs',hσ⟩ := hv i
    obtain ⟨u,hu,h⟩ := joint_mem F hf hm hr hg
    refine ⟨u,hu,fun j hj => ?_,?_⟩
    · exact Subtype.ext (AlgEquiv.ext fun x =>
        (inc F j).injective ((h j x).symm.trans (hs' j hj x)))
    · have heq : (u i).val = σ := AlgEquiv.ext fun x =>
        (inc F i).injective ((h i x).symm.trans (he x))
      exact Generates.normalClosure (hf i) (heq.symm ▸ hσ)
  have heq := simultaneous_product (joint F hf hm) w hw hs' hv'
  intro i σ hσ
  apply joint_transports F hf hm (i:=i) ⟨σ,hσ⟩
  rw [heq]
  trivial

end
end BinomialPowerSums.JetProduct
