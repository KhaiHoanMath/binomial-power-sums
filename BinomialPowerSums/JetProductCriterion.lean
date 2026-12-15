import BinomialPowerSums.JetProductHigh
import BinomialPowerSums.JetProductAssembly

/-!
# Theorem 12.1 from the homogeneous product

Separating the differential automorphisms of the homogeneous fields
suffices. In particular, the hypothesis does not ask for independent
affine translations, for an augmented group calculation or for any
transcendence-degree lower bound.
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

variable {I : Type} (F : I → IntermediateField K E)
local notation "M" => join F univ

variable {F} {f : I → Label} {φ : L →ₐ[K] E} [Finite I]

theorem IndependentActions.low_jets
    (h : IndependentActions F) (p : ∀ i, LocalData (f i) φ (F i))
    (hg : ∀ i, (f i).classicalImage) :
    AlgebraicIndependent K
      (fun z : Σ i, Low (f i) => φ (low (f z.1) z.2)) := by
  let x (i : I) (j : Low (f i)) : M := inc F i ⟨_,(p i).low_mem j⟩
  have hx (i : I) (j : Low (f i)) : x i j ∈ inside F i := (inside_range F i _).mpr ⟨_,rfl⟩
  have ha (i : I) : AlgebraicIndependent K (x i) := by
    apply AlgebraicIndependent.of_comp (M).val
    exact (homogeneous_jets_independent _ (hg i)).map' (f:=φ) φ.injective
  have he := dependent_blocks x (fun i => join (inside F) {i}ᶜ)
    (fun i j hne k => (le_join (A:=inside F) (t:={i}ᶜ) (i:=j) hne.symm) (hx j k))
    (fun i => (h.separated p).independent i _ (hx i) (ha i))
  exact he.map' (f:=(M).val) (M).val.injective

end
end BinomialPowerSums.JetProduct

namespace BinomialPowerSums.JetProduct

open SeedGalois CompanionJets FifthComplex SeedJordan
open scoped Differential RatFunc LaurentSeries
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] FifthComplex.parameter signedAlgebra signedDifferential
  signedDifferentialAlgebra signedTower
attribute [local instance 2300] signedModule
attribute [local instance 2301] signedSMul
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 12000

def family (t : Set Label) (i : t) := factor i.val

/-- Independent actions on just the homogeneous solution fields. -/
def Supported (t : Set Label) := IndependentActions (family t)

theorem constants (a : E) : a′ = 0 ↔ ∃ c : ℂ, a = algebraMap ℂ E c := by
  refine ⟨signed_constants,?_⟩
  rintro ⟨c,rfl⟩
  rw [← signedMap_constant]
  change signedDerivative _ = 0
  rw [signedMap_derivative,RatFunc.algebraMap_eq_C,SeedMixture.constant_deriv,map_zero]

attribute [local instance 2300] prescribedAlgebra

theorem independent (t : Set Label) [Fintype t] (hc : ∀ i : t, i.val.classicalImage)
    (hs : Supported t) : AlgebraicIndependent K (jetTuple t) := by
  have p : ∀ i : t, LocalData i.val includeSeries (family t i) :=
    fun i => local_data _ (hc i)
  let M := join (family t) Set.univ
  have hl : AlgebraicIndependent K (includeSeries ∘ lows t) :=
    IndependentActions.low_jets hs p hc
  have hh : AlgebraicIndependent M (includeSeries ∘ highs t) :=
    IndependentActions.high_jets constants hs p
  have hm : Set.range (includeSeries ∘ lows t) ⊆ Set.range (algebraMap M E) := by
    rintro _ ⟨⟨i,j⟩,rfl⟩
    exact ⟨inc (family t) i ⟨_,(p i).low_mem j⟩,rfl⟩
  apply assemble
  apply AlgebraicIndependent.of_comp includeSeries
  have he : includeSeries ∘ Sum.elim (highs t) (lows t) =
      Sum.elim (includeSeries ∘ highs t) (includeSeries ∘ lows t) := by
    funext z
    cases z <;> rfl
  rw [he]
  exact hl.sumElim_of_tower (S:=M) hm hh

theorem degree_steps (hc : ∀ f : Label, f.classicalImage)
    (hs : ∀ t : Set Label, t.Finite → Supported t) : DegreeSteps := by
  apply degreeSteps_iff_lower_bound.mpr
  intro t _
  exact ((prescribed_iff_trdeg t).mp (independent t (fun i => hc i.val) (hs t (Set.toFinite _)))).ge

end
end BinomialPowerSums.JetProduct
