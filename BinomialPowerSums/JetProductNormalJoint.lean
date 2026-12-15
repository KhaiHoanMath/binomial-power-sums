import BinomialPowerSums.JetProductSupport

/-!
# Simultaneous restrictions to the homogeneous solution fields

The tuples induced by compatible automorphisms of the joint field
form a subgroup of the product of the automorphism groups. This
construction does not presuppose that all global automorphisms
preserve the factors.
-/

namespace BinomialPowerSums.JetProduct

open Set SeedGalois CompanionJets
open FifthComplex (K L)
open scoped Differential RatFunc LaurentSeries
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] FifthComplex.parameter
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 10000

variable {E : Type} [Field E] [Algebra K E] [Differential E]

theorem Compatible.inv {A : IntermediateField K E} (ha : ∀ x ∈ A, x′ ∈ A)
    {g : A ≃ₐ[K] A} (hg : Compatible A g) : Compatible A g⁻¹ := by
  intro x y h
  let z : A := ⟨(g.symm x : E)′,ha _ (g.symm x).prop⟩
  have h' := hg (g.symm x) z rfl
  rw [g.apply_symm_apply,h] at h'
  have he : y = g z := Subtype.ext h'
  change (z : E) = (g.symm y : E)
  rw [he,g.symm_apply_apply]

def compatibles (A : IntermediateField K E) (ha : ∀ x ∈ A, x′ ∈ A) :
    Subgroup (A ≃ₐ[K] A) where
  carrier := {σ | Compatible A σ}
  one_mem' := fun _ _ h => h
  mul_mem' := fun {_ h} hg hh x y h' => hg (h x) (h y) (hh x y h')
  inv_mem' := fun {_} h => Compatible.inv ha h

variable {I : Type} (F : I → IntermediateField K E)
local notation "M" => join F univ

variable (hf : ∀ i x, x ∈ F i → x′ ∈ F i) (hm : ∀ x ∈ join F univ, x′ ∈ join F univ)

abbrev component (i : I) := ↥(compatibles (F i) (hf i))

/-- Restriction to all of the factors. -/
def induces (g : M ≃ₐ[K] M) (u : ∀ i, component F hf i) : Prop :=
  ∀ i (x : F i), g (inc F i x) = inc F i ((u i).val x)

/-- The subgroup of simultaneous restrictions. -/
def joint (hM : ∀ x ∈ M, x′ ∈ M) : Subgroup (∀ i, component F hf i) where
  carrier := {u | ∃ g : M ≃ₐ[K] M, Compatible (M) g ∧ induces F hf g u}
  one_mem' := ⟨1,(compatibles (M) hM).one_mem,fun _ _ => rfl⟩
  mul_mem' := by
    rintro u v ⟨g,hg,hu⟩ ⟨h,hh,hv⟩
    refine ⟨g*h,(compatibles (M) hM).mul_mem hg hh,fun i x => ?_⟩
    change g (h (inc F i x)) = inc F i ((u i).val ((v i).val x))
    rw [hv i,hu i]
  inv_mem' := by
    rintro u ⟨g,hg,hu⟩
    refine ⟨g⁻¹,(compatibles (M) hM).inv_mem hg,fun i x => ?_⟩
    change g.symm (inc F i x) = inc F i ((u i).val.symm x)
    apply g.injective
    rw [g.apply_symm_apply,hu i,AlgEquiv.apply_symm_apply]

theorem joint_mem
    (hr : ∀ g, Compatible (M) g → ∀ i, ∃ σ : F i ≃ₐ[K] F i,
      ∀ x, g (inc F i x) = inc F i (σ x))
    {g} (hg : Compatible (M) g) :
    ∃ u ∈ joint F hf hm, induces F hf g u := by
  choose v hv using hr g hg
  have hh (i : I) : Compatible (F i) (v i) := by
    intro x y hxy
    have hd := hg (inc F i x) (inc F i y) hxy
    rw [hv,hv] at hd
    exact hd
  exact ⟨fun i => ⟨v i,hh i⟩,⟨g,hg,hv⟩,hv⟩

theorem joint_transports [DecidableEq I] {i : I} (σ : component F hf i)
    (h : Pi.mulSingle («M»:=component F hf) i σ ∈ joint F hf hm) :
    ∃ g, Compatible (M) g ∧ Transports F i g σ.val := by
  obtain ⟨g,hg,hu⟩ := h
  refine ⟨g,hg,fun x => ?_,fun j hj x => ?_⟩
  · rw [hu i,Pi.mulSingle_eq_same]
  · rw [hu j,Pi.mulSingle_eq_of_ne hj.symm]
    rfl

end
end BinomialPowerSums.JetProduct
