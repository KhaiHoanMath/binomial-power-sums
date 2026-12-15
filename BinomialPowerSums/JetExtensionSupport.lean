import BinomialPowerSums.JetExtensionFields
import BinomialPowerSums.FifthCompanionRelativeOrbit

/-!
# Keeping the augmented fifth action while adjoining other solution fields

The support condition is witnessed in a finite fundamental solution field.
Its normal subgroup fixes the specified elements and still realizes all
fifth automorphisms. Restriction to two fields and the subdirect product
theorem allow adjoining any further full SL₂ solution field.
-/

namespace BinomialPowerSums.JetExtension

open SeedGalois DifferentialMatrix
open FifthComplex (K)
open scoped Differential RatFunc
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] FifthComplex.parameter
attribute [local instance] Frame.baseAlgebra Frame.inclusionAlgebra Frame.baseTower
  Frame.differential Frame.differentialAlgebra Frame.constantAlgebra Frame.constantTower
attribute [local instance] FifthCompanionField.baseAlgebra FifthCompanionField.differential
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

local notation "F" => FifthCompanionField.Extension
local notation "Aut" => FifthCompanionGalois.Automorphism

variable {E : Type} [Field E] [Algebra K E]
    (f : F →ₐ[K] E) (s : Set E) [Differential E] [DifferentialAlgebra K E]

/-- A normal subgroup in a common solution field which realizes all fifth
actions while fixing a prescribed set of coefficients. -/
def Covered : Prop :=
  ∃ (S : Type) (_ : Field S) (_ : Algebra K S) (_ : Differential S)
    (_ : DifferentialAlgebra K S) (b : S →ₐ[K] E) (u : F →ₐ[K] S)
    (p : automorphisms S →* Aut) (N : Subgroup (automorphisms S)),
    Generated S ∧ (∀ x, b x′ = (b x)′) ∧ (∀ x, b (u x) = f x) ∧
    (∀ g x, u ((p g).val x) = g.val (u x)) ∧ N.Normal ∧ Supports p N ∧
    ∀ x ∈ s, ∃ y : S, b y = x ∧ ∀ g ∈ N, g.val y = y

omit [DifferentialAlgebra K E] in
theorem Covered.mono {s t : Set E} (h : Covered f s) (ht : t ⊆ s) : Covered f t := by
  obtain ⟨S,hF,hA,hd,hD,b,u,p,N,hS,hb,hu,hp,hn,hs,he⟩ := h
  exact ⟨S,hF,hA,hd,hD,b,u,p,N,hS,hb,hu,hp,hn,hs,fun x hx => he x (ht hx)⟩

variable {V : Type} [Field V] [Algebra K V] [Algebra ℂ V] [IsScalarTower ℂ K V]
    [Differential V] [DifferentialAlgebra K V]

/-- Adjoining a full determinant-one rank-two field preserves support. -/
theorem Covered.plane (h : Covered f s)
    (hc : ∀ x : E, x′ = 0 → ∃ c : ℂ, x = algebraMap K E (algebraMap ℂ K c))
    (B : Frame 2 V) (hB : FullSL B) (i : B.Extension →ₐ[K] E)
    (hi : ∀ x, i x′ = (i x)′) : Covered f (s ∪ Set.range i) := by
  obtain ⟨S,hF,hA,hd,hD,b,u,p,N,hS,hb,hu,hp,hn,hs,he⟩ := h
  have hV : Generated B.Extension := ⟨Fin 2,inferInstance,inferInstance,B.closed.system,
    B.closed.unit,B.closed.equation,B.closed.fraction B.closed_generates⟩
  obtain ⟨T,tF,tA,td,tD,c,j,k,hT,hc',hj,hk⟩ := composite hS hV b hb i hi
  have ht := induced_constants hc c hc'
  obtain ⟨r,hr,hr'⟩ := restriction hS hT ht j (differential_factor hb hc' hj)
  obtain ⟨q,hq,hq'⟩ := restriction hV hT ht k (differential_factor hi hc' hk)
  let P := p.comp r
  have hN : Supports P (N.comap r) := by
    intro σ
    obtain ⟨g,hg,hg'⟩ := hs σ
    obtain ⟨a,rfl⟩ := hr g
    exact ⟨a,hg,hg'⟩
  have hP : Function.Surjective P := by
    intro σ
    obtain ⟨a,_,ha⟩ := hN σ
    exact ⟨a,ha⟩
  have hqker := supports_plane P hP B hB q hq
  refine ⟨T,tF,tA,td,tD,c,j.comp u,P,N.comap r ⊓ q.ker,hT,hc',?_,?_,inferInstance,
    supports_inf P hP _ _ hN hqker,?_⟩
  · intro x
    rw [AlgHom.comp_apply,hj,hu]
  · intro a x
    change j (u ((p (r a)).val x)) = a.val (j (u x))
    rw [hp,hr']
  · rintro x (hx | ⟨y,rfl⟩)
    · obtain ⟨y,rfl,hy⟩ := he x hx
      refine ⟨j y,hj y,fun a ha => ?_⟩
      rw [← hr',hy _ ha.1]
    · refine ⟨k y,hk y,fun a ha => ?_⟩
      rw [← hq',show q a = 1 from ha.2]
      rfl

omit [DifferentialAlgebra K E] in
theorem Covered.independent {ι : Type} (h : Covered f s)
    (X : ι → E) (hX : AlgebraicIndependent K X) (hx : ∀ i, X i ∈ s) :
    AlgebraicIndependent K (Sum.elim
      (fun p : Fin 3 × Fin 4 => f (FifthCompanionJets.allTuple p)) X) := by
  obtain ⟨S,hF,hA,hd,hD,b,u,p,N,hS,hb,hu,hp,hn,hs,he⟩ := h
  choose y hy hy' using fun i => he _ (hx i)
  let Q := IntermediateField.adjoin K (Set.range y)
  let : Algebra K Q := Q.toSubalgebra.algebra
  let : Algebra Q S := Q.toAlgebra
  let : IsScalarTower K Q S := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let : Algebra ℂ S := ((algebraMap K S).comp (algebraMap ℂ K)).toAlgebra
  let : IsScalarTower ℂ K S := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hf : AlgebraicIndependent Q
      (fun p : Fin 3 × Fin 4 => u (FifthCompanionJets.allTuple p)) := by
    apply FifthCompanionRelativeOrbit.twelve_independent u
    intro σ
    obtain ⟨g,hg,hg'⟩ := hs σ
    have hfix (x : S) (hx : x ∈ Q) : g.val x = x := by
      induction hx using IntermediateField.adjoin_induction with
      | mem x hx =>
        obtain ⟨i,rfl⟩ := hx
        exact hy' i g hg
      | algebraMap a => exact g.val.commutes a
      | add x y _ _ hx hy => rw [map_add,hx,hy]
      | mul x y _ _ hx hy => rw [map_mul,hx,hy]
      | inv x _ hx => rw [map_inv₀,hx]
    let τ : S ≃ₐ[Q] S := { g.val.toRingEquiv with commutes' := fun x => hfix x x.prop }
    refine ⟨τ,fun x => ?_⟩
    change g.val (u x) = _
    rw [← hp,hg']
  have hY : AlgebraicIndependent K y := by
    apply AlgebraicIndependent.of_comp b
    rwa [show b ∘ y = X from funext hy]
  have hsum := hY.sumElim_of_tower (S := Q)
    (y := fun p : Fin 3 × Fin 4 => u (FifthCompanionJets.allTuple p))
    (by rintro _ ⟨i,rfl⟩; exact ⟨⟨_,IntermediateField.subset_adjoin K _ ⟨i,rfl⟩⟩,rfl⟩) hf
  convert hsum.map' (f := b) b.injective using 1
  funext i
  cases i with
  | inl p => exact (hu _).symm
  | inr i => exact (hy _).symm

end
end BinomialPowerSums.JetExtension
