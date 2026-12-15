import BinomialPowerSums.JetExtensionRational

/-!
# Stability of the relative fifth action under iterated primitives

After separating the simple factors the full affine fifth action is
preserved by adjoining primitives of fixed elements. In the algebraic
case the action on a primitive is by translations. Passing to the kernel
of this abelian character preserves the fifth action by perfectness.
In the transcendental case the group acts coefficientwise.
-/

namespace BinomialPowerSums.JetExtension

open SeedGalois
open FifthComplex (K)
open scoped Differential RatFunc
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] FifthComplex.parameter FifthCompanionField.baseAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 16000

local notation "F" => FifthCompanionField.Extension
local notation "Aut" => FifthCompanionGalois.Automorphism

variable {E : Type} [Field E] [Algebra K E] [Differential E]
    {f : F →ₐ[K] E} {s : Set E}

/-- A full group of fifth actions fixing a set of coefficients in an
embedded differential field. No generation hypothesis is needed. -/
def Controlled (f : F →ₐ[K] E) (s : Set E) : Prop :=
  ∃ (S : Type) (_ : Field S) (_ : Algebra K S) (_ : Differential S)
    (b : S →ₐ[K] E) (u : F →ₐ[K] S) (G : Type) (_ : Group G)
    (ρ : G →* automorphisms S) (p : G →* Aut),
    (∀ x, b x′ = (b x)′) ∧ (∀ x, b (u x) = f x) ∧
    (∀ g x, u ((p g).val x) = (ρ g).val (u x)) ∧ Function.Surjective p ∧
    ∀ x ∈ s, ∃ y : S, b y = x ∧ ∀ g, (ρ g).val y = y

theorem Covered.controlled (h : Covered f s) : Controlled f s := by
  obtain ⟨S,hF,hA,hd,hD,b,u,p,N,hS,hb,hu,hp,hn,hs,he⟩ := h
  refine ⟨S,hF,hA,hd,b,u,N,inferInstance,N.subtype,p.comp N.subtype,hb,hu,
    fun a => hp a.val,?_,?_⟩
  · intro σ
    obtain ⟨g,hg,hg'⟩ := hs σ
    exact ⟨⟨g,hg⟩,hg'⟩
  · intro x hx
    obtain ⟨y,hy,hy'⟩ := he x hx
    exact ⟨y,hy,fun g => hy' g.val g.prop⟩

theorem Controlled.mono {t : Set E} (h : Controlled f s) (ht : t ⊆ s) : Controlled f t := by
  obtain ⟨S,hF,hA,hd,b,u,G,hG,ρ,p,hb,hu,hp,hs,he⟩ := h
  exact ⟨S,hF,hA,hd,b,u,G,hG,ρ,p,hb,hu,hp,hs,fun x hx => he _ (ht hx)⟩

theorem Controlled.adjoin (h : Controlled f s) :
    Controlled f (IntermediateField.adjoin K s : Set E) := by
  obtain ⟨S,hF,hA,hd,b,u,G,hG,ρ,p,hb,hu,hp,hs,he⟩ := h
  refine ⟨S,hF,hA,hd,b,u,G,hG,ρ,p,hb,hu,hp,hs,?_⟩
  intro x hx
  change x ∈ IntermediateField.adjoin K s at hx
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx => exact he _ hx
  | algebraMap a =>
    exact ⟨algebraMap K S a,b.commutes a,fun g => (ρ g).val.commutes a⟩
  | add x y _ _ hx hy =>
    obtain ⟨x,rfl,hx⟩ := hx
    obtain ⟨y,rfl,hy⟩ := hy
    exact ⟨x+y,map_add _ _ _,fun g => by rw [map_add,hx,hy]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨x,rfl,hx⟩ := hx
    obtain ⟨y,rfl,hy⟩ := hy
    exact ⟨x*y,map_mul _ _ _,fun g => by rw [map_mul,hx,hy]⟩
  | inv x _ hx =>
    obtain ⟨x,rfl,hx⟩ := hx
    exact ⟨x⁻¹,map_inv₀ _ _,fun g => by rw [map_inv₀,hx]⟩

theorem Controlled.derivatives (h : Controlled f s) :
    Controlled f {x : E | ∃ y ∈ s, ∃ n : ℕ, Differential.deriv^[n] y = x} := by
  obtain ⟨S,hF,hA,hd,b,u,G,hG,ρ,p,hb,hu,hp,hs,he⟩ := h
  refine ⟨S,hF,hA,hd,b,u,G,hG,ρ,p,hb,hu,hp,hs,?_⟩
  rintro _ ⟨x,hx,n,rfl⟩
  induction n with
  | zero => exact he x hx
  | succ n ih =>
    obtain ⟨y,hy,hy'⟩ := ih
    refine ⟨y′,?_,fun g => ?_⟩
    · rw [Function.iterate_succ_apply',hb,hy]
    · rw [← (ρ g).prop,hy']

variable (hc : ∀ x : E, x′ = 0 → ∃ c : ℂ, x = algebraMap K E (algebraMap ℂ K c))

section
variable {S G : Type} [Field S] [Algebra K S] [Differential S] [Group G]
    (ρ : G →* automorphisms S) (p : G →* Aut)
    (hS : ∀ x : S, x′ = 0 → ∃ c : ℂ, x = algebraMap K S (algebraMap ℂ K c))

include hS in
theorem primitive_stabilizer (hs : Function.Surjective p) (z : S)
    (hz : ∀ g, (ρ g).val z′ = z′) :
    ∃ N : Subgroup G, Supports p N ∧ ∀ g ∈ N, (ρ g).val z = z := by
  have hconst (g h : G) :
      (ρ g).val ((ρ h).val z - z) = (ρ h).val z - z := by
    obtain ⟨c,hc'⟩ := hS ((ρ h).val z - z)
      (by rw [map_sub,(ρ h).prop,hz,sub_self])
    rw [hc',(ρ g).val.commutes]
  let d : G →* Multiplicative S :=
    { toFun := fun g => Multiplicative.ofAdd ((ρ g).val z - z)
      map_one' := by
        rw [map_one]
        change Multiplicative.ofAdd (z-z) = _
        rw [sub_self]; rfl
      map_mul' := by
        intro g h
        rw [map_mul]
        change Multiplicative.ofAdd ((ρ g).val ((ρ h).val z) - z) =
          Multiplicative.ofAdd (((ρ g).val z - z) + ((ρ h).val z - z))
        congr 1
        have he := hconst g h
        rw [map_sub] at he
        rw [← he]
        abel }
  have ht : Supports p ⊤ := by
    intro σ
    obtain ⟨g,hg⟩ := hs σ
    exact ⟨g,trivial,hg⟩
  refine ⟨d.ker,supports_commutators p hs ⊤ ⊤ d.ker ht ht ?_,?_⟩
  · intro a _ b _
    rw [MonoidHom.mem_ker,map_mul,map_mul,map_mul,map_inv,map_inv]
    rw [mul_right_comm,mul_inv_cancel_right,mul_inv_cancel]
  · intro g hg
    exact sub_eq_zero.mp (show (ρ g).val z - z = 0 from congrArg Multiplicative.toAdd
      (show d g = 1 from hg))

end

attribute [local instance 2300] rationalAlgebra

include hc in
theorem Controlled.primitive (h : Controlled f s) (x : E) (hx : x′ ∈ s) :
    Controlled f (insert x s) := by
  obtain ⟨S,hF,hA,hd,b,u,G,hG,ρ,p,hb,hu,hp,hs,he⟩ := h
  obtain ⟨a,ha,ha'⟩ := he _ hx
  let : Algebra S E := b.toRingHom.toAlgebra
  let : DifferentialAlgebra S E := ⟨fun x => (hb x).symm⟩
  let : CharZero S := charZero_of_injective_algebraMap (algebraMap K S).injective
  by_cases ht : IsAlgebraic S x
  · obtain ⟨z,hz⟩ := primitive_trace ht a ha.symm
    obtain ⟨c,hc'⟩ := hc (x - b z) (by rw [map_sub,← hb,hz,ha,sub_self])
    let y := z + algebraMap K S (algebraMap ℂ K c)
    have hy : b y = x := by
      rw [show y = _ from rfl,map_add,b.commutes,← hc']
      abel
    have hy' : y′ = a := by
      apply b.injective
      change b y′ = b a
      rw [hb,hy,ha]
    obtain ⟨N,hN,hN'⟩ := primitive_stabilizer ρ p (induced_constants hc b hb) hs y
      (fun g => by rw [hy',ha'])
    refine ⟨S,hF,hA,hd,b,u,N,inferInstance,ρ.comp N.subtype,p.comp N.subtype,
      hb,hu,fun g => hp g.val,?_,?_⟩
    · intro σ
      obtain ⟨g,hg,hg'⟩ := hN σ
      exact ⟨⟨g,hg⟩,hg'⟩
    · rintro w (rfl|hw)
      · exact ⟨y,hy,fun g => hN' g.val g.prop⟩
      · obtain ⟨v,hv,hv'⟩ := he w hw
        exact ⟨v,hv,fun g => hv' g.val⟩
  · let : Differential (RatFunc S) := FormalLog.differential S a
    let e : RatFunc S →ₐ[K] E :=
      { evaluate x ht with commutes' := fun k =>
          (evaluate_inc x ht (algebraMap K S k)).trans (b.commutes k) }
    let j : S →ₐ[K] RatFunc S := rationalInclusion
    let R := rationalAction ρ a ha'
    have he' (y : S) : e (j y) = b y := evaluate_inc x ht y
    have hj (g : G) (y : S) : (R g).val (j y) = j ((ρ g).val y) :=
      coefficientAction_inc (ρ g) y
    refine ⟨RatFunc S,inferInstance,inferInstance,inferInstance,e,j.comp u,G,hG,R,p,
      evaluate_differential x ht a ha.symm,?_,?_,hs,?_⟩
    · intro y
      rw [AlgHom.comp_apply,he',hu]
    · intro g y
      rw [AlgHom.comp_apply,AlgHom.comp_apply,hj,hp]
    · rintro w (rfl|hw)
      · exact ⟨RatFunc.X,evaluate_x _ ht,fun g => coefficientAction_x (ρ g)⟩
      · obtain ⟨v,hv,hv'⟩ := he w hw
        exact ⟨j v,(he' v).trans hv,fun g => by rw [hj,hv']⟩

theorem Controlled.independent {ι : Type} (h : Controlled f s)
    (X : ι → E) (hX : AlgebraicIndependent K X) (hx : ∀ i, X i ∈ s) :
    AlgebraicIndependent K (Sum.elim
      (fun p : Fin 3 × Fin 4 => f (FifthCompanionJets.allTuple p)) X) := by
  obtain ⟨S,hF,hA,hd,b,u,G,hG,ρ,p,hb,hu,hp,hs,he⟩ := h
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
    obtain ⟨g,hg'⟩ := hs σ
    have hfix (x : S) (hx : x ∈ Q) : (ρ g).val x = x := by
      induction hx using IntermediateField.adjoin_induction with
      | mem x hx =>
        obtain ⟨i,rfl⟩ := hx
        exact hy' i g
      | algebraMap a => exact (ρ g).val.commutes a
      | add x y _ _ hx hy => rw [map_add,hx,hy]
      | mul x y _ _ hx hy => rw [map_mul,hx,hy]
      | inv x _ hx => rw [map_inv₀,hx]
    let τ : S ≃ₐ[Q] S := { (ρ g).val.toRingEquiv with commutes' := fun x => hfix x x.prop }
    refine ⟨τ,fun x => ?_⟩
    change (ρ g).val (u x) = _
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
