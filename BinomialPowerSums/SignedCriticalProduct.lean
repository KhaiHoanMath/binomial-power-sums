import BinomialPowerSums.JetProductTheorems

/-!
# The simultaneous homogeneous differential Galois group in §12

Restriction to the individual generated solution fields gives an
isomorphism with the product of their differential automorphism
groups. Existence follows from the independently supported elements,
and uniqueness from generation of the compositum by the given fields.
-/

namespace BinomialPowerSums.JetProduct

open Set SeedGalois CompanionJets
open FifthComplex (K)
open scoped Differential RatFunc
noncomputable section
attribute [local instance] FifthComplex.parameter
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 10000

section Abstract

variable {E : Type} [Field E] [Algebra K E] [Differential E] [DifferentialAlgebra K E]
  {I : Type} [Finite I] {F : I → IntermediateField K E}
local notation "M" => join F univ

omit [DifferentialAlgebra K E] in
theorem IndependentActions.joint_top (hs : IndependentActions F)
    (hf : ∀ i x, x ∈ F i → x′ ∈ F i) (hm : ∀ x ∈ M, x′ ∈ M) :
    joint F hf hm = ⊤ := by
  classical
  let := Fintype.ofFinite I
  apply top_le_iff.mp
  intro u _
  rw [← Finset.noncommProd_mulSingle u]
  apply Subgroup.noncommProd_mem
  intro i _
  obtain ⟨g,hg,hi,hj⟩ := hs i (u i).val (u i).prop
  refine ⟨g,hg,fun j x => ?_⟩
  by_cases h : i = j
  · subst j
    rw [Pi.mulSingle_eq_same]
    exact hi x
  rw [Pi.mulSingle_eq_of_ne (Ne.symm h)]
  exact hj j h x

theorem PV.product_equiv (hf : ∀ i, PV (F i))
    (hc : ∀ x : E, x′ = 0 → ∃ c : ℂ, x = algebraMap K E (algebraMap ℂ K c))
    (hs : IndependentActions F) :
    ∃ φ : compatibles (M) (PV.join hf).stable ≃* (∀ i, compatibles (F i) (hf i).stable),
      ∀ g i x, g.val (inc F i x) = inc F i ((φ g i).val x) := by
  let a (i) := (hf i).stable
  let b := (PV.join hf).stable
  let G := compatibles (M) b
  have hr (g : G) : ∃ u, induces F a g.val u := by
    obtain ⟨u,_,hu⟩ := joint_mem F a b
      (fun g hg i => ((hf i).restriction (PV.join hf) hc (le_join (mem_univ i))).1 g hg) g.prop
    exact ⟨u,hu⟩
  choose v hv using hr
  let f : G →* (∀ i, component F a i) :=
    { toFun := v
      map_one' := by
        funext i
        apply Subtype.ext
        apply AlgEquiv.ext
        intro x
        exact (inc F i).injective (hv 1 i x).symm
      map_mul' := by
        intro g k
        funext i
        apply Subtype.ext
        apply AlgEquiv.ext
        intro x
        apply (inc F i).injective
        change inc F i ((v (g*k) i).val x) = inc F i ((v g i).val ((v k i).val x))
        rw [← hv,← hv]
        change g.val (k.val (inc F i x)) = _
        rw [hv k i] }
  have hb : Function.Bijective f := by
    constructor
    · intro g k hk
      change v g = v k at hk
      apply Subtype.ext
      apply AlgEquiv.ext
      intro x
      apply join_agree (A:=inside F) (t:=univ) g.val k.val _ x
      · rw [complete]; trivial
      intro i _ y hy
      obtain ⟨z,rfl⟩ := (inside_range F i y).mp hy
      rw [hv g i,hv k i,hk]
    · intro u
      have hu : u ∈ joint F a b := by rw [hs.joint_top]; trivial
      obtain ⟨g,hg,he⟩ := hu
      refine ⟨⟨g,hg⟩,funext fun i => Subtype.ext (AlgEquiv.ext fun x => ?_)⟩
      exact (inc F i).injective ((hv ⟨g,hg⟩ i x).symm.trans (he i x))
  exact ⟨MulEquiv.ofBijective f hb,hv⟩

end Abstract

open FifthComplex SeedJordan

attribute [local instance] signedAlgebra signedDifferential signedDifferentialAlgebra signedTower
attribute [local instance 2300] signedModule
attribute [local instance 2301] signedSMul

/-- For any finite collection of labels, every tuple of differential
automorphisms extends uniquely to their homogeneous compositum. -/
theorem homogeneous_product (t : Set Label) [Finite t] :
    ∃ φ : compatibles (join (family t) univ) (PV.join (F:=family t) (fun i => PV.factor i.val)).stable ≃*
      (∀ i : t, compatibles (family t i) (PV.factor i.val).stable),
      ∀ g i x, g.val (inc (family t) i x) = inc (family t) i ((φ g i).val x) := by
  have hc (x : E) (hx : x′ = 0) : ∃ c : ℂ, x = algebraMap K E (algebraMap ℂ K c) := by
    obtain ⟨c,h⟩ := (constants x).mp hx
    exact ⟨c,h.trans (IsScalarTower.algebraMap_apply ℂ K E c)⟩
  exact PV.product_equiv (F:=family t) (fun i => PV.factor i.val) hc
    (independent_actions t (toFinite _))

end
end BinomialPowerSums.JetProduct
