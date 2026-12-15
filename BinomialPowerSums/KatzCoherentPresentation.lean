import BinomialPowerSums.KatzCoherentSectionMap

/-!
# Finite presentations by sums of twists

The local construction on each generator is summed over the finite set
of vertices and their generators. Surjectivity on all intersections
follows from surjectivity on vertices by inverting the new coordinate.
-/

namespace BinomialPowerSums.KatzCoherent

open Finset KatzTwist
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 8000

variable {σ R : Type} [Fintype σ] [LinearOrder σ] [CommRing R]
variable {F G : Presheaf σ R} {s t : Finset σ} {a b : σ → ℤ} {i j : σ}

variable {I : Type} [Fintype I] {D : I → Presheaf σ R}

namespace Presheaf

def sumMap (p : ∀ k, Hom (D k) G) : Hom (prod D) G where
  app s :=
    { toFun := fun x => ∑ k, (p k).app s (x k)
      map_add' := by
        intro x y
        change (∑ k, (p k).app s (x k + y k)) = _
        simp only [map_add,sum_add_distrib]
      map_smul' := by
        intro a x
        change (∑ k, (p k).app s (a • x k)) = _
        simp only [map_smul,smul_sum,RingHom.id_apply] }
  natural := by
    intro s t h x
    change ∑ k, (p k).app t ((D k).res h (x k)) = G.res h (∑ k, (p k).app s (x k))
    rw [map_sum]
    exact sum_congr rfl fun k _ => (p k).natural h _

omit [LinearOrder σ] [Fintype σ] in
theorem range_le_sumMap (p : ∀ k, Hom (D k) G) (k : I) (s : Finset σ) :
    LinearMap.range ((p k).app s) ≤ LinearMap.range ((sumMap p).app s) := by
  classical
  rintro _ ⟨x,rfl⟩
  let y : (prod D).M s := Pi.single k x
  refine ⟨y,?_⟩
  change ∑ l, (p l).app s (y l) = _
  rw [sum_eq_single k]
  · rw [show y k = x from Pi.single_eq_same _ _]
  · intro l _ hl
    rw [show y l = 0 from Pi.single_eq_of_ne hl _,map_zero]
  · simp

end Presheaf

namespace Action
variable {A : Action F} {B : Action G} {f : Presheaf.Hom F G}

omit [LinearOrder σ] in
theorem sumMap_compatible {E : ∀ k, Action (D k)} {p : ∀ k, Presheaf.Hom (D k) G}
    (hp : ∀ k, (E k).Compatible B (p k)) :
    (prod E).Compatible B (Presheaf.sumMap p) := by
  intro s a ha x
  change ∑ k, (p k).app s ((E k).act s a (x k)) = B.act s a (∑ k, (p k).app s (x k))
  rw [map_sum]
  exact sum_congr rfl fun k _ => hp k ha _

omit [LinearOrder σ] in
theorem surjective_at_vertex (hf : A.Compatible B f) (j : σ) (u : Finset (G.M {j}))
    (hu : B.Generated {j} u = ⊤) (h : ∀ x ∈ u, x ∈ LinearMap.range (f.app {j})) :
    Function.Surjective (f.app {j}) := by
  apply LinearMap.range_eq_top.mp
  apply top_unique
  rw [←hu]
  apply Submodule.span_le.mpr
  rintro _ ⟨x,hx,w,hw,rfl⟩
  obtain ⟨y,rfl⟩ := h _ hx
  exact ⟨_,hf hw y⟩

theorem surjective_of_vertices (hB : B.Coherent) (hf : A.Compatible B f)
    (h : ∀ j, Function.Surjective (f.app {j})) (s : Finset σ) :
    Function.Surjective (f.app s) := by
  induction s using Finset.induction_on with
  | empty =>
    intro x
    exact ⟨0,(map_zero _).trans (hB.empty x).symm⟩
  | insert j s _ ih =>
    rcases s.eq_empty_or_nonempty with rfl | ⟨i,hi⟩
    · exact h j
    intro x
    obtain ⟨n,z,hz⟩ := hB.extend hi j x
    obtain ⟨y,hy⟩ := ih z
    have hji := (admissible_ratio (mem_insert_self j s) i).nsmul n
    have hij := (admissible_ratio (subset_insert j s hi) j).nsmul n
    refine ⟨A.act _ (n • ratio j i) (F.res (subset_insert j s) y),?_⟩
    rw [hf hji,f.natural,hy,hz,←B.add hji hij,←smul_add,ratio_add,ratio_self,smul_zero,B.one]

/-- A finite sum of twists mapping onto a coherent module on all patches. -/
theorem presentation (hB : B.Coherent) :
    ∃ (I : Type) (_ : Fintype I) (d : I → ℤ)
      (f : Presheaf.Hom (Presheaf.prod (fun k => twist R σ (d k))) G),
      (prod (fun k => twistAction R σ (d k))).Compatible B f ∧
      ∀ s, Function.Surjective (f.app s) := by
  classical
  choose u hu using hB.fg
  let J := Σ i, ↥(u i)
  choose d p hp he using fun k : J => twist_through_point hB k.1 k.2.val
  let f := Presheaf.sumMap p
  have hf : (prod (fun k => twistAction R σ (d k))).Compatible B f := sumMap_compatible hp
  refine ⟨J,inferInstance,d,f,hf,surjective_of_vertices hB hf ?_⟩
  intro j
  apply surjective_at_vertex hf j (u j) (hu j)
  intro x hx
  exact Presheaf.range_le_sumMap p ⟨j,⟨x,hx⟩⟩ _ (he ⟨j,⟨x,hx⟩⟩)

end Action

end
end BinomialPowerSums.KatzCoherent
