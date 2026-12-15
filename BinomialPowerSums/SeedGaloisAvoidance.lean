import BinomialPowerSums.SeedGaloisOrbit

/-!
# Symplectic generation from unipotent irreducibility

An irreducible action of the unipotent elements makes each nonempty
hyperplane complement in the orbit span. This produces the three axes
test, and a single transvection subgroup suffices for the full group.
-/

namespace BinomialPowerSums.UnipotentOrbit

open Polynomial Module
noncomputable section
variable {V : Type*} [AddCommGroup V] [Module ℂ V]
set_option maxHeartbeats 500000

open SymplecticTransvectionClosure SymplecticTransvectionGeneration

variable (G : Subgroup (V ≃ₗ[ℂ] V))

def Stable (W : Submodule ℂ V) : Prop :=
  ∀ u ∈ G, Unipotent u → ∀ x ∈ W, u x ∈ W

def Irreducible : Prop := ∀ W : Submodule ℂ V, Stable G W → W = ⊥ ∨ W = ⊤

theorem spans (hir : Irreducible G) (s : Set V) (hst : ∀ g ∈ G, ∀ x ∈ s, g x ∈ s)
    (hne : ∃ x ∈ s, x ≠ 0) (L : List (V →ₗ[ℂ] ℂ)) (hL : ∀ f ∈ L, f ≠ 0) :
    Submodule.span ℂ (away s L) = ⊤ := by
  have aux (T : List (V →ₗ[ℂ] ℂ)) (hT : ∃ x ∈ away s T, x ≠ 0) :
      Submodule.span ℂ (away s T) = ⊤ := by
    refine (hir _ (fun _ ug hu => span_stable G s hst ug hu T)).resolve_left ?_
    intro he
    obtain ⟨x,hx,hx0⟩ := hT
    have hm : x ∈ Submodule.span ℂ (away s T) := Submodule.subset_span hx
    rw [he,Submodule.mem_bot] at hm
    exact hx0 hm
  induction L with
  | nil =>
    apply aux
    simpa [away] using hne
  | cons f L ih =>
    have ht := ih (fun a ha => hL a (List.mem_cons_of_mem f ha))
    obtain ⟨x,hx,hfx⟩ : ∃ x ∈ away s L, f x ≠ 0 := by
      by_contra! h
      have he : Submodule.span ℂ (away s L) ≤ f.ker := Submodule.span_le.mpr h
      rw [ht,top_le_iff,LinearMap.ker_eq_top] at he
      exact hL f List.mem_cons_self he
    refine aux _ ⟨x,⟨hx.1,?_⟩,fun h => hfx (by rw [h,map_zero])⟩
    simpa only [List.forall_mem_cons] using And.intro hfx hx.2

theorem avoids (hir : Irreducible G) (s : Set V) (hst : ∀ g ∈ G, ∀ x ∈ s, g x ∈ s)
    (hne : ∃ x ∈ s, x ≠ 0) (L : List (V →ₗ[ℂ] ℂ)) (hL : ∀ f ∈ L, f ≠ 0) :
    ∃ a ∈ s, ∀ f ∈ L, f a ≠ 0 := by
  have ht := spans G hir s hst hne L hL
  by_contra h
  have he : away s L = ∅ := Set.eq_empty_of_forall_notMem fun x hx => h ⟨x,hx.1,hx.2⟩
  obtain ⟨x,_,hx⟩ := hne
  have hm : x ∈ Submodule.span ℂ (away s L) := by rw [ht]; trivial
  rw [he,Submodule.span_empty,Submodule.mem_bot] at hm
  exact hx hm

theorem symplectic [FiniteDimensional ℂ V] (hir : Irreducible G)
    (B : LinearMap.BilinForm ℂ V) (ha : B.IsAlt) (hn : B.Nondegenerate)
    (hinv : ∀ g ∈ G, ∀ x y, B (g x) (g y) = B x y)
    (hax : ∃ v : V, v ≠ 0 ∧ Axis B ha G v) (e : V ≃ₗ[ℂ] V) :
    e ∈ G ↔ ∀ x y, B (e x) (e y) = B x y := by
  refine ⟨hinv e,isometry_mem B ha hn G (all_axes_of_avoidance B ha G hn ?_) e⟩
  intro x y z hx hy hz
  have hne (v : V) (hv : v ≠ 0) : B.flip v ≠ 0 :=
    fun h => hv (hn.2 v fun w => LinearMap.congr_fun h w)
  have ht : ∀ f ∈ [B.flip x,B.flip y,B.flip z], f ≠ 0 := by
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,
      and_true]
    exact ⟨hne x hx,hne y hy,hne z hz⟩
  obtain ⟨v,hv,he⟩ := hax
  obtain ⟨a,haA,haL⟩ := avoids G hir {v | Axis B ha G v}
    (fun g hg _ hw => conjugate_axis B ha G g hg (hinv g hg) hw) ⟨v,he,hv⟩ _ ht
  exact ⟨a,haA,haL _ (by simp : B.flip x ∈ _),haL _ (by simp : B.flip y ∈ _),
    haL _ (by simp : B.flip z ∈ _)⟩

end
end BinomialPowerSums.UnipotentOrbit
