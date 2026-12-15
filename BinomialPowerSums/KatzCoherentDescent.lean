import BinomialPowerSums.KatzCoherentMaps
import Mathlib.Data.Fintype.Pi
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Descending induction for coherent Čech cohomology

An elementary connecting-map argument transfers finiteness from a
presentation to its target. The next syzygy enters one degree higher.
-/

namespace BinomialPowerSums.KatzCoherent

open Finset KatzTwist
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 8000

variable {σ R : Type} [CommRing R]

/-- Lift the part of a finitely generated module that lies in a given image. -/
private theorem lift_fg [IsNoetherianRing R] {B D : Type}
    [AddCommGroup B] [Module R B] [AddCommGroup D] [Module R D]
    (d : B →ₗ[R] D) (T : Submodule R D) (hT : T.FG) :
    ∃ U : Submodule R B, U.FG ∧ ∀ b, d b ∈ T → ∃ u ∈ U, d u = d b := by
  classical
  let N := T ⊓ LinearMap.range d
  have hNT : N ≤ T := inf_le_left
  have : Module.Finite R T := Module.Finite.iff_fg.mpr hT
  have hn : Module.Finite R N :=
    Module.Finite.of_injective (Submodule.inclusion hNT) (Submodule.inclusion_injective hNT)
  obtain ⟨s,hs⟩ := Module.Finite.iff_fg.mp hn
  have h : ∀ i : s, ∃ b, d b = i.val := by
    intro i
    have hi : i.val ∈ N := hs ▸ (Submodule.subset_span (R := R) (s := (s : Set D)) i.prop)
    exact hi.2
  choose b hb using h
  let U := Submodule.span R (Set.range b)
  have hN : N ≤ U.map d := by
    rw [←hs]
    apply Submodule.span_le.mpr
    intro i hi
    exact ⟨b ⟨i,hi⟩, Submodule.subset_span (Set.mem_range_self _),hb ⟨i,hi⟩⟩
  exact ⟨U,Submodule.fg_span (Set.finite_range b),fun z hz => hN ⟨hz,z,rfl⟩⟩

namespace Presheaf
variable [LinearOrder σ] {F G : Presheaf σ R}

theorem small_of_surjective [IsNoetherianRing R] (n : ℕ) (f : Hom F G)
    (hf : ∀ s, Function.Surjective (f.app s))
    (hF : F.Small n) (hK : f.ker.Small (n+1)) : G.Small n := by
  classical
  obtain ⟨tf, hf'⟩ := hF
  obtain ⟨tk, hk⟩ := hK
  have htf := Submodule.fg_span (R := R) tf.finite_toSet
  have htk := Submodule.fg_span (R := R) tk.finite_toSet
  obtain ⟨U,hU,hu⟩ := lift_fg (F.d (n+1)) _ (htk.map (f.incl.chain (n+2)))
  obtain ⟨s,hs⟩ := (hU.sup htf).map (f.chain (n+1))
  refine ⟨s, ?_⟩
  intro z hz
  obtain ⟨b,hb⟩ := f.surjective hf (n+1) z
  obtain ⟨a,ha⟩ := (f.exact (n+2) (F.d (n+1) b)).mp (by rw [f.commute,hb,hz])
  have hda : f.ker.d (n+2) a = 0 := by
    apply f.injective (n+3)
    rw [f.incl.commute,ha,F.square,map_zero]
  obtain ⟨yk,hyk,v,hv⟩ := hk a hda
  have hv' : f.chain (n+1) (f.incl.chain (n+1) v) = 0 :=
    (f.exact _ _).mpr ⟨v,rfl⟩
  let c := b - f.incl.chain (n+1) v
  obtain ⟨u,hu,hdu⟩ := hu c ⟨yk,hyk,by
    dsimp [c]
    rw [map_sub,←f.incl.commute,hv,map_sub,ha]
    abel⟩
  obtain ⟨w,hw,q,hq⟩ := hf' (c-u) (by rw [map_sub,hdu,sub_self])
  refine ⟨f.chain (n+1) (u+w),?_,f.chain n q,?_⟩
  · rw [hs]
    exact ⟨u+w, Submodule.add_mem_sup hu hw,rfl⟩
  · rw [←f.commute,hq]
    dsimp [c]
    rw [map_sub,map_sub,map_sub,hb,hv',map_add]
    abel

theorem small_prod {I : Type} [Fintype I] (A : I → Presheaf σ R)
    (n : ℕ) (h : ∀ i, (A i).Small n) : (prod A).Small n := by
  classical
  choose t ht using h
  let U (i : I) := Submodule.span R (t i : Set ((A i).C (n+1)))
  have : ∀ i, Module.Finite R (U i) := fun i =>
    Module.Finite.iff_fg.mpr (Submodule.fg_span (t i).finite_toSet)
  let pack : (∀ i, U i) →ₗ[R] (prod A).C (n+1) :=
    { toFun := fun y s i => (y i).val s
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  obtain ⟨s,hs⟩ := Module.Finite.iff_fg.mp (Module.Finite.range pack)
  refine ⟨s, ?_⟩
  intro x hx
  have lift : ∀ i, ∃ y : U i, ∃ w, (A i).d n w = (proj A i).chain (n+1) x - y.val := by
    intro i
    obtain ⟨y,hy,w,hw⟩ := ht i ((proj A i).chain (n+1) x) (by
      rw [←(proj A i).commute,hx,map_zero])
    exact ⟨⟨y,hy⟩,w,hw⟩
  choose y w hw using lift
  let b : (prod A).C n := fun s i => w i s
  refine ⟨pack y,by rw [hs]; exact ⟨y,rfl⟩,b,?_⟩
  funext s i
  exact congrFun (((proj A i).commute n b).trans (hw i)) s

variable [Fintype σ]

theorem small_above (F : Presheaf σ R) (n : ℕ) (h : Fintype.card σ ≤ n) : F.Small n := by
  refine ⟨∅,fun x _ => ⟨0,Submodule.zero_mem _,0,?_⟩⟩
  funext s
  exact False.elim ((Nat.not_succ_le_self n) (by rw [←show s.val.card = n.succ from s.prop]; exact (card_le_univ s.val).trans h))

/-- A class of diagrams admitting presentations by cohomologically finite
diagrams with kernel in the same class has finite cohomology in every degree. -/
theorem small_by_syzygies [IsNoetherianRing R] (P : Presheaf σ R → Prop)
    (resolve : ∀ G, P G → ∃ F, ∃ f : Hom F G, (∀ s, Function.Surjective (f.app s)) ∧
      (∀ n, F.Small n) ∧ P f.ker)
    (G : Presheaf σ R) (hG : P G) (n : ℕ) : G.Small n := by
  induction k : Fintype.card σ - n generalizing G n with
  | zero => exact G.small_above n (by omega)
  | succ k ih =>
    obtain ⟨F,f,hf,hF,hK⟩ := resolve G hG
    apply small_of_surjective n f hf (hF n)
    exact ih _ hK _ (by omega)

end Presheaf

end
end BinomialPowerSums.KatzCoherent
