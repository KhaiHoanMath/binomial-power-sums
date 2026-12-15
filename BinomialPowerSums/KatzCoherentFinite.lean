import BinomialPowerSums.KatzCoherentPresentation
import BinomialPowerSums.KatzCoherentDescent
import BinomialPowerSums.KatzTwistFinite

/-!
# Finiteness of ordered Čech cohomology for coherent chart diagrams

Let R be a Noetherian ring. On the standard projective affine charts,
a diagram of modules finite over the vertex coordinate rings and
localizing along all coordinate ratios has finite R-module cohomology
in every degree. The theorem also applies to modules supported on a
closed subscheme. No flatness, torsion-freeness or injectivity of
restriction is required.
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


theorem Action.Coherent.small [IsNoetherianRing R] {A : Action F}
    (hA : A.Coherent) (n : ℕ) : F.Small n := by
  refine Presheaf.small_by_syzygies (fun H => ∃ B : Action H, B.Coherent)
    ?_ F ⟨A,hA⟩ n
  rintro H ⟨B,hB⟩
  obtain ⟨I,_,d,f,hf,hs⟩ := Action.presentation hB
  have h := Action.coherent_prod (fun k => twistAction R σ (d k))
    (fun k => coherent_twist R σ (d k))
  exact ⟨_,f,hs,fun m => Presheaf.small_prod _ _ (fun k => small_twist R σ (d k) m),
    _,Action.coherent_ker h hB hf⟩

namespace Presheaf
variable (F : Presheaf σ R) (n : ℕ)

/-- Cohomology as the image of closed cochains in cochains modulo boundaries. -/
def classes : Submodule R (F.C (n+1) ⧸ LinearMap.range (F.d n)) :=
  (LinearMap.ker (F.d (n+1))).map (LinearMap.range (F.d n)).mkQ

def classOf : LinearMap.ker (F.d (n+1)) →ₗ[R] F.classes n :=
  ((LinearMap.range (F.d n)).mkQ.comp (LinearMap.ker (F.d (n+1))).subtype).codRestrict
    (F.classes n) (fun x => ⟨x.val,x.prop,rfl⟩)

omit [Fintype σ] in
theorem classOf_eq_zero (x : LinearMap.ker (F.d (n+1))) :
    F.classOf n x = 0 ↔ ∃ y, F.d n y = x.val := by
  rw [←Subtype.val_inj]
  exact Submodule.Quotient.mk_eq_zero _

omit [Fintype σ] in
theorem classOf_surjective : Function.Surjective (F.classOf n) := by
  rintro ⟨x,y,hy,rfl⟩
  exact ⟨⟨y,hy⟩,rfl⟩

variable {F n}

omit [Fintype σ] in
theorem Small.finite [IsNoetherianRing R] (h : F.Small n) : Module.Finite R (F.classes n) := by
  obtain ⟨t,ht⟩ := h
  let q := (LinearMap.range (F.d n)).mkQ
  let P := (Submodule.span R (t : Set (F.C (n+1)))).map q
  have : Module.Finite R P := Module.Finite.iff_fg.mpr
    ((Submodule.fg_span t.finite_toSet).map q)
  have he : F.classes n ≤ P := by
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨y,hy,hxy⟩ := ht x hx
    have hh : q (x-y) = 0 := (Submodule.Quotient.mk_eq_zero _).mpr hxy
    rw [map_sub,sub_eq_zero] at hh
    exact ⟨y,hy,hh.symm⟩
  exact Module.Finite.of_injective (Submodule.inclusion he) (Submodule.inclusion_injective he)

end Presheaf

/-- Projective finiteness in arbitrary Čech degree. -/
theorem Action.Coherent.finite [IsNoetherianRing R] {A : Action F}
    (hA : A.Coherent) (n : ℕ) : Module.Finite R (F.classes n) :=
  (hA.small n).finite

end
end BinomialPowerSums.KatzCoherent
