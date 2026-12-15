import BinomialPowerSums.KatzTwistPrimitive
import Mathlib.RingTheory.Finiteness.Prod

/-!
# Finiteness of the cohomology of projective twists

Bounded cochains embed in a finite product of copies of the base ring.
The integral Laurent contraction gives a representative in this finite
submodule for every cohomology class.
-/

namespace BinomialPowerSums.KatzTwist

noncomputable section
open Finset
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 550000

variable {σ : Type} [LinearOrder σ] [Fintype σ] {R : Type} [CommRing R] {d : ℤ} {q : ℕ}

omit [LinearOrder σ] in
theorem ext_coeff {x y : (twist R σ d).C q} (h : ∀ s w, coeff x w s = coeff y w s) : x = y := by
  funext s
  exact Subtype.ext (Finsupp.ext (h s))

def boundedC (R : Type) [CommRing R] (σ : Type) [Fintype σ] (d : ℤ) (q : ℕ) :
    Submodule R ((twist R σ d).C q) where
  carrier := {x | ∀ w s, ¬ Bounded d w → coeff x w s = 0}
  zero_mem' _ _ _ := rfl
  add_mem' := by
    intro x y hx hy w s hw
    change coeff x w s + coeff y w s = 0
    rw [hx w s hw,hy w s hw,add_zero]
  smul_mem' := by
    intro a x hx w s hw
    change a • coeff x w s = 0
    rw [hx w s hw,smul_zero]

omit [LinearOrder σ] in
theorem boundedC_fg (R : Type) [CommRing R] [IsNoetherianRing R]
    (σ : Type) [Fintype σ] (d : ℤ) (q : ℕ) : (boundedC R σ d q).FG := by
  classical
  let f : boundedC R σ d q →ₗ[R] Face σ q → {w : σ → ℤ // Bounded d w} → R :=
    { toFun := fun x s w => coeff x.val w.val s
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  apply Module.Finite.iff_fg.mp
  apply Module.Finite.of_injective f
  intro x y he
  refine Subtype.ext (ext_coeff fun s w => ?_)
  by_cases hw : Bounded d w
  · exact congrFun (congrFun he s) ⟨w,hw⟩
  · exact (x.prop w s hw).trans (y.prop w s hw).symm

theorem small_twist (R : Type) [CommRing R] [IsNoetherianRing R]
    (σ : Type) [Fintype σ] [LinearOrder σ] (d : ℤ) (n : ℕ) : (twist R σ d).Small n := by
  obtain ⟨t,ht⟩ := boundedC_fg R σ d (n+1)
  refine ⟨t,fun x hx => ⟨remainder x,?_,primitive x,?_⟩⟩
  · rw [ht]
    exact remainder_bounded x hx
  · rw [remainder,sub_sub_cancel]

end
end BinomialPowerSums.KatzTwist
