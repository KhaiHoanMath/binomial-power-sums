import BinomialPowerSums.KatzTwistSigns
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# The ordered Čech complex on finite intersections

The index of a cochain is the cardinality of the intersection label.
In particular cohomological degree n is computed at index n+1.
-/

namespace BinomialPowerSums.KatzCoherent

open Finset KatzTwist
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 8000

/-- A diagram on the finite intersection labels, covariant for inclusion
of labels and hence contravariant for inclusion of open sets. -/
structure Presheaf (σ R : Type) [CommRing R] where
  M : Finset σ → Type
  [add : ∀ s, AddCommGroup (M s)]
  [mod : ∀ s, Module R (M s)]
  res : ∀ {s t}, s ⊆ t → M s →ₗ[R] M t
  trans : ∀ {s t u} (h : s ⊆ t) (k : t ⊆ u) (x : M s), res k (res h x) = res (h.trans k) x
  refl : ∀ {s} (x : M s), res (Finset.Subset.refl s) x = x

attribute [instance] Presheaf.add Presheaf.mod

variable {σ R : Type} [CommRing R]

namespace Presheaf
variable (F : Presheaf σ R)

abbrev C (q : ℕ) := ∀ s : Face σ q, F.M s.val

variable [LinearOrder σ]

/-- Alternating Čech restriction. -/
def d (q : ℕ) : F.C q →ₗ[R] F.C (q+1) where
  toFun x s := ∑ i ∈ s.val.attach, sign s.val i.val •
    F.res (Finset.erase_subset i.val s.val) (x (face s i.val i.prop))
  map_add' x y := by
    funext s
    simp only [Pi.add_apply,map_add,smul_add,sum_add_distrib]
  map_smul' a x := by
    funext s
    simp only [RingHom.id_apply,Pi.smul_apply,map_smul,smul_sum]
    exact sum_congr rfl fun i _ => smul_comm _ _ _

theorem d_apply (q : ℕ) (x : F.C q) (s : Face σ (q+1)) :
    F.d q x s = ∑ i ∈ s.val.attach, sign s.val i.val •
      F.res (Finset.erase_subset i.val s.val) (x (face s i.val i.prop)) := rfl

/-- A finite set of cochains spanning the cohomology modulo boundaries.
The generators themselves may be arbitrary cochains. -/
def Small (n : ℕ) : Prop :=
  ∃ t : Finset (F.C (n+1)), ∀ x, F.d (n+1) x = 0 →
    ∃ y ∈ Submodule.span R (t : Set (F.C (n+1))), x-y ∈ LinearMap.range (F.d n)

end Presheaf

end
end BinomialPowerSums.KatzCoherent
