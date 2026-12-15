import BinomialPowerSums.KatzCoherentBasic
import Mathlib.LinearAlgebra.Finsupp.Defs
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Interval

/-!
# Laurent sections of a twist on projective coordinate opens

On the intersection where the coordinates in a nonempty set s are
invertible, the section module of the d-th twist is spanned by Laurent
monomials of total degree d with negative powers confined to s. We put
the zero module on the empty label, since the complex is unaugmented.
-/

namespace BinomialPowerSums.KatzTwist

noncomputable section
open Finset
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 550000

variable {σ : Type} [Fintype σ]

def Allowed (d : ℤ) (s : Finset σ) (w : σ → ℤ) : Prop :=
  s.Nonempty ∧ (∑ i, w i) = d ∧ ∀ i, w i < 0 → i ∈ s

theorem Allowed.mono {d : ℤ} {s t : Finset σ} {w : σ → ℤ}
    (h : Allowed d s w) (hst : s ⊆ t) : Allowed d t w :=
  ⟨h.1.mono hst, h.2.1, fun i hi => hst (h.2.2 i hi)⟩

variable (R : Type) [CommRing R] (d : ℤ)

def chart (s : Finset σ) : Submodule R ((σ → ℤ) →₀ R) where
  carrier := {x | ∀ w, ¬ Allowed d s w → x w = 0}
  zero_mem' _ _ := rfl
  add_mem' := by
    intro x y hx hy w hw
    rw [Finsupp.add_apply,hx w hw,hy w hw,add_zero]
  smul_mem' := by
    intro a x hx w hw
    rw [Finsupp.smul_apply,hx w hw,smul_zero]

theorem mem_chart_iff (s : Finset σ) (x : (σ → ℤ) →₀ R) :
    x ∈ chart R d s ↔ ∀ w, ¬ Allowed d s w → x w = 0 := Iff.rfl

theorem chart_mono {s t : Finset σ} (h : s ⊆ t) : chart R d s ≤ chart R d t := by
  intro x hx w hw
  exact hx w (fun hs => hw (hs.mono h))

def twist (R : Type) [CommRing R] (σ : Type) [Fintype σ] (d : ℤ) :
    KatzCoherent.Presheaf σ R where
  M s := chart R d s
  res h := Submodule.inclusion (chart_mono R d h)
  trans _ _ _ := rfl
  refl _ := rfl

theorem twist_res {s t : Finset σ} (h : s ⊆ t) (x : (twist R σ d).M s) :
    ((twist R σ d).res h x : chart R d t).val = (x : chart R d s).val := rfl

end
end BinomialPowerSums.KatzTwist
