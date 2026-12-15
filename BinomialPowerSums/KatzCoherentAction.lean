import BinomialPowerSums.KatzCoherentMaps
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Group.Pi.Lemmas

/-!
# Coherent modules on projective coordinate charts

We use the action of Laurent monomials, with negative exponents confined
to the inverted coordinates, to describe the patch rings. The localization
condition is given by clearing denominators and killing the kernel by
a power of the coordinate ratio being inverted.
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

def Admissible (s : Finset σ) (w : σ → ℤ) : Prop :=
  (∑ i, w i) = 0 ∧ ∀ i ∉ s, 0 ≤ w i

def ratio (i j : σ) : σ → ℤ := Pi.single j 1 - Pi.single i 1

omit [LinearOrder σ] in
@[simp] theorem admissible_zero (s : Finset σ) : Admissible s 0 := by
  simp [Admissible]

omit [LinearOrder σ] in
theorem Admissible.mono (ha : Admissible s a) (h : s ⊆ t) :
    Admissible t a := ⟨ha.1, fun k hk => ha.2 k (mt (@h k) hk)⟩

omit [LinearOrder σ] in
theorem Admissible.add (ha : Admissible s a) (hb : Admissible s b) :
    Admissible s (a+b) := by
  refine ⟨?_,fun k hk => add_nonneg (ha.2 k hk) (hb.2 k hk)⟩
  simp [sum_add_distrib,ha.1,hb.1]

omit [LinearOrder σ] in
theorem Admissible.nsmul (ha : Admissible s a) (n : ℕ) : Admissible s (n • a) := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul]; exact ih.add ha

theorem admissible_ratio (hi : i ∈ s) (j : σ) : Admissible s (ratio i j) := by
  constructor
  · simp [ratio,sum_sub_distrib,Pi.single_apply]
  · intro k hk
    have hki : k ≠ i := by rintro rfl; exact hk hi
    simp only [ratio,Pi.sub_apply,Pi.single_apply,if_neg hki,sub_zero]
    split <;> decide

omit [Fintype σ] in
@[simp] theorem ratio_self (i : σ) : ratio i i = 0 := sub_self _

omit [Fintype σ] in
theorem ratio_add (i j k : σ) : ratio i j + ratio j k = ratio i k := by
  unfold ratio
  abel

structure Action (F : Presheaf σ R) where
  act : ∀ s, (σ → ℤ) → (F.M s →ₗ[R] F.M s)
  one : ∀ s x, act s 0 x = x
  add : ∀ {s a b}, Admissible s a → Admissible s b →
    ∀ x, act s (a+b) x = act s a (act s b x)
  nat : ∀ {s t a}, Admissible s a → ∀ (h : s ⊆ t) x, act t a (F.res h x) = F.res h (act s a x)

namespace Action
variable (A : Action F)

def Generated (s : Finset σ) (u : Finset (F.M s)) : Submodule R (F.M s) :=
  Submodule.span R {x | ∃ y ∈ u, ∃ w, Admissible s w ∧ A.act s w y = x}

structure Coherent : Prop where
  empty : ∀ x : F.M ∅, x = 0
  fg : ∀ i, ∃ u, A.Generated {i} u = ⊤
  extend : ∀ {s i}, i ∈ s → ∀ j (x : F.M (insert j s)),
    ∃ n : ℕ, ∃ y : F.M s, F.res (subset_insert j s) y = A.act (insert j s) (n • ratio i j) x
  kill : ∀ {s i}, i ∈ s → ∀ j (y : F.M s), F.res (subset_insert j s) y = 0 →
    ∃ n : ℕ, A.act s (n • ratio i j) y = 0

def Compatible (B : Action G) (f : Presheaf.Hom F G) : Prop :=
  ∀ {s w}, Admissible s w → ∀ y, f.app s (A.act s w y) = B.act s w (f.app s y)

end Action

end
end BinomialPowerSums.KatzCoherent
