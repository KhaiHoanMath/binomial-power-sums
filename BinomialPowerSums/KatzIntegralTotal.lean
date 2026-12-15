import BinomialPowerSums.KatzIntegralColumns
import BinomialPowerSums.KatzCoherentBasic
import Mathlib.LinearAlgebra.Pi

/-!
# Ordered total complex of integral forms

Store all bidegrees with a support condition. This permits evaluation
at a specified form degree without transporting exterior powers across
equalities. The empty intersection label has zero coefficient module.
-/

namespace BinomialPowerSums.Katz

open Finset KatzTwist KatzCoherent
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000

variable {σ R : Type} [CommRing R]

/-- The Čech degree of a nonempty intersection label. -/
def depth (s : Finset σ) := s.card - 1

def atCell (F : ℕ → Presheaf σ R) (m : ℤ) (s : Finset σ) :
    Submodule R (∀ n, (F n).M s) where
  carrier := {x | ∀ n : ℕ, (n:ℤ) + s.card ≠ m+1 → x n = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := by
    intro x y hx hy n hn
    rw [Pi.add_apply,hx n hn,hy n hn,add_zero]
  smul_mem' := by
    intro a x hx n hn
    rw [Pi.smul_apply,hx n hn,smul_zero]

abbrev Fiber (F : ℕ → Presheaf σ R) (m : ℤ) (s : Finset σ) := ↥(atCell F m s)

abbrev Term (F : ℕ → Presheaf σ R) (m : ℤ) := ∀ s, Fiber F m s

variable {F : ℕ → Presheaf σ R} {m : ℤ} {s : Finset σ} {n : ℕ}

def pack (m : ℤ) (x : ∀ n, (F n).M s) : Fiber F m s :=
  ⟨fun n => if (n:ℤ) + s.card = m+1 then x n else 0,
    fun _ h => if_neg h⟩

theorem pack_eq (x : ∀ n, (F n).M s) (h : (n:ℤ) + s.card = m+1) :
    (pack (F:=F) m x).val n = x n := if_pos h

theorem off (x : Fiber F m s) (h : (n:ℤ) + s.card ≠ m+1) :
    x.val n = 0 := x.prop _ h

theorem fiber_ext {x y : Fiber F m s}
    (h : ∀ n : ℕ, (n:ℤ) + s.card = m+1 → x.val n = y.val n) : x = y := by
  refine Subtype.ext (funext fun n => ?_)
  by_cases e : (n:ℤ) + s.card = m+1
  · exact h n e
  · exact (off x e).trans (off y e).symm

theorem term_ext {x y : Term F m}
    (h : ∀ s, ∀ n : ℕ, (n:ℤ) + s.card = m+1 → (x s).val n = (y s).val n) : x = y :=
  funext fun s => fiber_ext (h s)

def single (m : ℤ) (x : (F n).M s) : Fiber F m s :=
  pack (F:=F) m (Pi.single n x)

theorem single_eq (x : (F n).M s) (h : (n:ℤ) + s.card = m+1) :
    (single (F:=F) m x).val n = x := by
  rw [single,pack_eq _ h,Pi.single_eq_same]

variable [LinearOrder σ]

structure Operators (F : ℕ → Presheaf σ R) where
  empty : ∀ n (x : (F n).M ∅), x = 0
  d : ∀ s n, (F n).M s →ₗ[R] (F (n+1)).M s
  L : ∀ s n, (F n).M s →+ (F n).M s
  edge : ∀ s, ∀ i ∈ s, ∀ n, (F (n+1)).M (s.erase i) →+ (F n).M s

namespace Operators

variable (O : Operators F)


def vert (m : ℤ) (s : Finset σ) : Fiber F m s →ₗ[R] Fiber F (m+1) s where
  toFun x := pack (F:=F) _ fun
    | 0 => 0
    | n+1 => (-1 : ℤ)^depth s • O.d s n (x.val n)
  map_add' x y := by
    apply fiber_ext
    intro n h
    simp only [Submodule.coe_add,Pi.add_apply,pack_eq _ h]
    cases n <;> simp [smul_add]
  map_smul' c x := by
    apply fiber_ext
    intro n h
    simp only [Submodule.coe_smul_of_tower,Pi.smul_apply,pack_eq _ h,RingHom.id_apply]
    cases n with
    | zero => simp
    | succ k =>
      change _ • O.d s k (c • x.val k) = c • _
      rw [map_smul,smul_comm]

theorem vert_zero (x : Fiber F m s) (h : (0:ℤ) + s.card = m+1+1) :
    (O.vert m s x).val 0 = 0 := pack_eq (n:=0) _ h

theorem vert_succ (x : Fiber F m s) (h : (n:ℤ)+1 + s.card = m+1+1) :
    (O.vert m s x).val (n+1) = (-1 : ℤ)^depth s • O.d s n (x.val n) :=
  pack_eq (n:=n+1) _ (by omega)

def hor (F : ℕ → Presheaf σ R) (m : ℤ) : Term F m →ₗ[R] Term F (m+1) where
  toFun x s := pack (F:=F) _ fun n => ∑ i ∈ s.attach, sign s i.val •
    (F n).res (erase_subset i.val s) ((x (s.erase i.val)).val n)
  map_add' x y := by
    apply term_ext
    intro s n h
    rw [pack_eq _ h,Pi.add_apply,Submodule.coe_add,Pi.add_apply,pack_eq _ h,pack_eq _ h]
    simp only [Pi.add_apply,Submodule.coe_add,map_add,smul_add,sum_add_distrib]
  map_smul' c x := by
    apply term_ext
    intro s n h
    rw [pack_eq _ h,Pi.smul_apply,Submodule.coe_smul_of_tower,Pi.smul_apply,
      pack_eq _ h,RingHom.id_apply,smul_sum]
    exact sum_congr rfl fun i _ => by
      simp only [Pi.smul_apply,Submodule.coe_smul_of_tower,map_smul]
      rw [smul_comm]

theorem hor_apply (x : Term F m) (h : (n:ℤ) + s.card = m+1+1) :
    (hor F m x s).val n = ∑ i ∈ s.attach, sign s i.val •
      (F n).res (erase_subset i.val s) ((x (s.erase i.val)).val n) :=
  pack_eq _ h

def diff (m : ℤ) : Term F m →ₗ[R] Term F (m+1) :=
  hor F m + LinearMap.pi (fun s => (O.vert m s).comp (LinearMap.proj s))

theorem diff_apply (x : Term F m) (s : Finset σ) :
    O.diff m x s = hor F m x s + O.vert m s (x s) := rfl


def align {l l' : ℤ} (h : l = l') : Term F l →ₗ[R] Term F l' :=
  h ▸ LinearMap.id

omit [LinearOrder σ] in
theorem align_apply {l l' : ℤ} (h : l = l') (x : Term F l) (s : Finset σ) :
    (align h x s).val = (x s).val := by subst l'; rfl

def prev (j : ℕ) : Term F ((j:ℤ)-1) →ₗ[R] Term F j :=
  (align (sub_add_cancel (j:ℤ) 1)).comp (O.diff ((j:ℤ)-1))

theorem prev_apply (j : ℕ) (x : Term F ((j:ℤ)-1)) (s : Finset σ) :
    (O.prev j x s).val = (O.diff ((j:ℤ)-1) x s).val :=
  align_apply _ _ _

/-- Both the initial and the positive-degree Cartan calculations are
used. The sign of the total differential will be restored separately. -/
def Cartan (p : ℕ) : Prop :=
  ∀ s : Finset σ, s.Nonempty →
    (∀ x, (∃ y, O.d s 0 x = p • y) → ∃ w, diffPower (O.L s 0) p x = p • w) ∧
    ∀ n x, (∃ y, O.d s (n+1) x = p • y) →
      ∃ a w, diffPower (O.L s (n+1)) p x = O.d s n a + p • w

end Operators

end
end BinomialPowerSums.Katz
