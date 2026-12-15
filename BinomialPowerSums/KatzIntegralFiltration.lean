import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.Algebra.Module.Submodule.Range
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Logic.Function.Iterate

/-!
# The two adjacent differentials in integral cohomology

To compute the curvature bound in degree j we need only the maps into
and out of degree j. We retain closed integral representatives throughout.
At each step we kill one more Čech row modulo p by subtracting a genuine
integral boundary. Hence division by p takes place only at the very end.
-/

namespace BinomialPowerSums.Katz

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000

variable {A B C V : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [AddCommGroup V]

/-- The degree under consideration, its two neighbours, and the additive
operator on the middle term inducing the connection. -/
structure Band (A B C : Type) [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] where
  left : A →+ B
  right : B →+ C
  T : B →+ B
  complex : ∀ a, right (left a) = 0
  closed : ∀ b, right b = 0 → right (T b) = 0

/-- A map on cochains need only agree with the connection on cycles.
Its values on noncycles are immaterial. -/
structure Classes (M : Band A B C) (D : V →+ V) where
  π : B →+ V
  exact_zero : ∀ a, π (M.left a) = 0
  horizontal : ∀ x, M.right x = 0 → π (M.T x) = D (π x)

/-- The filtration consists of cochains whose first k components
vanish modulo p. -/
structure Columns (M : Band A B C) (p j : ℕ) where
  F : ℕ → AddSubgroup B
  first : F 0 = ⊤
  last : ∀ x ∈ F (j+1), ∃ y, x = p • y
  stable : ∀ k, ∀ x ∈ F k, M.T x ∈ F k

/-- The vertical data in a single Čech degree. The maps to the graded
terms include reduction modulo p. -/
structure Graded (M : Band A B C) {p j : ℕ} (S : Columns M p j) (k : ℕ) where
  X : Type
  Y : Type
  Z : Type
  [addX : AddCommGroup X]
  [addY : AddCommGroup Y]
  [addZ : AddCommGroup Z]
  d : X →+ Y
  δ : Y →+ Z
  L : Y →+ Y
  row : B →+ Y
  next : C →+ Z
  lie_row : ∀ x ∈ S.F k, row (M.T x) = L (row x)
  d_row : ∀ x ∈ S.F k, next (M.right x) = δ (row x)
  deeper : ∀ x ∈ S.F k, row x = 0 → x ∈ S.F (k+1)
  lift : ∀ y, ∃ a : A, M.left a ∈ S.F k ∧ row (M.left a) = d y

attribute [local instance] Graded.addX Graded.addY Graded.addZ

variable {M : Band A B C} {p j k : ℕ} {S : Columns M p j} {D : V →+ V}

/-- The local Cartan identity on forms before passing to cohomology. -/
def Graded.Cartan (G : Graded M S k) : Prop :=
  ∃ (i : G.Y →+ G.X) (i' : G.Z →+ G.Y),
    ∀ y, G.L y - G.L^[p] y = G.d (i y) + i' (G.δ y)

def diffPower (T : B →+ B) (p : ℕ) (x : B) := T x - T^[p] x

theorem Graded.raise (G : Graded M S k) (hc : G.Cartan)
    {x : B} (hx : x ∈ S.F k) (hd : M.right x = 0) :
    ∃ a, diffPower M.T p x - M.left a ∈ S.F (k+1) := by
  obtain ⟨i,i',h⟩ := hc
  obtain ⟨a,ha,he⟩ := G.lift (i (G.row x))
  have hit (n : ℕ) : M.T^[n] x ∈ S.F k ∧ G.row (M.T^[n] x) = G.L^[n] (G.row x) := by
    induction n with
    | zero => exact ⟨hx,rfl⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply' G.L]
      exact ⟨S.stable _ _ ih.1,(G.lie_row _ ih.1).trans (congrArg G.L ih.2)⟩
  have hz : G.δ (G.row x) = 0 := by rw [← G.d_row _ hx,hd,map_zero]
  refine ⟨a,G.deeper _ ((S.F k).sub_mem
    ((S.F k).sub_mem (S.stable k x hx) (hit p).1) ha) ?_⟩
  rw [diffPower,map_sub,map_sub,G.lie_row _ hx,(hit p).2,h,hz,map_zero,add_zero,he,sub_self]

theorem Classes.divisible_of_raise (P : Classes M D) (S : Columns M p j)
    (ht : ∀ x : C, p • x = 0 → x = 0)
    (h : ∀ k ≤ j, ∀ x ∈ S.F k, M.right x = 0 →
      ∃ a, diffPower M.T p x - M.left a ∈ S.F (k+1))
    (x : B) (hx : M.right x = 0) :
    ∃ z, M.right z = 0 ∧ (diffPower D p)^[j+1] (P.π x) = p • P.π z := by
  have hs (k : ℕ) (hk : k ≤ j+1) : ∃ z ∈ S.F k, M.right z = 0 ∧
      (diffPower D p)^[k] (P.π x) = P.π z := by
    induction k with
    | zero => exact ⟨x,by rw [S.first]; trivial,hx,rfl⟩
    | succ k ih =>
      obtain ⟨z,hz,hd,he⟩ := ih (by omega)
      obtain ⟨a,ha⟩ := h k (by omega) z hz hd
      have hi (n : ℕ) : M.right (M.T^[n] z) = 0 ∧ P.π (M.T^[n] z) = D^[n] (P.π z) := by
        induction n with
        | zero => exact ⟨hd,rfl⟩
        | succ n ih' =>
          rw [Function.iterate_succ_apply',Function.iterate_succ_apply' D]
          exact ⟨M.closed _ ih'.1,(P.horizontal _ ih'.1).trans (congrArg D ih'.2)⟩
      refine ⟨_,ha,?_,?_⟩
      · rw [diffPower,map_sub,map_sub,M.complex,(hi p).1,M.closed _ hd,sub_zero,sub_zero]
      · rw [Function.iterate_succ_apply',he,map_sub,P.exact_zero,sub_zero,
          diffPower,diffPower,map_sub,P.horizontal _ hd,(hi p).2]
  obtain ⟨z,hz,hd,he⟩ := hs (j+1) le_rfl
  obtain ⟨w,rfl⟩ := S.last z hz
  rw [map_nsmul] at hd he
  exact ⟨w,ht _ hd,he⟩

theorem Classes.divisible (P : Classes M D) (S : Columns M p j)
    (ht : ∀ x : C, p • x = 0 → x = 0)
    (h : ∀ k ≤ j, ∃ G : Graded M S k, G.Cartan)
    (x : B) (hx : M.right x = 0) :
    ∃ z, M.right z = 0 ∧ (diffPower D p)^[j+1] (P.π x) = p • P.π z := by
  refine P.divisible_of_raise S ht ?_ x hx
  intro k hk _ hz hd
  obtain ⟨G,hG⟩ := h k hk
  exact G.raise hG hz hd

end
end BinomialPowerSums.Katz
