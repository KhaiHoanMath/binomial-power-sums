import BinomialPowerSums.KatzIntegralFiltration
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Choose

/-!
# Triangular cochain operators over an integral lattice

The differential and the connecting operator have a diagonal term on
each intersection and correction terms from smaller intersections.
No decomposition of the correction terms is required. Triangularity
over the integers gives the needed congruence modulo every prime.
-/

namespace BinomialPowerSums.Katz

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000

variable {σ : Type} {A B C : σ → Type}
    [∀ i, AddCommGroup (A i)] [∀ i, AddCommGroup (B i)] [∀ i, AddCommGroup (C i)]
    {V : Type} [AddCommGroup V] {D : V →+ V} {p j k : ℕ}

abbrev Total (A : σ → Type) := ∀ i, A i

def Triangular (deg : σ → ℕ) (F : Total A →+ Total B) (d : ∀ i, A i →+ B i) : Prop :=
  ∀ i x, (∀ t, deg t < deg i → x t = 0) → F x i = d i (x i)

def before (deg : σ → ℕ) (p k : ℕ) (A : σ → Type) [∀ i, AddCommGroup (A i)] :
    AddSubgroup (Total A) where
  carrier := {x | ∀ i, deg i < k → ∃ w, x i = p • w}
  zero_mem' := fun _ _ => ⟨0,(smul_zero _).symm⟩
  add_mem' := by
    intro x y hx hy i hi
    obtain ⟨v,hv⟩ := hx i hi
    obtain ⟨w,hw⟩ := hy i hi
    exact ⟨v+w,by rw [Pi.add_apply,hv,hw,smul_add]⟩
  neg_mem' := by
    intro x hx i hi
    obtain ⟨v,hv⟩ := hx i hi
    exact ⟨-v,by rw [Pi.neg_apply,hv,smul_neg]⟩

variable {deg : σ → ℕ} {F : Total A →+ Total B} {d : ∀ i, A i →+ B i}

theorem Triangular.congr (h : Triangular deg F d) {x : Total A}
    (hx : x ∈ before deg p k A) {i : σ} (hi : deg i ≤ k) :
    ∃ y, F x i = d i (x i) + p • y := by
  classical
  change ∀ t, deg t < k → ∃ w, x t = p • w at hx
  choose! w hw using hx
  have e := h i (x - p • w) fun t ht => by
    rw [Pi.sub_apply,Pi.smul_apply,hw t (ht.trans_le hi),sub_self]
  rw [map_sub,map_nsmul,Pi.sub_apply,Pi.smul_apply,Pi.sub_apply,Pi.smul_apply,
    map_sub,map_nsmul] at e
  refine ⟨F w i - d i (w i),?_⟩
  rw [smul_sub,sub_eq_iff_eq_add.mp e]
  abel

theorem Triangular.preserves (h : Triangular deg F d) {x : Total A}
    (hx : x ∈ before deg p k A) : F x ∈ before deg p k B := by
  intro i hi
  obtain ⟨v,hv⟩ := h.congr hx hi.le
  obtain ⟨u,hu⟩ := hx i hi
  exact ⟨d i u + v,by rw [hv,hu,map_nsmul,smul_add]⟩

variable {M : Band (Total A) (Total B) (Total C)}

/-- The diagonal is the signed relative de Rham differential for the
two differentials, and the local Lie derivative for the Euler lift. -/
structure Diagonal (M : Band (Total A) (Total B) (Total C)) (j : ℕ) where
  deg : σ → ℕ
  high : ∀ i, j < deg i → ∀ x : B i, x = 0
  d : ∀ i, A i →+ B i
  δ : ∀ i, B i →+ C i
  L : ∀ i, B i →+ B i
  left : Triangular deg M.left d
  right : Triangular deg M.right δ
  lie : Triangular deg M.T L

namespace Diagonal

variable (R : Diagonal M j)

def columns (p : ℕ) : Columns M p j where
  F k := before R.deg p k B
  first := by
    refine top_unique fun x _ i hi => ?_
    exact False.elim (Nat.not_lt_zero _ hi)
  last := by
    intro x hx
    have e (i : σ) : ∃ w, x i = p • w := by
      by_cases hi : R.deg i ≤ j
      · exact hx i (Nat.lt_succ_of_le hi)
      · exact ⟨0,by rw [smul_zero]; exact R.high _ (Nat.lt_of_not_ge hi) _⟩
    choose w hw using e
    exact ⟨w,funext hw⟩
  stable _ _ hx := R.lie.preserves hx

/-- The purely local assertion, including degree zero with zero
primitive. It only has to hold on forms closed modulo p. -/
def Local (p : ℕ) : Prop :=
  ∀ i, R.deg i ≤ j → ∀ x, (∃ y, R.δ i x = p • y) →
    ∃ a w, diffPower (R.L i) p x = R.d i a + p • w


private theorem iterate {x : Total B} (hx : x ∈ before R.deg p k B) (n : ℕ)
    {i : σ} (hi : R.deg i = k) :
    M.T^[n] x ∈ before R.deg p k B ∧
    ∃ v, M.T^[n] x i = (R.L i)^[n] (x i) + p • v := by
  induction n with
  | zero => exact ⟨hx,0,by simp⟩
  | succ n ih =>
    obtain ⟨h,v,hv⟩ := ih
    obtain ⟨w,hw⟩ := R.lie.congr h hi.le
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply' (R.L i)]
    exact ⟨R.lie.preserves h,R.L i v + w,by rw [hw,hv,map_add,map_nsmul,smul_add,add_assoc]⟩

theorem raise (h : R.Local p) (hk : k ≤ j)
    {x : Total B} (hx : x ∈ before R.deg p k B) (hd : M.right x = 0) :
    ∃ a, diffPower M.T p x - M.left a ∈ before R.deg p (k+1) B := by
  classical
  have e (i : σ) (hi : R.deg i = k) : ∃ a w, diffPower M.T p x i = R.d i a + p • w := by
    obtain ⟨y,hy⟩ := R.right.congr hx hi.le
    rw [hd,Pi.zero_apply] at hy
    obtain ⟨a,w,hw⟩ := h i (hi.le.trans hk) (x i)
      ⟨-y,by rw [smul_neg]; exact eq_neg_of_add_eq_zero_left hy.symm⟩
    obtain ⟨u,hu⟩ := R.lie.congr hx hi.le
    obtain ⟨v,hv⟩ := (R.iterate hx p hi).2
    refine ⟨a,w+(u-v),?_⟩
    rw [diffPower,Pi.sub_apply,hu,hv,smul_add,smul_sub,← add_assoc,← hw,diffPower]
    abel
  choose! a w he using e
  let z : Total A := fun i => if R.deg i = k then a i else 0
  have hz (t : σ) (ht : R.deg t < k) : z t = 0 := if_neg ht.ne
  refine ⟨z,?_⟩
  intro i hi
  have el := R.left i z fun t ht => hz _ (by omega)
  rw [Pi.sub_apply,el]
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with h'|h'
  · exact ⟨w i,by rw [he i h',show z i = a i from if_pos h',add_sub_cancel_left]⟩
  · have hit (n : ℕ) : M.T^[n] x ∈ before R.deg p k B := by
      induction n with
      | zero => exact hx
      | succ n ih => rw [Function.iterate_succ_apply']; exact R.lie.preserves ih
    rw [hz i h',map_zero,sub_zero]
    exact (before R.deg p k B).sub_mem (R.lie.preserves hx) (hit p) i h'

theorem divisible (h : R.Local p) (P : Classes M D)
    (ht : ∀ i, ∀ x : C i, p • x = 0 → x = 0)
    (x : Total B) (hx : M.right x = 0) :
    ∃ z, M.right z = 0 ∧ (diffPower D p)^[j+1] (P.π x) = p • P.π z :=
  P.divisible_of_raise (R.columns p) (fun y hy => funext fun i => ht i (y i) (congrFun hy i))
    (fun _ hk _ hF => R.raise h hk hF) x hx

end Diagonal

end
end BinomialPowerSums.Katz
