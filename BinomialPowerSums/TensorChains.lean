import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module
import Mathlib.Algebra.BigOperators.Fin

/-! # Jordan chains of the tensor lowering map

We work directly with the arrays in §9. The two boundary conventions in
`lower` and `raise` give the commutator without extending the array by zero.
A chain is indexed by its bottom degree and its height above the bottom.
-/

namespace BinomialPowerSums.TensorChains

open Finset Module
noncomputable section

/-- The space of arrays on two copies of the length-`r` chain. -/
abbrev Space (K : Type*) (r : ℕ) := Fin r → Fin r → K

variable (K : Type*) [Field K] {r : ℕ}

private def next (i : Fin r) : Fin r :=
  if h : i.val + 1 < r then ⟨i.val + 1, h⟩ else i

private def prev (i : Fin r) : Fin r := ⟨i.val - 1, by omega⟩

private def up (i : Fin r) : K := if i.val + 1 < r then 1 else 0

private def down (i : Fin r) : K := (i.val : K) * (r - (i.val : K))

/-- The tensor sum of the two lowering maps, with zero entries beyond the edge. -/
def lower (r : ℕ) : End K (Space K r) where
  toFun v a b := up K a * v (next a) b + up K b * v a (next b)
  map_add' x y := by ext; simp only [Pi.add_apply]; ring
  map_smul' c x := by ext; simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul]; ring

/-- Entrywise formula for `A` in the differential system. -/
theorem lower_apply (v : Space K r) (a b : Fin r) :
    lower K r v a b =
      (if h : a.val + 1 < r then v ⟨a.val+1, h⟩ b else 0) +
      (if h : b.val + 1 < r then v a ⟨b.val+1, h⟩ else 0) := by
  change up K a * v (next a) b + up K b * v a (next b) = _
  by_cases ha : a.val + 1 < r <;> by_cases hb : b.val + 1 < r <;>
    simp [up, next, ha, hb]

/-- The tensor sum of the two weighted raising maps. -/
def raise (r : ℕ) : End K (Space K r) where
  toFun v a b := down K a * v (prev a) b + down K b * v a (prev b)
  map_add' x y := by ext; simp only [Pi.add_apply]; ring
  map_smul' c x := by ext; simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul]; ring

/-- Interchange of the two tensor coordinates. -/
def swap (r : ℕ) : End K (Space K r) where
  toFun v a b := v b a
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem up_down (i : Fin r) (v : Fin r → K) :
    up K i * (down K (next i) * v (prev (next i))) =
      ((i.val : K) + 1) * (r - (i.val : K) - 1) * v i := by
  by_cases h : i.val + 1 < r
  · have he : prev (next i) = i := by ext; simp [prev, next, h]
    rw [he]
    simp only [up, down, next, h, if_true, dif_pos, Nat.cast_add, Nat.cast_one]
    ring
  · have he : (r : K) = (i.val : K) + 1 := by
      exact (congrArg (Nat.cast : ℕ → K) (show r = i.val + 1 by omega)).trans (Nat.cast_succ _)
    simp [up, h, he]

private theorem down_up (i : Fin r) (v : Fin r → K) :
    down K i * (up K (prev i) * v (next (prev i))) =
      (i.val : K) * (r - (i.val : K)) * v i := by
  by_cases h : i.val = 0
  · simp [down, h]
  · have hp : (prev i).val + 1 < r := by simp only [prev]; omega
    have he : next (prev i) = i := by
      unfold next
      rw [dif_pos hp]
      ext
      simp only [prev]
      omega
    rw [he]
    simp [up, hp, down]

/-- The commutator acts diagonally, with eigenvalue `2r - 2 - 2(a+b)`. -/
theorem commutator_apply (v : Space K r) (a b : Fin r) :
    (lower K r (raise K r v) - raise K r (lower K r v)) a b =
       (2 * (r : K) - 2 - 2 * (a.val + b.val : K)) * v a b := by
  change up K a * (down K (next a) * v (prev (next a)) b + down K b * v (next a) (prev b)) +
      up K b * (down K a * v (prev a) (next b) + down K (next b) * v a (prev (next b))) -
      (down K a * (up K (prev a) * v (next (prev a)) b + up K b * v (prev a) (next b)) +
       down K b * (up K a * v (next a) (prev b) + up K (prev b) * v a (next (prev b)))) = _
  rw [mul_add, mul_add (up K b), mul_add (down K a), mul_add (down K b)]
  rw [up_down K a (fun i ↦ v i b), up_down K b (v a), down_up K a (fun i ↦ v i b),
    down_up K b (v a)]
  ring

/-- Primitive array `w_j`, supported on the antidiagonal of degree `j`. -/
def bottom (j : Fin r) : Space K r := fun a b ↦
  if a.val + b.val = j.val then (-1 : K) ^ a.val else 0

theorem lower_bottom (j : Fin r) : lower K r (bottom K j) = 0 := by
  ext a b
  rw [lower_apply]
  by_cases h : a.val + b.val + 1 = j.val
  · have ha : a.val + 1 < r := by omega
    have hb : b.val + 1 < r := by omega
    simp [ha, hb, bottom, show a.val+1+b.val = j.val by omega,
      show a.val+(b.val+1) = j.val by omega, pow_succ]
  · have ha : a.val + 1 + b.val ≠ j.val := by omega
    have hb : a.val + (b.val + 1) ≠ j.val := by omega
    split_ifs <;> simp [bottom, ha, hb]

theorem swap_bottom (j : Fin r) :
    swap K r (bottom K j) = (-1 : K) ^ j.val • bottom K j := by
  ext a b
  change bottom K j b a = (-1 : K) ^ j.val * bottom K j a b
  simp only [bottom, Nat.add_comm b.val a.val]
  split
  · next h =>
      rw [← h, pow_add]
      rcases neg_one_pow_eq_or K a.val with he | he <;> rw [he] <;> ring
  · rw [mul_zero]

/-- The `k`-th vector on the chain starting at `w_j`. -/
def chain (j : Fin r) (k : ℕ) : Space K r := (raise K r ^ k) (bottom K j)

@[simp] theorem chain_zero (j : Fin r) : chain K j 0 = bottom K j := by
  rw [chain, pow_zero, End.one_apply]

theorem chain_succ (j : Fin r) (k : ℕ) :
    chain K j (k+1) = raise K r (chain K j k) := by
  rw [chain, pow_succ', End.mul_apply, chain]

theorem swap_chain (j : Fin r) (k : ℕ) :
    swap K r (chain K j k) = (-1 : K) ^ j.val • chain K j k := by
  have comm (v : Space K r) : swap K r (raise K r v) = raise K r (swap K r v) := by
    ext a b
    exact add_comm _ _
  induction k with
  | zero => rw [chain_zero, swap_bottom]
  | succ k ih => rw [chain_succ, comm, ih, map_smul]

theorem chain_support (j : Fin r) (k : ℕ) (a b : Fin r)
    (h : a.val + b.val ≠ j.val + k) : chain K j k a b = 0 := by
  induction k generalizing a b with
  | zero => simp [bottom, show a.val+b.val ≠ j.val by omega]
  | succ k ih =>
    rw [chain_succ]
    change down K a * chain K j k (prev a) b + down K b * chain K j k a (prev b) = 0
    refine (congrArg₂ (· + ·) ?_ ?_).trans (add_zero (0 : K))
    · by_cases ha : a.val = 0
      · simp [down, ha]
      · rw [ih (prev a) b (by simp only [prev]; omega), mul_zero]
    · by_cases hb : b.val = 0
      · simp [down, hb]
      · rw [ih a (prev b) (by simp only [prev]; omega), mul_zero]


/-- Number of vectors in the chain with bottom degree `j`. -/
def len (j : Fin r) : ℕ := 2 * r - 1 - 2 * j.val

private theorem len_cast (j : Fin r) :
    (len j : K) = 2 * (r : K) - 1 - 2 * j.val := by
  unfold len
  rw [Nat.cast_sub (show 2 * j.val ≤ 2 * r - 1 by omega), Nat.cast_sub (show 1 ≤ 2 * r by have := j.isLt; omega)]
  simp

theorem commutator_chain (j : Fin r) (k : ℕ) :
    lower K r (raise K r (chain K j k)) - raise K r (lower K r (chain K j k)) =
      ((len j : K) - 1 - 2 * k) • chain K j k := by
  ext a b
  rw [commutator_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul]
  by_cases h : a.val + b.val = j.val + k
  · rw [← Nat.cast_add, h, Nat.cast_add, len_cast]
    ring
  · rw [chain_support K j k a b h, mul_zero, mul_zero]

/-- The exact coefficient for one step down a Jordan chain. -/
theorem lower_chain_succ (j : Fin r) (k : ℕ) :
    lower K r (chain K j (k+1)) =
      (((k : K) + 1) * ((len j : K) - (k + 1))) • chain K j k := by
  induction k with
  | zero =>
    rw [chain_succ, sub_eq_iff_eq_add.mp (commutator_chain K j 0), chain_zero,
      lower_bottom, map_zero]
    simp
  | succ k ih =>
    rw [chain_succ K j (k+1), sub_eq_iff_eq_add.mp (commutator_chain K j (k+1)),
      ih, map_smul, ← chain_succ, Nat.cast_succ, ← add_smul]
    congr 1
    ring

variable [CharZero K]

/-- A power of `A` takes each chain vector to a nonzero multiple of its
predecessor at the prescribed distance, as long as the starting height is
within the chain. -/
theorem lower_chain_power (j : Fin r) (k p : ℕ) (hk : k + p < len j) :
    ∃ c : K, c ≠ 0 ∧ (lower K r ^ p) (chain K j (k+p)) = c • chain K j k := by
  induction p with
  | zero => exact ⟨1, one_ne_zero, by simp⟩
  | succ p ih =>
    obtain ⟨c, hc, he⟩ := ih (by omega)
    have hm : ((k+p : ℕ) : K) + 1 ≠ 0 := by
      rw [← Nat.cast_succ]
      exact Nat.cast_ne_zero.mpr (by omega)
    have hs : (len j : K) - (((k+p : ℕ) : K) + 1) ≠ 0 := by
      rw [← Nat.cast_succ, sub_ne_zero, Ne, Nat.cast_inj]
      omega
    refine ⟨_, mul_ne_zero (mul_ne_zero hm hs) hc, ?_⟩
    rw [← Nat.add_assoc, pow_succ, End.mul_apply, lower_chain_succ, map_smul, he, smul_smul]

theorem lower_chain_top (j : Fin r) (k : ℕ) (hk : k < len j) :
    ∃ c : K, c ≠ 0 ∧ (lower K r ^ k) (chain K j k) = c • bottom K j := by
  simpa using lower_chain_power K j 0 k (by omega)

theorem lower_chain_zero (j : Fin r) (k p : ℕ) (hk : k < len j) (hp : k < p) :
    (lower K r ^ p) (chain K j k) = 0 := by
  obtain ⟨c, _, he⟩ := lower_chain_top K j k hk
  rw [show p = (p - (k+1)) + (1+k) by omega, pow_add, End.mul_apply,
    pow_add, pow_one, End.mul_apply, he, map_smul, lower_bottom, smul_zero, map_zero]

end
end BinomialPowerSums.TensorChains
