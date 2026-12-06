import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! # Čech acyclicity on a finite distinguished affine cover

Intersections are indexed by ordered tuples, with repetitions allowed. A tuple
of length zero indexes the augmentation, and length one the ordinary sections
on the members of the cover. We use the actual localizations at the products
of the defining functions. Clearing denominators turns the differential into a
weighted alternating sum over deleted indices. A partition of unity for powers
of the defining functions contracts the resulting complex of numerators.
-/

namespace BinomialPowerSums.AffineCech

open Finset IsLocalization
noncomputable section

variable {ι R : Type*} [CommRing R] (f : ι → R) {n : ℕ}

/-- The function defining the distinguished open of a tuple. -/
def denominator (s : Fin n → ι) : R := ∏ i, f (s i)

/-- Cochains on ordered intersections. The augmentation has tuple length zero. -/
abbrev Cochain (n : ℕ) := (s : Fin n → ι) → Localization.Away (denominator f s)

theorem factor (s : Fin (n+1) → ι) (i : Fin (n+1)) :
    f (s i) * denominator f (i.removeNth s) = denominator f s :=
  Fin.mul_prod_removeNth i (fun j => f (s j))

/-- Restrict a regular function to the intersection with the omitted open. -/
def dropMap (s : Fin (n+1) → ι) (i : Fin (n+1)) :
    Localization.Away (denominator f (i.removeNth s)) →+* Localization.Away (denominator f s) :=
  Away.lift _ (Away.isUnit_of_dvd (denominator f s) ⟨f (s i), by rw [← factor f s i, mul_comm]⟩)

@[simp] theorem dropMap_algebraMap (s : Fin (n+1) → ι) (i : Fin (n+1)) (a : R) :
    dropMap f s i (algebraMap R _ a) = algebraMap R _ a :=
  Away.lift_eq _ _ _

/-- The alternating Čech differential. -/
def differential (c : Cochain f n) : Cochain f (n+1) := fun s =>
  ∑ i, (-1) ^ i.val * dropMap f s i (c (i.removeNth s))

private def numeratorD (N : ℕ) (a : (Fin n → ι) → R) (s : Fin (n+1) → ι) : R :=
  ∑ i, (-1) ^ i.val * f (s i) ^ N * a (i.removeNth s)

private def fraction (N : ℕ) (a : (Fin n → ι) → R) : Cochain f n := fun s =>
  algebraMap R _ (a s) * (Away.invSelf (denominator f s)) ^ N

private theorem clear_fraction (N : ℕ) (a : (Fin n → ι) → R) (s : Fin n → ι) :
    fraction f N a s * algebraMap R _ (denominator f s) ^ N = algebraMap R _ (a s) := by
  change (_ * _) * _ = _
  rw [mul_assoc, ← mul_pow, mul_comm (Away.invSelf _), Away.mul_invSelf, one_pow, mul_one]

private theorem differential_fraction (N : ℕ) (a : (Fin n → ι) → R) :
    differential f (fraction f N a) = fraction f N (numeratorD f N a) := by
  funext s
  apply (Away.algebraMap_pow_isUnit (S := Localization.Away (denominator f s)) (denominator f s) N).mul_right_cancel
  rw [clear_fraction]
  simp only [differential, numeratorD, Finset.sum_mul, map_sum, map_mul, map_pow, map_neg, map_one]
  apply Finset.sum_congr rfl
  intro i _
  have e := congrArg (dropMap f s i) (clear_fraction f N a (i.removeNth s))
  simp only [map_mul, map_pow, dropMap_algebraMap] at e
  rw [← e]
  have denEq := congrArg (algebraMap R (Localization.Away (denominator f s))) (factor f s i)
  rw [map_mul] at denEq
  rw [← denEq, mul_pow]
  ring

private theorem scale_fraction (N k : ℕ) (a : (Fin n → ι) → R) :
    fraction f (N+k) (fun s => denominator f s ^ k * a s) = fraction f N a := by
  funext s
  apply (Away.algebraMap_pow_isUnit (S := Localization.Away (denominator f s)) (denominator f s) (N+k)).mul_right_cancel
  rw [clear_fraction, pow_add, ← mul_assoc, clear_fraction, map_mul, map_pow, mul_comm]

private theorem scale_numeratorD (N k : ℕ) (a : (Fin n → ι) → R) (s : Fin (n+1) → ι) :
    numeratorD f (N+k) (fun t => denominator f t ^ k * a t) s =
      denominator f s ^ k * numeratorD f N a s := by
  simp only [numeratorD, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← factor f s i, mul_pow, pow_add]
  ring

private theorem common_denominator [Fintype ι] (c : Cochain f n) :
    ∃ (N : ℕ) (a : (Fin n → ι) → R), fraction f N a = c := by
  classical
  choose m b hb using fun s => Away.surj (denominator f s) (c s)
  let N := univ.sup m
  refine ⟨N, fun s => b s * denominator f s ^ (N - m s), ?_⟩
  funext s
  apply (Away.algebraMap_pow_isUnit (S := Localization.Away (denominator f s)) (denominator f s) N).mul_right_cancel
  rw [clear_fraction, map_mul, map_pow, ← hb s, mul_assoc, ← pow_add,
    Nat.add_sub_of_le (le_sup (mem_univ s))]

private theorem clear_zero [Fintype ι] (N : ℕ) (a : (Fin n → ι) → R)
    (h : fraction f N a = 0) : ∃ k : ℕ, ∀ s, denominator f s ^ k * a s = 0 := by
  classical
  have hl (s : Fin n → ι) : algebraMap R (Localization.Away (denominator f s)) (a s) = 0 := by
    rw [← clear_fraction f N a s, h]
    exact zero_mul _
  choose k hk using fun s => Away.exists_of_eq (denominator f s)
    (show algebraMap R (Localization.Away (denominator f s)) (a s) = algebraMap R _ 0 by
      rw [hl, map_zero])
  refine ⟨univ.sup k, fun s => ?_⟩
  have hs := hk s
  rw [mul_zero] at hs
  have hm : k s ≤ univ.sup k := le_sup (mem_univ s)
  rw [← Nat.sub_add_cancel hm, pow_add, mul_assoc, hs, mul_zero]

private theorem partition [Fintype ι] (hf : Ideal.span (Set.range f) = ⊤) (N : ℕ) :
    ∃ u : ι → R, ∑ j, u j * f j ^ N = 1 := by
  apply Ideal.mem_span_range_iff_exists_fun.mp
  have h := Ideal.span_pow_eq_top _ hf N
  rw [← Set.range_comp] at h
  rw [show Ideal.span (Set.range fun j => f j ^ N) = ⊤ from h]
  trivial

private theorem numeratorD_squared (N : ℕ) (a : (Fin n → ι) → R) (s : Fin (n+2) → ι) :
    numeratorD f N (numeratorD f N a) s = 0 := by
  simp only [numeratorD, Finset.mul_sum, Fin.sum_sum_eq_sum_triangle_add,
    Fin.val_castSucc, Fin.val_succ]
  apply Finset.sum_eq_zero
  intro i _
  apply Finset.sum_eq_zero
  intro j hj
  rw [Finset.mem_Ici] at hj
  have h₁ : i.castSucc.removeNth s j = s j.succ := by
    simp [Fin.removeNth, Fin.succAbove_of_le_castSucc, hj]
  have h₂ : j.succ.removeNth s i = s i.castSucc := by
    simp [Fin.removeNth, Fin.succAbove_of_castSucc_lt, hj]
  have h₃ : j.removeNth (i.castSucc.removeNth s) = i.removeNth (j.succ.removeNth s) := by
    rw [Fin.removeNth_removeNth_eq_swap]
    simp [Fin.predAbove, not_lt_of_ge hj, Fin.succAbove]
  rw [h₁, h₂, h₃, pow_succ]
  ring

/-- The alternating restrictions square to zero on the actual localizations. -/
theorem differential_squared [Fintype ι] (c : Cochain f n) :
    differential f (differential f c) = 0 := by
  obtain ⟨N, a, rfl⟩ := common_denominator f c
  rw [differential_fraction, differential_fraction]
  funext s
  simp [fraction, numeratorD_squared]

private theorem delete_first (s : Fin n → ι) (j : ι) :
    (0 : Fin (n+1)).removeNth (Fin.cons (α := fun _ => ι) j s) = s := by
  funext i
  simp [Fin.removeNth]

private theorem delete_after_first (s : Fin (n+1) → ι) (j : ι) (i : Fin (n+1)) :
    i.succ.removeNth (Fin.cons (α := fun _ => ι) j s) = Fin.cons (α := fun _ => ι) j (i.removeNth s) := by
  funext l
  refine Fin.cases ?_ (fun k => ?_) l
  · simp [Fin.removeNth]
  · simp [Fin.removeNth]

private theorem contract [Fintype ι] (N : ℕ) (u : ι → R)
    (hu : ∑ j, u j * f j ^ N = 1) (a : (Fin (n+1) → ι) → R)
    (ha : ∀ s, numeratorD f N a s = 0) :
    ∃ b : (Fin n → ι) → R, numeratorD f N b = a := by
  classical
  refine ⟨fun t => ∑ j, u j * a (Fin.cons (α := fun _ => ι) j t), ?_⟩
  funext s
  have h (j : ι) : (∑ i : Fin (n+1), (-1 : R) ^ i.val * f (s i) ^ N *
      a (Fin.cons (α := fun _ => ι) j (i.removeNth s))) = f j ^ N * a s := by
    have eq := ha (Fin.cons (α := fun _ => ι) j s)
    unfold numeratorD at eq
    rw [Fin.sum_univ_succ] at eq
    simp only [ Fin.val_zero, pow_zero, one_mul, delete_first,
      Fin.cons_zero, Fin.val_succ, pow_succ, Fin.cons_succ, delete_after_first, mul_neg_one,
      neg_mul, Finset.sum_neg_distrib, add_neg_eq_zero] at eq
    exact eq.symm
  unfold numeratorD
  simp_rw [Finset.mul_sum]
  rw [sum_comm]
  calc
    _ = ∑ j, u j * (∑ i, (-1 : R) ^ i.val * f (s i) ^ N *
          a (Fin.cons (α := fun _ => ι) j (i.removeNth s))) := by
      apply sum_congr rfl
      intro j _
      rw [mul_sum]
      apply sum_congr rfl
      intro i _
      ring
    _ = _ := by simp_rw [h, ← mul_assoc]; rw [← sum_mul, hu, one_mul]

/-- For a finite distinguished cover of an affine scheme, every augmented
Čech cocycle in tuple length at least one has a primitive. This includes
gluing at length one and vanishing of all positive Čech cohomology. -/
theorem cocycle_is_boundary [Fintype ι] (hf : Ideal.span (Set.range f) = ⊤)
    (c : Cochain f (n+1)) (hc : differential f c = 0) :
    ∃ b : Cochain f n, differential f b = c := by
  obtain ⟨N, a, rfl⟩ := common_denominator f c
  rw [differential_fraction] at hc
  obtain ⟨k, hk⟩ := clear_zero f N _ hc
  have hclosed (s : Fin (n+2) → ι) :
      numeratorD f (N+k) (fun t => denominator f t ^ k * a t) s = 0 := by
    rw [scale_numeratorD, hk]
  obtain ⟨u, hu⟩ := partition f hf (N+k)
  obtain ⟨b, hb⟩ := contract f (N+k) u hu _ hclosed
  exact ⟨fraction f (N+k) b, by rw [differential_fraction, hb, scale_fraction]⟩

end
end BinomialPowerSums.AffineCech
