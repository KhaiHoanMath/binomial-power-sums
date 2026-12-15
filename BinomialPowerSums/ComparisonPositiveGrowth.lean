import BinomialPowerSums.ComparisonPositiveTaylor
import BinomialPowerSums.ComparisonPositiveProducts

/-! # Integral polynomial bounds on Taylor coefficients

Weights count the total degree in a fixed finite collection of elements.
In particular no rational scalar is available at weight zero unless it
is an integer in the algebra. The same finite alphabet works at every
order. Inversion is allowed for any unit, with its inverse adjoined to
the alphabet once.
-/

namespace BinomialPowerSums.AffineComparison
open PeriodSubquotient RelativePeriodAlgebra GeometricObstruction.Ramified.Arithmetic
open scoped Differential Classical
noncomputable section
local notation "K" => RatFunc ℚ
local notation "z" => (RatFunc.X : K)
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] rationalParameter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

variable {A : Type} [CommRing A] [Algebra K A] (P : Derivation ℤ A A)
  (hP : ∀ r : K, P (algebraMap K A r) = algebraMap K A r′)

/-- The integer linear combinations of words of length at most n in s. -/
inductive Weight (s : Finset A) : ℕ → A → Prop
  | zero (n : ℕ) : Weight s n 0
  | one : Weight s 0 1
  | atom (x : A) (hx : x ∈ s) : Weight s 1 x
  | neg {n : ℕ} {x : A} (hx : Weight s n x) : Weight s n (-x)
  | add {n : ℕ} {x y : A} (hx : Weight s n x) (hy : Weight s n y) : Weight s n (x+y)
  | mul {n m : ℕ} {x y : A} (hx : Weight s n x) (hy : Weight s m y) : Weight s (n+m) (x*y)
  | raise {n m : ℕ} {x : A} (h : n ≤ m) (hx : Weight s n x) : Weight s m x

namespace Weight

variable {s t : Finset A} {n : ℕ} {x : A}

omit [Algebra K A] in
theorem mono (h : s ⊆ t) (hx : Weight s n x) : Weight t n x := by
  induction hx with
  | zero => exact .zero _
  | one => exact .one
  | atom a ha => exact .atom _ (h ha)
  | neg _ ih => exact .neg ih
  | add _ _ h g => exact .add h g
  | mul _ _ h g => exact .mul h g
  | raise h _ ih => exact .raise h ih

omit [Algebra K A] in
theorem sum {ι : Type} (f : ι → A) (I : Finset ι) (h : ∀ i ∈ I, Weight s n (f i)) :
    Weight s n (∑ i ∈ I, f i) := by
  induction I using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact .zero _
  | @insert i I hi ih =>
    rw [Finset.sum_insert hi]
    exact .add (h i (Finset.mem_insert_self ..)) (ih fun j hj =>
      h j (Finset.mem_insert_of_mem hj))

end Weight

/-- Linear growth in one finite set of generators, uniformly in the order. -/
def Moderate (x : A) : Prop :=
  ∃ (s : Finset A) (c : ℕ), ∀ n, Weight s (c*(n+1)) (taylor (functions P hP) x n)

local notation "T" => taylor (functions P hP)

theorem taylor_mul (x y : A) (n : ℕ) :
    T (x*y) n = ∑ i ∈ Finset.range (n+1), T x (n-i) * T y i := by
  let D := (functions P hP).deriv
  have hm : ∀ a b, D (a*b) = D a * b + a * D b := by
    intro a b
    change P (a*b) = P a * b + a * P b
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,add_comm,mul_comm b]
  change (z^n / (n.factorial : K)) • D^[n] (x*y) = _
  rw [iterate_action D D (· * ·) hm,Finset.smul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hle : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have h : (z^n / (n.factorial : K)) * (n.choose i : K) =
      (z^(n-i) / ((n-i).factorial : K)) * (z^i / (i.factorial : K)) := by
    have h₁ : (n.factorial : K) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
    have h₂ : (i.factorial : K) ≠ 0 := by exact_mod_cast i.factorial_ne_zero
    have h₃ : ((n-i).factorial : K) ≠ 0 := by exact_mod_cast (n-i).factorial_ne_zero
    have hc : (n.choose i : K) * (i.factorial : K) * ((n-i).factorial : K) = n.factorial :=
      by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hle
    have hz : z^n = z^(n-i) * z^i := by rw [← pow_add,Nat.sub_add_cancel hle]
    field_simp
    rw [hz,← hc]
    ring
  rw [← Nat.cast_smul_eq_nsmul K,smul_smul,h,mul_smul,← mul_smul_comm,← smul_mul_assoc]
  rfl

theorem taylor_add (x y : A) (n : ℕ) : T (x+y) n = T x n + T y n := by
  let D := (functions P hP).deriv
  have h : D^[n] (x+y) = D^[n] x + D^[n] y := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [Function.iterate_succ_apply',ih,map_add]
  exact (congrArg ((z^n / (n.factorial : K)) • ·) h).trans (smul_add ..)

theorem taylor_vanish {x : A} (hx : P x = 0) (n : ℕ) : T x (n+1) = 0 := by
  have hd : (functions P hP).deriv^[n+1] x = 0 := by
    induction n with
    | zero => exact hx
    | succ n ih => rw [Function.iterate_succ_apply',ih,map_zero]
  rw [taylor,hd,smul_zero]

namespace Moderate

variable {P hP} {x y : A}

theorem fixed (hP : ∀ r : K, P (algebraMap K A r) = algebraMap K A r′)
    (h : P x = 0) : Moderate P hP x := by
  refine ⟨{x},1,fun n => ?_⟩
  cases n with
  | zero => rw [taylor_zero]; exact .atom _ (Finset.mem_singleton_self _)
  | succ n => rw [taylor_vanish P hP h]; exact .zero _

theorem add (hx : Moderate P hP x) (hy : Moderate P hP y) : Moderate P hP (x+y) := by
  obtain ⟨s,c,hc⟩ := hx
  obtain ⟨t,d,hd⟩ := hy
  refine ⟨s ∪ t,c+d,fun n => ?_⟩
  rw [taylor_add,add_mul]
  exact .add (.raise (Nat.le_add_right ..) ((hc n).mono Finset.subset_union_left))
    (.raise (Nat.le_add_left ..) ((hd n).mono Finset.subset_union_right))

theorem mul (hx : Moderate P hP x) (hy : Moderate P hP y) : Moderate P hP (x*y) := by
  obtain ⟨s,c,hc⟩ := hx
  obtain ⟨t,d,hd⟩ := hy
  refine ⟨s ∪ t,c+d,fun n => ?_⟩
  rw [taylor_mul,add_mul]
  apply Weight.sum
  intro i hi
  have hle := Finset.mem_range.mp hi
  exact .raise (Nat.add_le_add (Nat.mul_le_mul_left c (by omega : n-i+1 ≤ n+1))
    (Nat.mul_le_mul_left d (by omega : i+1 ≤ n+1)))
    (.mul ((hc _).mono Finset.subset_union_left) ((hd i).mono Finset.subset_union_right))

end Moderate

end
end BinomialPowerSums.AffineComparison
