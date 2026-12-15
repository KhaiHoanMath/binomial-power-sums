import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic.Ring
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Matrix.Basic

-- SOURCE: BinomialPowerSums/SeedPropagationLine.lean

/-!
# Rigidity of polynomial invariant lines in the tensor jet system

Give a monomial in coordinate `i` weight `g i + r * n`, where `n` is its
power of `x`. Both parts of the jet connection `A + x B` raise weight by one.
In this file the matrices act on the **coefficients of relations**, so the
constant part raises the jet index. Normality of `A + B` gives an elementary
rigidity argument at the largest weight with nonconstant coefficients.
-/

namespace BinomialPowerSums.SeedPropagation

open Polynomial Matrix Finset
noncomputable section

variable {ι K : Type*} [Fintype ι] [Field K]
variable {r : ℕ} {g : ι → ℕ} {A B : Matrix ι ι K} {p : ι → K[X]} {q : K[X]}

/-- A polynomial section spans an invariant line, with scalar multiplier `q`. -/
def LineEquation (A B : Matrix ι ι K) (p : ι → K[X]) (q : K[X]) : Prop :=
  ∀ i, X * derivative (p i) +
    ∑ j, (C (A i j) * p j + C (B i j) * (X * p j)) = q * p i

theorem LineEquation.coefficients (h : LineEquation A B p q) (i : ι) (n : ℕ) :
    (n : K) * (p i).coeff n +
      ∑ j, (A i j * (p j).coeff n + B i j * (X * p j).coeff n) = (q * p i).coeff n := by
  have hc := congrArg (fun f : K[X] => f.coeff n) (h i)
  have hd : (X * derivative (p i)).coeff n = (n : K) * (p i).coeff n := by
    cases n with
    | zero => simp
    | succ n => rw [coeff_X_mul, coeff_derivative, mul_comm, Nat.cast_succ]
  simpa only [coeff_add, finsetSum_coeff, coeff_C_mul, hd] using hc

/-- The most highly graded leading term of the section excludes every
nonconstant scalar multiplier, since the wrap-around part lowers the grade. -/
theorem LineEquation.scalar_constant (h : LineEquation A B p q)
    (hB : ∀ i j, B i j ≠ 0 → g i < g j)
    (hp : ∃ i, p i ≠ 0) : q.natDegree = 0 := by
  classical
  by_contra hq
  let S := univ.filter (fun i => p i ≠ 0)
  have hS : S.Nonempty := by
    obtain ⟨a, ha⟩ := hp
    exact ⟨a, mem_filter.mpr ⟨mem_univ _, ha⟩⟩
  obtain ⟨a, ha, hmax⟩ := exists_max_image S (fun i => (p i).natDegree) hS
  let T := S.filter (fun i => (p i).natDegree = (p a).natDegree)
  obtain ⟨i, hi, htop⟩ := exists_max_image T g ⟨a, mem_filter.mpr ⟨ha, rfl⟩⟩
  obtain ⟨hiS, hiD⟩ := mem_filter.mp hi
  have hi' := (mem_filter.mp hiS).2
  let n := q.natDegree + (p i).natDegree
  have hlo (j : ι) : (p j).natDegree < n := by
    by_cases hj : p j = 0
    · simp only [hj, natDegree_zero, n]; omega
    have hj' := hmax j (mem_filter.mpr ⟨mem_univ _, hj⟩)
    unfold n
    omega
  have hsum : ∑ j, (A i j * (p j).coeff n + B i j * (X * p j).coeff n) = 0 := by
    refine sum_eq_zero fun j _ => ?_
    rw [coeff_eq_zero_of_natDegree_lt (hlo j), mul_zero, zero_add]
    by_cases hb : B i j = 0
    · rw [hb, zero_mul]
    by_cases hj : p j = 0
    · simp [hj]
    have hjS : j ∈ S := mem_filter.mpr ⟨mem_univ _, hj⟩
    have hlt : (p j).natDegree < (p a).natDegree := by
      refine lt_of_le_of_ne (hmax j hjS) ?_
      intro he
      exact (hB i j hb).not_ge (htop j (mem_filter.mpr ⟨hjS, he⟩))
    have hd := natDegree_mul_le (p := (X : K[X])) (q := p j)
    rw [natDegree_X] at hd
    rw [coeff_eq_zero_of_natDegree_lt (show (X * p j).natDegree < n by unfold n; omega),
      mul_zero]
  have he := h.coefficients i n
  rw [coeff_eq_zero_of_natDegree_lt (hlo i), mul_zero, hsum, zero_add] at he
  unfold n at he
  rw [coeff_mul_degree_add_degree] at he
  exact (mul_ne_zero (leadingCoeff_ne_zero.mpr (fun hz => hq (by simp [hz])))
    (leadingCoeff_ne_zero.mpr hi')) he.symm

/-- A section nonvanishing at the origin has zero scalar multiplier there. -/
theorem LineEquation.scalar_zero (h : LineEquation A B p q)
    (hA : ∀ i j, A i j ≠ 0 → g j < g i) (hB : ∀ i j, B i j ≠ 0 → g i < g j)
    (hp : ∃ i, (p i).coeff 0 ≠ 0) : q = 0 := by
  classical
  have hq := h.scalar_constant hB (by
    obtain ⟨i, hi⟩ := hp
    exact ⟨i, fun hz => hi (by rw [hz, coeff_zero])⟩)
  let S := univ.filter (fun i => (p i).coeff 0 ≠ 0)
  have hS : S.Nonempty := by
    obtain ⟨a, ha⟩ := hp
    exact ⟨a, mem_filter.mpr ⟨mem_univ _, ha⟩⟩
  obtain ⟨i, hi, hmin⟩ := exists_min_image S g hS
  have hsum : ∑ j, A i j * (p j).coeff 0 = 0 := by
    refine sum_eq_zero fun j _ => ?_
    by_cases ha : A i j = 0
    · rw [ha, zero_mul]
    have hz : (p j).coeff 0 = 0 := by
      by_contra hj
      exact (hA i j ha).not_ge (hmin j (mem_filter.mpr ⟨mem_univ _, hj⟩))
    rw [hz, mul_zero]
  have he := h.coefficients i 0
  have he' : q.coeff 0 * (p i).coeff 0 = 0 := by
    simpa [hsum] using he.symm
  rw [eq_C_of_natDegree_eq_zero hq, (mul_eq_zero.mp he').resolve_right (mem_filter.mp hi).2,
    map_zero]

/-- The coefficient at a specified total weight, extended by zero in each
coordinate whose grade or congruence class prevents it from occurring. -/
open scoped Classical in
def piece (g : ι → ℕ) (r : ℕ) (p : ι → K[X]) (d : ℕ) (i : ι) : K :=
  if h : ∃ n, g i + r * n = d then (p i).coeff h.choose else 0

theorem piece_eq (hr : 0 < r) (d : ℕ) (i : ι) (n : ℕ) (he : g i + r * n = d) :
    piece g r p d i = (p i).coeff n := by
  have h : ∃ m, g i + r * m = d := ⟨n, he⟩
  rw [piece, dif_pos h]
  exact congrArg _ (Nat.eq_of_mul_eq_mul_left hr (Nat.add_left_cancel (h.choose_spec.trans he.symm)))

/-- Grade restrictions for the transposed Bessel jet connection. -/
structure Grading (g : ι → ℕ) (r : ℕ) (A B : Matrix ι ι K) : Prop where
  order : 2 ≤ r
  raise : ∀ i j, A i j ≠ 0 → g j + 1 = g i
  wrap : ∀ i j, B i j ≠ 0 → g j + 1 = g i + r

theorem Grading.piece_mulVec (hg : Grading g r A B) (h : LineEquation A B p 0)
    (d : ℕ) (i : ι) (n : ℕ) (he : g i + r * n = d + 1) :
    ((A+B) *ᵥ piece g r p d) i = -((n : K) * (p i).coeff n) := by
  have hr := hg.order
  have hc := h.coefficients i n
  rw [zero_mul, coeff_zero] at hc
  rw [← eq_neg_of_add_eq_zero_right hc]
  change ∑ j, (A+B) i j * piece g r p d j = _
  refine sum_congr rfl fun j _ => ?_
  rw [Matrix.add_apply, add_mul]
  congr 1
  · by_cases ha : A i j = 0
    · rw [ha, zero_mul, zero_mul]
    have := hg.raise i j ha
    rw [piece_eq (g := g) (p := p) (by omega : 0 < r) d j n (by omega)]
  · by_cases hb : B i j = 0
    · rw [hb, zero_mul, zero_mul]
    have hw := hg.wrap i j hb
    cases n with
    | zero =>
      have hne : ¬ ∃ m, g j + r * m = d := by
        rintro ⟨m, hm⟩
        rw [Nat.mul_zero] at he
        omega
      rw [piece, dif_neg hne, coeff_X_mul_zero]
    | succ n =>
      rw [Nat.mul_succ] at he
      rw [piece_eq (g := g) (p := p) (by omega : 0 < r) d j n (by omega), coeff_X_mul]


theorem Grading.top (hg : Grading g r A B) (h : LineEquation A B p 0)
    (d : ℕ) (hd : ∀ i n, 0 < n → d < g i + r*n → (p i).coeff n = 0) :
    (A+B) *ᵥ piece g r p d = 0 := by
  funext i
  by_cases hi : ∃ n, g i + r*n = d+1
  · obtain ⟨n, hn⟩ := hi
    rw [hg.piece_mulVec h d i n hn, Pi.zero_apply]
    by_cases hn' : n = 0
    · simp [hn']
    · rw [hd i n (by omega) (by omega), mul_zero, neg_zero]
  change ∑ j, (A+B) i j * piece g r p d j = 0
  refine sum_eq_zero fun j _ => ?_
  by_cases hj : ∃ n, g j + r*n = d
  · obtain ⟨n, hn⟩ := hj
    have ha : A i j = 0 := by
      by_contra hne
      have := hg.raise i j hne
      exact hi ⟨n, by omega⟩
    have hb : B i j = 0 := by
      by_contra hne
      have := hg.wrap i j hne
      exact hi ⟨n+1, by rw [Nat.mul_succ]; omega⟩
    rw [Matrix.add_apply, ha, hb, add_zero, zero_mul]
  · rw [piece, dif_neg hj, mul_zero]

variable [LinearOrder K] [IsStrictOrderedRing K]

/-- Normality identifies the left and right nullspaces. -/
theorem left_kernel {M : Matrix ι ι K} (hn : M * Mᵀ = Mᵀ * M) {v : ι → K}
    (hv : M *ᵥ v = 0) : v ᵥ* M = 0 := by
  apply dotProduct_self_eq_zero.mp
  rw [← dotProduct_mulVec v M, ← mulVec_transpose M v, mulVec_mulVec, hn,
    ← mulVec_mulVec, hv, mulVec_zero, dotProduct_zero]

/-- The Euler terms at top weight cannot cancel. Their pairing with that
weight is a sum of squares with nonnegative integral multipliers. -/
theorem Grading.vanish_top (hg : Grading g r A B) (h : LineEquation A B p 0)
    (hn : (A+B) * (A+B)ᵀ = (A+B)ᵀ * (A+B))
    (d : ℕ) (ht : (A+B) *ᵥ piece g r p (d+1) = 0)
    (i : ι) (n : ℕ) (hp : 0 < n) (he : g i + r*n = d+1) :
    (p i).coeff n = 0 := by
  let v := piece g r p (d+1)
  let w := (A+B) *ᵥ piece g r p d
  have hr := hg.order
  have hz : v ⬝ᵥ w = 0 := by
    unfold w v
    rw [dotProduct_mulVec, left_kernel hn ht, zero_dotProduct]
  have hnn (j : ι) (_ : j ∈ (univ : Finset ι)) : v j * w j ≤ 0 := by
    by_cases hj : ∃ m, g j + r*m = d+1
    · obtain ⟨m, hm⟩ := hj
      unfold v w
      rw [piece_eq (g := g) (p := p) (by omega : 0 < r) _ j m hm, hg.piece_mulVec h d j m hm,
        mul_neg, mul_left_comm, neg_nonpos]
      exact mul_nonneg (Nat.cast_nonneg _) (mul_self_nonneg _)
    · simp only [v, piece, dif_neg hj, zero_mul, le_refl]
  have hi := (sum_eq_zero_iff_of_nonpos hnn).mp hz i (mem_univ _)
  unfold v w at hi
  rw [piece_eq (g := g) (p := p) (by omega : 0 < r) _ i n he, hg.piece_mulVec h d i n he] at hi
  by_contra hne
  exact mul_ne_zero hne (neg_ne_zero.mpr (mul_ne_zero (Nat.cast_ne_zero.mpr hp.ne') hne)) hi

/-- In the normal graded jet system, every polynomial invariant line
whose section is nonzero at the origin has constant coordinates. -/
theorem Grading.constant (hg : Grading g r A B) (h : LineEquation A B p q)
    (hn : (A+B) * (A+B)ᵀ = (A+B)ᵀ * (A+B))
    (hp : ∃ i, (p i).coeff 0 ≠ 0) :
    q = 0 ∧ ∀ i, p i = C ((p i).coeff 0) := by
  classical
  have hr := hg.order
  have hq : q = 0 := h.scalar_zero (g := g)
    (fun i j hne => by have := hg.raise i j hne; omega)
    (fun i j hne => by have := hg.wrap i j hne; omega) hp
  subst q
  refine ⟨rfl, fun i => eq_C_of_natDegree_eq_zero ?_⟩
  by_contra hd
  let S := univ.filter (fun j => 0 < (p j).natDegree)
  have hi : i ∈ S := mem_filter.mpr ⟨mem_univ _, Nat.pos_of_ne_zero hd⟩
  obtain ⟨j, hj, hmax⟩ := exists_max_image S (fun j => g j + r*(p j).natDegree) ⟨i, hi⟩
  have hpos := (mem_filter.mp hj).2
  have hrp := Nat.mul_pos (show 0 < r by omega) hpos
  obtain ⟨d, he⟩ := Nat.exists_eq_succ_of_ne_zero (show g j + r*(p j).natDegree ≠ 0 by omega)
  have ht : (A+B) *ᵥ piece g r p (d+1) = 0 := by
    apply hg.top h
    intro k n hn' hgt
    apply coeff_eq_zero_of_natDegree_lt
    by_contra hkn
    have hk : k ∈ S := mem_filter.mpr ⟨mem_univ _, by omega⟩
    have hh := hmax k hk
    have := Nat.mul_le_mul_left r (not_lt.mp hkn)
    omega
  have hz := hg.vanish_top h hn d ht j _ hpos he
  rw [coeff_natDegree, leadingCoeff_eq_zero] at hz
  simp [hz] at hpos

end
end BinomialPowerSums.SeedPropagation


-- SOURCE: BinomialPowerSums/SeedPropagationTensor.lean

/-!
# Polynomial invariant lines in arbitrary signed Bessel tensor powers

There is one factor of the equation `δ^r y = ε x y` for each index in
a finite type `J`. The two coefficients of the transposed connection
act on relations between jet products. At `x = 1` their sum is normal,
because every factor acts by a signed cyclic permutation commuting with
all the other factors and their transposes.
-/

namespace BinomialPowerSums.SeedPropagation.Tensor

open Matrix Polynomial Finset Function
noncomputable section

variable {J K : Type*} [Fintype J] [DecidableEq J] [Field K] {s : ℕ}

/-- Multi-indices of jets, each of order strictly less than `s+1`. -/
abbrev Index (J : Type*) (s : ℕ) := J → Fin (s+1)

def grade (a : Index J s) : ℕ := ∑ j, (a j).val

def prev (j : J) (a : Index J s) : Index J s := update a j (a j - 1)
def next (j : J) (a : Index J s) : Index J s := update a j (a j + 1)

@[simp] theorem next_prev (j : J) (a : Index J s) : next j (prev j a) = a := by
  simp [prev, next]

@[simp] theorem prev_next (j : J) (a : Index J s) : prev j (next j a) = a := by
  simp [prev, next]

theorem commute {i j : J} (h : i ≠ j) (a : Index J s) :
    next j (prev i a) = prev i (next j a) := by
  simp only [next, prev, update_of_ne h, update_of_ne h.symm, update_comm h]

/-- A single factor, evaluated at `x=1`. -/
def cycle (s : ℕ) (ε : J → K) (j : J) : Matrix (Index J s) (Index J s) K :=
  Matrix.of fun a b => if prev j a = b then (if a j = 0 then ε j else 1) else 0

theorem cycle_apply (ε : J → K) (j : J) (v : Index J s → K) (a : Index J s) :
    (cycle s ε j *ᵥ v) a = (if a j = 0 then ε j else 1) * v (prev j a) := by
  simp [Matrix.mulVec, dotProduct, cycle, ite_mul]

theorem cycle_transpose_apply (ε : J → K) (j : J) (v : Index J s → K) (a : Index J s) :
    ((cycle s ε j)ᵀ *ᵥ v) a =
      (if next j a j = 0 then ε j else 1) * v (next j a) := by
  have he (b : Index J s) : prev j b = a ↔ b = next j a := by
    constructor
    · intro h
      rw [← h, next_prev]
    · rintro rfl
      rw [prev_next]
  simp [Matrix.mulVec, dotProduct, cycle, he, ite_mul]

theorem cycle_commutes_transpose (s : ℕ) (ε : J → K) (hε : ∀ j, ε j * ε j = 1) (i j : J) :
    cycle s ε i * (cycle s ε j)ᵀ = (cycle s ε j)ᵀ * cycle s ε i := by
  apply Matrix.mulVec_injective
  funext v a
  rw [← mulVec_mulVec, ← mulVec_mulVec, cycle_apply, cycle_transpose_apply,
    cycle_transpose_apply, cycle_apply]
  by_cases hij : i = j
  · subst j
    simp only [next_prev, prev_next, ← mul_assoc]
    split_ifs <;> simp [hε]
  · have h1 : next j a i = a i := update_of_ne hij _ _
    have h2 : next j (prev i a) j = next j a j := by
      rw [commute hij]
      exact update_of_ne hij.symm _ _
    rw [h1, h2, commute hij, mul_left_comm]

theorem cycles_normal (s : ℕ) (ε : J → K) (hε : ∀ j, ε j * ε j = 1) :
    (∑ i, cycle s ε i) * (∑ i, cycle s ε i)ᵀ =
      (∑ i, cycle s ε i)ᵀ * (∑ i, cycle s ε i) := by
  rw [transpose_sum, Finset.sum_mul, Finset.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  exact sum_congr rfl fun j _ => cycle_commutes_transpose s ε hε i j

/-- The coefficient of the connection that raises one jet index. -/
def raise (s : ℕ) (ε : J → K) : Matrix (Index J s) (Index J s) K :=
  Matrix.of fun a b => ∑ j, if a j = 0 then 0 else cycle s ε j a b

/-- The coefficient multiplying `x` when a jet wraps from order `s` to zero. -/
def wrap (s : ℕ) (ε : J → K) : Matrix (Index J s) (Index J s) K :=
  Matrix.of fun a b => ∑ j, if a j = 0 then cycle s ε j a b else 0

theorem raise_add_wrap (s : ℕ) (ε : J → K) : raise s ε + wrap s ε = ∑ j, cycle s ε j := by
  ext a b
  rw [Matrix.add_apply, Matrix.sum_apply]
  simp only [raise, wrap, Matrix.of_apply, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  split <;> simp

theorem grade_prev (j : J) (a : Index J s) :
    grade (prev j a) + 1 = grade a + if a j = 0 then s+1 else 0 := by
  have hsum : ∑ i ∈ univ.erase j, (prev j a i).val = ∑ i ∈ univ.erase j, (a i).val := by
    refine sum_congr rfl fun i hi => ?_
    rw [prev, update_of_ne (mem_erase.mp hi).1]
  unfold grade
  rw [← sum_erase_add _ _ (mem_univ j), hsum,
    ← sum_erase_add _ (fun i => (a i).val) (mem_univ j)]
  simp only [prev, update_self]
  by_cases hj : a j = 0
  · rw [if_pos hj, hj, zero_sub, Fin.coe_neg_one, Fin.val_zero]
    omega
  · have hpos := (Fin.val_ne_zero_iff.mpr hj)
    rw [if_neg hj, Fin.val_sub_one_of_ne_zero hj]
    omega

theorem grading (hs : 0 < s) (ε : J → K) : Grading grade (s+1) (raise s ε) (wrap s ε) := by
  refine ⟨by omega, ?_, ?_⟩
  · intro a b hab
    by_contra h
    apply hab
    refine sum_eq_zero fun j _ => ?_
    by_cases hj : a j = 0
    · rw [if_pos hj]
    have hne : prev j a ≠ b := by
      rintro rfl
      exact h (by simpa only [if_neg hj, add_zero] using grade_prev j a)
    simp [cycle, hne]
  · intro a b hab
    by_contra h
    apply hab
    refine sum_eq_zero fun j _ => ?_
    by_cases hj : a j = 0
    · have hne : prev j a ≠ b := by
        rintro rfl
        exact h (by simpa only [if_pos hj] using grade_prev j a)
      simp [cycle, hne]
    rw [if_neg hj]

/-- For any number of factors, each independently signed, polynomial
invariant lines are constant after choosing a generator nonzero at zero. -/
theorem invariant_line_constant [LinearOrder K] [IsStrictOrderedRing K]
    (hs : 0 < s) (ε : J → K) (hε : ∀ j, ε j * ε j = 1)
    {p : Index J s → K[X]} {q : K[X]} (h : LineEquation (raise s ε) (wrap s ε) p q)
    (hp : ∃ a, (p a).coeff 0 ≠ 0) :
    q = 0 ∧ ∀ a, p a = C ((p a).coeff 0) := by
  apply (grading hs ε).constant h _ hp
  rw [raise_add_wrap]
  exact cycles_normal s ε hε

end
end BinomialPowerSums.SeedPropagation.Tensor
