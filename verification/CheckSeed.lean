import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic.Ring
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Group.Fin.Basic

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

open scoped Classical in
/-- The coefficient at a specified total weight, extended by zero in each
coordinate whose grade or congruence class prevents it from occurring. -/
def piece (g : ι → ℕ) (r : ℕ) (p : ι → K[X]) (d : ℕ) (i : ι) : K :=
  if h : ∃ n, g i + r * n = d then (p i).coeff h.choose else 0

omit [Fintype ι] in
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


-- SOURCE: BinomialPowerSums/SeedPropagationLift.lean

/-!
# Passing the normal grading to the action on minors

A connection on row relations induces a connection on all maximal minors
of a matrix of relations. We keep ordered tuples of columns, including
repetitions, so that the induced coefficient matrices are ordinary sums
of one-factor actions. Normality and the weight restrictions are preserved.
-/

namespace BinomialPowerSums.SeedPropagation

open Function Matrix Finset
noncomputable section

variable {ι J K : Type*} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J] [Field K]

def slot (j : J) (M : Matrix ι ι K) : Matrix (J → ι) (J → ι) K :=
  Matrix.of fun a b => if update a j (b j) = b then M (a j) (b j) else 0

theorem slot_apply (j : J) (M : Matrix ι ι K) (v : (J → ι) → K) (a : J → ι) :
    (slot j M *ᵥ v) a = ∑ k, M (a j) k * v (update a j k) := by
  have he (b : J → ι) :
      slot j M a b = ∑ k, if update a j k = b then M (a j) k else 0 := by
    rw [sum_eq_single (b j)]
    · simp only [slot, Matrix.of_apply]
    · intro k _ hk
      exact if_neg (fun he => hk (by simpa using congrFun he j))
    · exact fun h => (h (mem_univ _)).elim
  simp only [Matrix.mulVec, dotProduct, he, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp [ite_mul]

omit [Fintype ι] in
theorem slot_transpose (j : J) (M : Matrix ι ι K) : (slot j M)ᵀ = slot j Mᵀ := by
  ext a b
  have he : update b j (a j) = a ↔ update a j (b j) = b := by
    constructor
    · intro h
      conv_lhs => arg 1; rw [← h]
      simp
    · intro h
      conv_lhs => arg 1; rw [← h]
      simp
  simp only [slot, Matrix.transpose_apply, Matrix.of_apply, he]

theorem slot_mul (j : J) (M N : Matrix ι ι K) :
    slot j M * slot j N = slot j (M*N) := by
  apply Matrix.mulVec_injective
  funext v a
  rw [← mulVec_mulVec, slot_apply, slot_apply]
  simp only [slot_apply, update_self, update_idem, Matrix.mul_apply,
    Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

theorem slot_commute {i j : J} (h : i ≠ j) (M N : Matrix ι ι K) :
    slot i M * slot j N = slot j N * slot i M := by
  apply Matrix.mulVec_injective
  funext v a
  rw [← mulVec_mulVec, ← mulVec_mulVec]
  simp only [slot_apply, update_of_ne h, update_of_ne h.symm, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
  rw [update_comm h, mul_left_comm]

def liftMatrix (J : Type*) [Fintype J] [DecidableEq J] (M : Matrix ι ι K) :
    Matrix (J → ι) (J → ι) K := ∑ j, slot j M

omit [Fintype ι] in
theorem liftMatrix_add (A B : Matrix ι ι K) :
    liftMatrix J (A+B) = liftMatrix J A + liftMatrix J B := by
  unfold liftMatrix
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  ext a b
  simp only [slot, Matrix.of_apply, Matrix.add_apply]
  split <;> simp

theorem liftMatrix_normal {M : Matrix ι ι K} (hn : M * Mᵀ = Mᵀ * M) :
    liftMatrix J M * (liftMatrix J M)ᵀ = (liftMatrix J M)ᵀ * liftMatrix J M := by
  unfold liftMatrix
  rw [transpose_sum, Finset.sum_mul, Finset.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  refine sum_congr rfl fun j _ => ?_
  rw [slot_transpose]
  by_cases h : i = j
  · subst j
    rw [slot_mul, slot_mul, hn]
  · exact slot_commute h _ _

def tupleGrade (g : ι → ℕ) (a : J → ι) : ℕ := ∑ i, g (a i)

omit [Fintype ι] in
theorem grade_change {g : ι → ℕ} {M : Matrix ι ι K} {c : ℕ}
    (hM : ∀ a b, M a b ≠ 0 → g b + 1 = g a + c) (a b : J → ι)
    (hne : liftMatrix J M a b ≠ 0) : tupleGrade g b + 1 = tupleGrade g a + c := by
  by_contra h
  apply hne
  rw [liftMatrix, Matrix.sum_apply]
  refine sum_eq_zero fun j _ => ?_
  rw [slot, Matrix.of_apply]
  split
  next he =>
    by_contra hne'
    have hc := hM _ _ hne'
    have heq : ∑ i ∈ univ.erase j, g (a i) = ∑ i ∈ univ.erase j, g (b i) := by
      refine sum_congr rfl fun i hi => ?_
      exact congrArg g (by simpa only [update_of_ne (mem_erase.mp hi).1] using congrFun he i)
    apply h
    unfold tupleGrade
    rw [← sum_erase_add _ (fun i => g (a i)) (mem_univ j), heq,
      ← sum_erase_add _ (fun i => g (b i)) (mem_univ j)]
    omega
  next => rfl

omit [Fintype ι] in
theorem Grading.lift {g : ι → ℕ} {r : ℕ} {A B : Matrix ι ι K} (hg : Grading g r A B) :
    Grading (tupleGrade g) r (liftMatrix J A) (liftMatrix J B) := by
  refine ⟨hg.order, ?_, grade_change hg.wrap⟩
  intro a b hab
  exact grade_change (c := 0) (g := g) (M := A) hg.raise a b hab

end
end BinomialPowerSums.SeedPropagation


-- SOURCE: BinomialPowerSums/SeedPropagationMinors.lean

/-!
# The determinant line of polynomial jet relations

The connection on a stable family of rows gives a scalar connection
on their maximal minors, with scalar the trace of the change-of-basis
matrix. This is proved directly by differentiating determinants. We do
not require any minor to be invertible for that calculation.
-/

namespace BinomialPowerSums.SeedPropagation

open Function Matrix Finset Polynomial
noncomputable section

variable {J K : Type*} [Fintype J] [DecidableEq J] [Field K]

theorem derivative_det (M : Matrix J J K[X]) :
    derivative M.det = ∑ j, M.cramer (fun k => derivative (M k j)) j := by
  simp only [Matrix.cramer_apply, Matrix.det_apply', map_sum, derivative_mul, derivative_intCast,
    zero_mul, zero_add, derivative_prod_finset, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun σ _ => ?_
  rw [← prod_erase_mul _ (fun i => (M.updateCol j _) (σ i) i) (mem_univ j),
    Matrix.updateCol_self]
  congr 2
  refine prod_congr rfl fun i hi => ?_
  rw [Matrix.updateCol_ne (mem_erase.mp hi).1]

theorem cramer_trace (M Q : Matrix J J K[X]) :
    (∑ j, M.cramer (fun i => (Q*M) i j) j) = Q.trace * M.det := by
  have ht : (∑ j, M.cramer (fun i => (Q*M) i j) j) = (M.adjugate * (Q*M)).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.cramer_eq_adjugate_mulVec,
      Matrix.mul_apply, Matrix.mulVec, dotProduct]
  rw [ht, Matrix.trace_mul_comm, Matrix.mul_assoc, Matrix.mul_adjugate, Matrix.mul_smul,
    Matrix.mul_one, Matrix.trace_smul, smul_eq_mul, mul_comm]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The rows of `E` span a polynomial module of jet relations preserved
by the Euler connection. The rows of `Q` give the corresponding combinations. -/
def StableRows (A B : Matrix ι ι K) (E : Matrix J ι K[X]) (Q : Matrix J J K[X]) : Prop :=
  ∀ i k, X * derivative (E i k) +
    ∑ l, (C (A k l) * E i l + C (B k l) * (X * E i l)) = (Q*E) i k

def minor (E : Matrix J ι K[X]) (a : J → ι) : K[X] := (E.submatrix id a).det

omit [Fintype ι] [DecidableEq ι] in
theorem minor_update (E : Matrix J ι K[X]) (a : J → ι) (j : J) (l : ι) :
    minor E (update a j l) = (E.submatrix id a).cramer (fun i => E i l) j := by
  rw [minor, Matrix.cramer_apply]
  congr 1
  ext i k
  by_cases h : k = j
  · subst k
    simp
  · simp [h, Matrix.updateCol_ne]

theorem liftMatrix_sum (A : Matrix ι ι K) (w : (J → ι) → K[X]) (a : J → ι) :
    ∑ b, C (liftMatrix J A a b) * w b =
      ∑ j, ∑ l, C (A (a j) l) * w (update a j l) := by
  simp only [liftMatrix, Matrix.sum_apply, map_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun j _ => ?_
  have he (b : J → ι) :
      slot j A a b = ∑ k, if update a j k = b then A (a j) k else 0 := by
    rw [sum_eq_single (b j)]
    · simp only [slot, Matrix.of_apply]
    · intro k _ hk
      exact if_neg (fun he => hk (by simpa using congrFun he j))
    · exact fun h => (h (mem_univ _)).elim
  simp only [he, map_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp [ite_mul, apply_ite C]

theorem StableRows.minors {A B : Matrix ι ι K} {E : Matrix J ι K[X]} {Q : Matrix J J K[X]}
    (h : StableRows A B E Q) :
    LineEquation (liftMatrix J A) (liftMatrix J B) (minor E) Q.trace := by
  intro a
  let M := E.submatrix id a
  change X * derivative M.det + _ = Q.trace * M.det
  rw [derivative_det, Finset.sum_add_distrib, liftMatrix_sum A (minor E),
    liftMatrix_sum B (fun b => X * minor E b), ← cramer_trace,
    Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  have he : (fun i => (Q*M) i j) =
      (X : K[X]) • (fun i => derivative (M i j)) +
      ((∑ l, C (A (a j) l) • (fun i => E i l)) +
       (∑ l, C (B (a j) l) • ((X : K[X]) • (fun i => E i l)))) := by
    funext i
    simp only [M, Matrix.submatrix_apply, id_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_apply, ← sum_add_distrib]
    exact (h i (a j)).symm
  rw [he]
  simp only [map_add, map_sum, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_apply, minor_update, M]

theorem StableRows.constant_minors [LinearOrder K] [IsStrictOrderedRing K]
    {A B : Matrix ι ι K} {E : Matrix J ι K[X]} {Q : Matrix J J K[X]}
    {r : ℕ} {g : ι → ℕ} (h : StableRows A B E Q)
    (hg : Grading g r A B) (hn : (A+B) * (A+B)ᵀ = (A+B)ᵀ * (A+B))
    (hp : ∃ a, (minor E a).coeff 0 ≠ 0) :
    Q.trace = 0 ∧ ∀ a, minor E a = C ((minor E a).coeff 0) := by
  apply hg.lift.constant h.minors _ hp
  rw [← liftMatrix_add]
  exact liftMatrix_normal hn

end
end BinomialPowerSums.SeedPropagation


-- SOURCE: BinomialPowerSums/SeedPropagationModule.lean

/-!
# Saturated polynomial relation modules are constant

A polynomial submodule stable under the jet connection and saturated
with respect to `X` has a basis independent after reduction modulo `X`.
The maximal-minor argument then shows that every individual coefficient
of every relation is itself a constant relation.
-/

namespace BinomialPowerSums.SeedPropagation

open Function Matrix Finset Polynomial Module
noncomputable section

variable {ι K : Type*} [Fintype ι] [Field K]

def connection (A B : Matrix ι ι K) (p : ι → K[X]) (k : ι) : K[X] :=
  X * derivative (p k) + ∑ l, (C (A k l) * p l + C (B k l) * (X * p l))

/-- These two conditions hold for kernels of evaluations on horizontal
formal jets. Only saturation at the origin is needed. -/
structure Stable (A B : Matrix ι ι K) (N : Submodule K[X] (ι → K[X])) : Prop where
  saturated : ∀ p, (X : K[X]) • p ∈ N → p ∈ N
  closed : ∀ p ∈ N, connection A B p ∈ N

variable {N : Submodule K[X] (ι → K[X])} {A B : Matrix ι ι K} {m : ℕ}

def rows (b : Basis (Fin m) K[X] N) : Matrix (Fin m) ι K[X] :=
  Matrix.of fun j => (b j).val

omit [Fintype ι] in
theorem rows_repr (b : Basis (Fin m) K[X] N) (p : N) (k : ι) :
    ∑ j, b.repr p j * rows b j k = p.val k := by
  have he := congrArg (fun u : ι → K[X] => u k) (congrArg N.subtype (b.sum_repr p))
  simpa only [map_sum, map_smul, Submodule.subtype_apply, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, rows, Matrix.of_apply] using he

theorem Stable.rows_stable (h : Stable A B N) (b : Basis (Fin m) K[X] N) :
    ∃ Q, StableRows A B (rows b) Q := by
  let D : Fin m → N := fun i => ⟨_, h.closed _ (b i).prop⟩
  refine ⟨Matrix.of fun i j => b.repr (D i) j, fun i k => ?_⟩
  exact (rows_repr b (D i) k).symm

theorem Stable.independent (h : Stable A B N) (b : Basis (Fin m) K[X] N) :
    LinearIndependent K (fun i k => (rows b i k).coeff 0) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  let p : N := ∑ i, C (c i) • b i
  have hd (k : ι) : X ∣ p.val k := by
    rw [X_dvd_iff]
    have hk := congrFun hc k
    change (N.subtype (∑ i, C (c i) • b i) k).coeff 0 = 0
    simpa only [map_sum, map_smul, Submodule.subtype_apply, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, finsetSum_coeff, coeff_C_mul, rows,
      Matrix.of_apply, Pi.zero_apply] using hk
  choose t ht using hd
  have he : p.val = (X : K[X]) • t := funext ht
  have htN : t ∈ N := h.saturated t (he ▸ p.prop)
  have he' : p = (X : K[X]) • (⟨t, htN⟩ : N) := Subtype.ext he
  intro i
  have hp : b.repr p i = C (c i) := by simp [p, Finsupp.single_apply]
  rw [he', map_smul, Finsupp.smul_apply, smul_eq_mul] at hp
  simpa only [coeff_C_zero, coeff_X_mul_zero] using congrArg (fun f : K[X] => f.coeff 0) hp.symm

theorem Stable.nonzero_minor (h : Stable A B N) (b : Basis (Fin m) K[X] N) :
    ∃ a, (minor (rows b) a).coeff 0 ≠ 0 := by
  classical
  let M : Matrix (Fin m) ι K := Matrix.of fun i k => (rows b i k).coeff 0
  have hi : LinearIndependent K M.row := h.independent b
  have hr : finrank K (Submodule.span K (Set.range M.col)) = m := by
    rw [← M.rank_eq_finrank_span_cols, hi.rank_matrix, Fintype.card_fin]
  have hs := Submodule.exists_fun_fin_finrank_span_eq K (Set.range M.col)
  rw [hr] at hs
  obtain ⟨f, hf, _, hli⟩ := hs
  choose a ha using hf
  have hc : LinearIndependent K (M.submatrix id a).col := by
    have he : (M.submatrix id a).col = f := funext ha
    rw [he]
    exact hli
  have hd := ((M.submatrix id a).isUnit_iff_isUnit_det.mp
    (Matrix.linearIndependent_cols_iff_isUnit.mp hc)).ne_zero
  refine ⟨a, ?_⟩
  rw [minor, coeff_zero_eq_eval_zero, ← Polynomial.coe_evalRingHom, RingHom.map_det]
  have he : (evalRingHom (0 : K)).mapMatrix ((rows b).submatrix id a) = M.submatrix id a := by
    ext i j
    simp [M, coeff_zero_eq_eval_zero]
  rwa [he]


omit [Fintype ι] in
/-- The row of minors obtained by replacing one selected column by
each possible column is an actual polynomial relation. -/
theorem minors_mem (b : Basis (Fin m) K[X] N) (a : Fin m → ι) (j : Fin m) :
    (fun k => minor (rows b) (update a j k)) ∈ N := by
  let M := (rows b).submatrix id a
  have he : (fun k => minor (rows b) (update a j k)) =
      ∑ i, M.adjugate j i • (b i).val := by
    funext k
    rw [minor_update, Matrix.cramer_eq_adjugate_mulVec]
    simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      M, rows, Matrix.of_apply]
  rw [he]
  exact N.sum_mem (fun i _ => N.smul_mem _ (b i).prop)

omit [Fintype ι] in
theorem minors_identity (b : Basis (Fin m) K[X] N) (a : Fin m → ι) (p : N) (k : ι) :
    ∑ j, p.val (a j) * minor (rows b) (update a j k) = minor (rows b) a * p.val k := by
  let M := (rows b).submatrix id a
  let v := fun i => rows b i k
  calc
    _ = ∑ j, (∑ i, b.repr p i * M i j) * (M.cramer v j) := by
      refine sum_congr rfl fun j _ => ?_
      rw [minor_update]
      exact congrArg (fun z => z * M.cramer v j) (rows_repr b p (a j)).symm
    _ = ∑ i, b.repr p i * (M *ᵥ M.cramer v) i := by
      simp only [Finset.sum_mul, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
      rw [Finset.sum_comm]
    _ = _ := by
      rw [Matrix.mulVec_cramer, ← rows_repr b p k, Finset.mul_sum]
      refine sum_congr rfl fun i _ => ?_
      exact mul_left_comm _ _ _

/-- Projection to any single coefficient preserves an entire saturated
stable module. No choice of a frame or nonvanishing minors is assumed. -/
theorem Stable.coefficient [LinearOrder K] [IsStrictOrderedRing K]
    {g : ι → ℕ} {r : ℕ} (h : Stable A B N) (hg : Grading g r A B)
    (hn : (A+B) * (A+B)ᵀ = (A+B)ᵀ * (A+B))
    (p : ι → K[X]) (hp : p ∈ N) (n : ℕ) :
    (fun k => C ((p k).coeff n)) ∈ N := by
  classical
  obtain ⟨m, b⟩ := Submodule.basisOfPid (Pi.basisFun K[X] ι) N
  obtain ⟨Q, hQ⟩ := h.rows_stable b
  obtain ⟨a, ha⟩ := h.nonzero_minor b
  have hm := (hQ.constant_minors hg hn ⟨a, ha⟩).2
  let w := fun u => (minor (rows b) u).coeff 0
  have hw (u : Fin m → ι) : minor (rows b) u = C (w u) := hm u
  let d := w a
  have he : (fun k => C ((p k).coeff n)) =
      C d⁻¹ • ∑ j, C ((p (a j)).coeff n) • (fun k => minor (rows b) (update a j k)) := by
    funext k
    have hc := congrArg (fun f : K[X] => f.coeff n) (minors_identity b a ⟨p, hp⟩ k)
    simp only [hw, finsetSum_coeff, coeff_mul_C, coeff_C_mul] at hc
    simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply, hw, ← map_mul, ← map_sum]
    apply congrArg C
    rw [hc, ← mul_assoc, inv_mul_cancel₀ (show w a ≠ 0 from ha), one_mul]
  rw [he]
  exact N.smul_mem _ (N.sum_mem fun j _ => N.smul_mem _ (minors_mem b a j))

end
end BinomialPowerSums.SeedPropagation


-- SOURCE: BinomialPowerSums/SeedPropagationNormal.lean

/-!
# Invariant subspaces of a normal matrix over an ordered field

For the explicit projection onto a subspace use its Gram matrix.
If the subspace is invariant and the matrix is normal, the commutator
with this projection has squared Frobenius norm zero. This proof works
over the rationals, without passing to an algebraic closure.
-/

namespace BinomialPowerSums.SeedPropagation

open Matrix Finset Module
noncomputable section

variable {ι K : Type*} [Fintype ι] [Field K] [LinearOrder K] [IsStrictOrderedRing K]

theorem trace_zero (Q : Matrix ι ι K) (h : (Q * Qᵀ).trace = 0) : Q = 0 := by
  have hp (i : ι) (_ : i ∈ (univ : Finset ι)) : 0 ≤ (Q * Qᵀ) i i := by
    rw [Matrix.mul_apply]
    exact sum_nonneg fun j _ => mul_self_nonneg _
  ext i j
  have hi := (sum_eq_zero_iff_of_nonneg hp).mp h i (mem_univ _)
  have hz : Q i ⬝ᵥ Q i = 0 := hi
  exact congrFun (dotProduct_self_eq_zero.mp hz) j

theorem projection_commutes (P M : Matrix ι ι K) (hs : Pᵀ = P) (hp : P * P = P)
    (hn : M * Mᵀ = Mᵀ * M) (hc : P * M * P = M * P) : P * M = M * P := by
  have hc' : P * Mᵀ * P = P * Mᵀ := by
    have ht := congrArg Matrix.transpose hc
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul, hs,
      ← Matrix.mul_assoc] at ht
    exact ht
  apply sub_eq_zero.mp
  apply trace_zero
  rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul, hs,
    Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]
  have h₁ : P * M * (P * Mᵀ) = M * P * Mᵀ := by rw [← Matrix.mul_assoc, hc]
  have h₂ : M * P * (Mᵀ * P) = M * P * Mᵀ := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc P, hc', Matrix.mul_assoc]
  have h₃ : M * P * (P * Mᵀ) = M * P * Mᵀ := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc P, hp, Matrix.mul_assoc]
  rw [h₁, h₂, h₃, sub_self, sub_zero, Matrix.trace_sub,
    Matrix.mul_assoc, ← Matrix.mul_assoc M, hn, ← Matrix.mul_assoc Mᵀ,
    Matrix.trace_mul_comm P, Matrix.mul_assoc, hp]
  rw [Matrix.trace_mul_comm Mᵀ, ← Matrix.mul_assoc]
  exact sub_self _

/-- A symmetric projection with the specified image, constructed
over the base field even when the basis cannot be normalized there. -/
theorem exists_projection (U : Submodule K (ι → K)) :
    ∃ P : Matrix ι ι K, Pᵀ = P ∧ (∀ v, P *ᵥ v ∈ U) ∧ ∀ v ∈ U, P *ᵥ v = v := by
  classical
  let b := Module.finBasis K U
  let E : Matrix ι (Fin (finrank K U)) K := Matrix.of fun i j => (b j).val i
  have hi : LinearIndependent K E.col :=
    b.linearIndependent.map' U.subtype (Submodule.ker_subtype U)
  have hu : IsUnit (Eᵀ * E).det := by
    rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
    change Function.Injective (Eᵀ * E).mulVecLin
    rw [← LinearMap.ker_eq_bot, Matrix.ker_mulVecLin_transpose_mul_self, LinearMap.ker_eq_bot]
    exact Matrix.mulVec_injective_iff.mpr hi
  let P := E * (Eᵀ * E)⁻¹ * Eᵀ
  have he : P * E = E := by
    unfold P
    rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.mul_one]
  refine ⟨P, ?_, ?_, ?_⟩
  · unfold P
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.transpose_nonsing_inv, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.mul_assoc]
  · intro v
    unfold P
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec_eq_sum]
    exact U.sum_mem fun j _ => U.smul_mem _ (b j).prop
  · intro v hv
    let w := (⟨v, hv⟩ : U)
    have hw : E *ᵥ (fun i => b.repr w i) = v := by
      rw [Matrix.mulVec_eq_sum]
      simpa only [map_sum, map_smul, Submodule.subtype_apply] using
        congrArg U.subtype (b.sum_repr w)
    rw [← hw, Matrix.mulVec_mulVec, he]

/-- Every invariant subspace of a finite normal matrix is also invariant
under its transpose. -/
theorem transpose_invariant {M : Matrix ι ι K} (hn : M * Mᵀ = Mᵀ * M)
    (U : Submodule K (ι → K)) (hU : ∀ v ∈ U, M *ᵥ v ∈ U) (v : ι → K) (hv : v ∈ U) :
    Mᵀ *ᵥ v ∈ U := by
  obtain ⟨P, hs, hm, hf⟩ := exists_projection U
  have hp : P * P = P := by
    apply Matrix.mulVec_injective
    funext x
    rw [← Matrix.mulVec_mulVec, hf _ (hm x)]
  have hc : P * M * P = M * P := by
    apply Matrix.mulVec_injective
    funext x
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hf _ (hU _ (hm x))]
  have he := congrArg Matrix.transpose (projection_commutes P M hs hp hn hc)
  rw [Matrix.transpose_mul, Matrix.transpose_mul, hs] at he
  have hz := hm (Mᵀ *ᵥ v)
  rw [Matrix.mulVec_mulVec, ← he, ← Matrix.mulVec_mulVec, hf _ hv] at hz
  exact hz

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

omit [Fintype J] in
@[simp] theorem next_prev (j : J) (a : Index J s) : next j (prev j a) = a := by
  simp [prev, next]

omit [Fintype J] in
@[simp] theorem prev_next (j : J) (a : Index J s) : prev j (next j a) = a := by
  simp [prev, next]

omit [Fintype J] in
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
      exact update_of_ne (Ne.symm hij) _ _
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
