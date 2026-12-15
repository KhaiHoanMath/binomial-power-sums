import BinomialPowerSums.SeedFactorialContinuation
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
import BinomialPowerSums.SeedBesselProductContinuation
import Mathlib.Algebra.Polynomial.Roots
import BinomialPowerSums.SeedAlternatingTaylorContinuation
import BinomialPowerSums.SeedScalarTaylorContinuation
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Matrix.Block
import BinomialPowerSums.RationalDifferentialOrder
import BinomialPowerSums.MinimalDerivativeBasis
import BinomialPowerSums.MinimalOperatorQuotient
import BinomialPowerSums.MiddleConstituent
import BinomialPowerSums.SeedJetEquation

-- SOURCE: BinomialPowerSums/SeedJetEvaluation.lean

/-!
# Polynomial evaluation on logarithmic jets

The two polynomial variables play different roles. A coefficient acts by
shifting the series index, while the Euler operator differentiates the
logarithm and multiplies each coefficient by its index.
-/

namespace BinomialPowerSums.SeedJetEvaluation

open Polynomial SeedFactorialContinuation
noncomputable section

variable {K : Type*} [Field K]

def move : Module.End K (LogSeries K) where
  toFun := shift 1
  map_add' f g := by
    funext n
    cases n <;> simp [shift]
  map_smul' c f := by
    funext n
    cases n <;> simp [shift]

theorem move_injective : Function.Injective (move (K := K)) := by
  intro f g h
  funext n
  have hn := congrFun h (n+1)
  change shift 1 f (n+1) = shift 1 g (n+1) at hn
  simpa [shift] using hn

theorem move_pow (n : ℕ) (f : LogSeries K) :
    (move ^ n : Module.End K (LogSeries K)) f = shift n f := by
  induction n with
  | zero => funext j; simp [shift]
  | succ n ih =>
    rw [pow_succ',Module.End.mul_apply,ih]
    change shift 1 (shift n f) = _
    funext j
    cases j <;> simp [shift]

def delta : Module.End K (LogSeries K) where
  toFun := eulerAction X
  map_add' f g := by
    funext n
    simp [eulerAction]
    abel
  map_smul' c f := by funext n; simp [eulerAction]

theorem delta_move (f : LogSeries K) :
    delta (move f) = move f + move (delta f) := by
  change eulerAction X (shift 1 f) = shift 1 f + shift 1 (eulerAction X f)
  funext n
  cases n with
  | zero => simp [shift,eulerAction]
  | succ n =>
    simp only [shift,eulerAction,Pi.add_apply,Nat.succ_sub_one,
      Nat.le_add_left,if_true,X_comp,action_add,action_C,action_X,Nat.cast_add,
      Nat.cast_one,add_smul,one_smul]
    abel

/-- Polynomials in the series variable act by the forward shift. -/
def act : K[X] →ₐ[K] Module.End K (LogSeries K) := aeval move

@[simp] theorem act_C (a : K) (f : LogSeries K) : act (C a) f = a • f := by
  simp only [act,aeval_C,Module.algebraMap_end_apply]

@[simp] theorem act_X (f : LogSeries K) : act X f = move f := by
  simp only [act,aeval_X]

@[simp] theorem act_X_pow (n : ℕ) (f : LogSeries K) :
    act (X ^ n) f = shift n f := by
  simp only [act,map_pow,aeval_X,move_pow]

theorem delta_act (p : K[X]) (f : LogSeries K) :
    delta (act p f) = act (X * derivative p) f + act p (delta f) := by
  induction p using Polynomial.induction_on generalizing f with
  | C a => simp [derivative_C]
  | add p q hp hq =>
    simp only [map_add,LinearMap.add_apply,hp,hq,mul_add]
    abel
  | monomial n a ih =>
    rw [pow_succ,← mul_assoc,derivative_mul,derivative_X,mul_one,mul_add,
      ← mul_assoc, mul_comm X (C a * X ^ n)]
    rw [map_mul act,Module.End.mul_apply,act_X,ih,delta_move]
    simp only [map_mul,Module.End.mul_apply,act_X,map_add,LinearMap.add_apply]
    abel

theorem euler_monomial (n : ℕ) (a : K) (f : LogSeries K) :
    eulerAction (C a * X^n) f = a • delta^[n] f := by
  have hh (j : ℕ) : (delta^[n] f) j = action ((X+C (j:K))^n) (f j) := by
    induction n with
    | zero => simp [action]
    | succ n ih =>
      rw [Function.iterate_succ_apply',pow_succ',action_mul]
      change action (X.comp (X+C (j:K))) ((delta^[n] f) j) = _
      rw [X_comp,ih]
  funext j
  simp only [Pi.smul_apply,hh,eulerAction,mul_comp,C_comp,pow_comp,X_comp,action_mul,action_C]

theorem euler_expansion (p : K[X]) (f : LogSeries K) :
    eulerAction p f = ∑ j ∈ p.support, p.coeff j • delta^[j] f := by
  have h (t : Finset ℕ) : eulerAction (∑ j ∈ t, C (p.coeff j) * X^j) f =
      ∑ j ∈ t, p.coeff j • delta^[j] f := by
    induction t using Finset.induction_on with
    | empty => funext n; simp [eulerAction,action]
    | @insert i t hi ih =>
      rw [Finset.sum_insert hi,Finset.sum_insert hi,← ih,← euler_monomial]
      funext n
      simp only [eulerAction,add_comp,action_add,Pi.add_apply]
  conv_lhs => rw [p.as_sum_support_C_mul_X_pow]
  exact h _

variable {ι : Type*} [Fintype ι]

def value (H : ι → LogSeries K) : (ι → K[X]) →ₗ[K] LogSeries K where
  toFun p := ∑ i, act (p i) (H i)
  map_add' p q := by simp only [Pi.add_apply,map_add,LinearMap.add_apply,Finset.sum_add_distrib]
  map_smul' c p := by
    simp only [Pi.smul_apply,map_smul,LinearMap.smul_apply,RingHom.id_apply,Finset.smul_sum]

theorem value_smul (H : ι → LogSeries K) (a : K[X]) (p : ι → K[X]) :
    value H (a • p) = act a (value H p) := by
  simp only [value,LinearMap.coe_mk,AddHom.coe_mk,Pi.smul_apply,smul_eq_mul,
    map_mul,Module.End.mul_apply,map_sum]

theorem value_single [DecidableEq ι] (H : ι → LogSeries K) (i : ι) :
    value H (Pi.single i 1) = H i := by
  change ∑ j, act ((Pi.single i 1 : ι → K[X]) j) (H j) = _
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · simp

def relations (H : ι → LogSeries K) : Submodule K[X] (ι → K[X]) where
  carrier := {p | value H p = 0}
  zero_mem' := map_zero _
  add_mem' {p q} hp hq := by
    change value H p = 0 at hp
    change value H q = 0 at hq
    change value H (p+q) = 0
    rw [map_add,hp,hq,add_zero]
  smul_mem' a p hp := by
    change value H p = 0 at hp
    change value H (a • p) = 0
    rw [value_smul,hp,map_zero]

end
end BinomialPowerSums.SeedJetEvaluation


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
    Matrix.mul_assoc, ← Matrix.mul_assoc M, hn,
    Matrix.trace_mul_comm P, Matrix.mul_assoc, hp]
  rw [Matrix.mul_assoc Mᵀ, Matrix.trace_mul_comm Mᵀ]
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
  have hsum (v : Fin (finrank K U) → K) :
      E *ᵥ v = ∑ i, v i • (b i).val := by
    funext k
    simp only [Matrix.mulVec, dotProduct, E, Matrix.of_apply, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, mul_comm]
  refine ⟨P, ?_, ?_, ?_⟩
  · unfold P
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.transpose_nonsing_inv, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.mul_assoc]
  · intro v
    unfold P
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hsum]
    exact U.sum_mem fun j _ => U.smul_mem _ (b j).prop
  · intro v hv
    let w := (⟨v, hv⟩ : U)
    have hw : E *ᵥ (fun i => b.repr w i) = v := by
      rw [hsum]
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


-- SOURCE: BinomialPowerSums/SeedPropagationCyclic.lean

/-!
# Separating the cyclic jet row from the module of relations

Let `N` be a saturated module of polynomial relations, stable under the
connection. We take the orthogonal complement of every homogeneous part
of every constant relation. This complement is stable under the transpose
of the normal total shift. Normality and grading then give stability under
each shift separately.
-/

namespace BinomialPowerSums.SeedPropagation

open Matrix Polynomial Finset
noncomputable section

variable {ι K : Type*} [Fintype ι] [Field K]

def layer (g : ι → ℕ) (d : ℤ) (v : ι → K) : ι → K :=
  fun i => if (g i : ℤ) = d then v i else 0

/-- The orthogonal complement of the graded hull of the constant relations. -/
def visible (g : ι → ℕ) (N : Submodule K[X] (ι → K[X])) : Submodule K (ι → K) where
  carrier := {v | ∀ c : ι → K, (fun i => C (c i)) ∈ N → ∀ d, v ⬝ᵥ layer g d c = 0}
  zero_mem' _ _ _ := zero_dotProduct _
  add_mem' hu hv c hc d := by rw [add_dotProduct, hu c hc d, hv c hc d, add_zero]
  smul_mem' a v hv c hc d := by rw [smul_dotProduct, hv c hc d, smul_zero]

variable {A B : Matrix ι ι K} {g : ι → ℕ} {r : ℕ} {N : Submodule K[X] (ι → K[X])}

theorem visible_layer {v : ι → K} (hv : v ∈ visible g N) (d : ℤ) :
    layer g d v ∈ visible g N := by
  intro c hc e
  by_cases h : d = e
  · subst e
    rw [← hv c hc d]
    refine sum_congr rfl fun i _ => ?_
    simp only [layer]
    split <;> simp
  · refine sum_eq_zero fun i _ => ?_
    simp only [layer]
    split_ifs <;> first | omega | simp

theorem layer_shift {M : Matrix ι ι K} {t : ℤ}
    (hm : ∀ i j, M i j ≠ 0 → (g j : ℤ) + t = (g i : ℤ))
    (d : ℤ) (v : ι → K) : M *ᵥ layer g d v = layer g (d+t) (M *ᵥ v) := by
  funext i
  by_cases hi : (g i : ℤ) = d+t
  · simp only [Matrix.mulVec, dotProduct, layer, if_pos hi]
    refine sum_congr rfl fun j _ => ?_
    by_cases hj : M i j = 0
    · simp [hj]
    have := hm i j hj
    rw [if_pos (show (g j : ℤ) = d by omega)]
  · simp only [Matrix.mulVec, dotProduct, layer, if_neg hi]
    refine sum_eq_zero fun j _ => ?_
    by_cases hj : M i j = 0
    · simp [hj]
    have := hm i j hj
    rw [if_neg (show (g j : ℤ) ≠ d by omega), mul_zero]

theorem Grading.raise_layer (hg : Grading g r A B) (d : ℤ) (v : ι → K) :
    A *ᵥ layer g d v = layer g (d+1) (A *ᵥ v) :=
  layer_shift (fun i j h => by have := hg.raise i j h; omega) d v

theorem Grading.wrap_layer (hg : Grading g r A B) (d : ℤ) (v : ι → K) :
    B *ᵥ layer g d v = layer g (d+(1-(r : ℤ))) (B *ᵥ v) :=
  layer_shift (fun i j h => by have := hg.wrap i j h; omega) d v

theorem visible_single [DecidableEq ι] (i : ι)
    (h : ∀ c : ι → K, (fun j => C (c j)) ∈ N → c i = 0) :
    Pi.single i (1 : K) ∈ visible g N := by
  intro c hc d
  simp [single_dotProduct, layer, h c hc]

variable [LinearOrder K] [IsStrictOrderedRing K]

theorem visible_disjoint {v : ι → K} (hv : v ∈ visible g N)
    (hn : (fun i => C (v i)) ∈ N) : v = 0 := by
  funext i
  have hh := hv v hn (g i)
  have h₀ : layer g (g i) v ⬝ᵥ layer g (g i) v = 0 := by
    rw [← hh]
    refine sum_congr rfl fun j _ => ?_
    simp only [layer]
    split <;> simp
  simpa [layer] using congrFun (dotProduct_self_eq_zero.mp h₀) i

theorem Stable.constant_shifts (h : Stable A B N) (hg : Grading g r A B)
    (hn : (A+B) * (A+B)ᵀ = (A+B)ᵀ * (A+B)) (c : ι → K)
    (hc : (fun i => C (c i)) ∈ N) :
    (fun i => C ((A *ᵥ c) i)) ∈ N ∧ (fun i => C ((B *ᵥ c) i)) ∈ N := by
  have he := h.closed _ hc
  constructor
  · simpa only [connection, derivative_C, mul_zero, zero_add, finsetSum_coeff, coeff_add,
      coeff_C_mul, coeff_C_zero, coeff_X_mul_zero, add_zero, Matrix.mulVec, dotProduct] using
      h.coefficient hg hn _ he 0
  · simpa only [connection, derivative_C, mul_zero, zero_add, finsetSum_coeff, coeff_add,
      coeff_C_mul, coeff_C, if_neg one_ne_zero, if_true, coeff_X_mul, Matrix.mulVec, dotProduct] using
      h.coefficient hg hn _ he 1

theorem Stable.visible_shifts (h : Stable A B N) (hg : Grading g r A B)
    (hn : (A+B) * (A+B)ᵀ = (A+B)ᵀ * (A+B))
    (v : ι → K) (hv : v ∈ visible g N) :
    A *ᵥ v ∈ visible g N ∧ B *ᵥ v ∈ visible g N := by
  have ht (u : ι → K) (hu : u ∈ visible g N) : (A+B)ᵀ *ᵥ u ∈ visible g N := by
    intro c hc d
    obtain ⟨ha, hb⟩ := h.constant_shifts hg hn c hc
    rw [Matrix.mulVec_transpose, ← dotProduct_mulVec, Matrix.add_mulVec, hg.raise_layer,
      hg.wrap_layer, dotProduct_add, hu _ ha, hu _ hb, add_zero]
  have hm (u : ι → K) (hu : u ∈ visible g N) : (A+B) *ᵥ u ∈ visible g N := by
    have hn' : (A+B)ᵀ * (A+B)ᵀᵀ = (A+B)ᵀᵀ * (A+B)ᵀ := by
      rw [Matrix.transpose_transpose, hn]
    simpa only [Matrix.transpose_transpose] using transpose_invariant hn' _ ht u hu
  have ha : A *ᵥ v ∈ visible g N := by
    intro c hc d
    have hd := hm _ (visible_layer hv (d-1)) c hc d
    rw [Matrix.add_mulVec, hg.raise_layer, hg.wrap_layer, sub_add_cancel] at hd
    rw [← hd]
    refine sum_congr rfl fun i _ => ?_
    simp only [Pi.add_apply, layer]
    have := hg.order
    split_ifs <;> first | omega | simp
  refine ⟨ha, ?_⟩
  have hb := (visible g N).sub_mem (hm v hv) ha
  rwa [Matrix.add_mulVec, add_sub_cancel_left] at hb

end
end BinomialPowerSums.SeedPropagation


-- SOURCE: BinomialPowerSums/SeedPropagationOperator.lean

/-!
# Propagation of a scalar annihilator by vanishing of its cyclic row

An Euler operator in polynomial normal form has a distinguished row in the
jet system. This file proves that if the row is a relation for a solution
detecting the distinguished coordinate, every entry of the row vanishes.
Thus the relation holds on the entire system. The argument uses neither a
differential Galois group computation nor analytic continuation.
-/

namespace BinomialPowerSums.SeedPropagation

open Polynomial Matrix Finset
noncomputable section

variable {ι K : Type*} [Fintype ι] [Field K]

/-- Coefficients in a given subspace form a polynomial submodule. -/
def coefficientModule (U : Submodule K (ι → K)) : Submodule K[X] (ι → K[X]) where
  carrier := {p | ∀ n : ℕ, (fun i => (p i).coeff n) ∈ U}
  zero_mem' n := by simp only [Pi.zero_apply, coeff_zero]; exact U.zero_mem
  add_mem' {p q} hp hq n := by
    simp only [Pi.add_apply, coeff_add]
    exact U.add_mem (hp n) (hq n)
  smul_mem' a p hp n := by
    have he : (fun i => ((a • p) i).coeff n) =
        ∑ ij ∈ antidiagonal n, a.coeff ij.1 • (fun i => (p i).coeff ij.2) := by
      funext i
      simp only [Pi.smul_apply, smul_eq_mul, coeff_mul, Finset.sum_apply]
    rw [he]
    exact U.sum_mem fun ij _ => U.smul_mem _ (hp _)

variable {A B : Matrix ι ι K} {g : ι → ℕ} {r : ℕ} {N : Submodule K[X] (ι → K[X])}

theorem connection_mem {U : Submodule K (ι → K)}
    (hu : ∀ v ∈ U, A *ᵥ v ∈ U ∧ B *ᵥ v ∈ U)
    {p : ι → K[X]} (hp : p ∈ coefficientModule U) :
    connection A B p ∈ coefficientModule U := by
  intro n
  have hx := (coefficientModule U).smul_mem (X : K[X]) hp
  have hd (i : ι) : (X * derivative (p i)).coeff n = (n : K) * (p i).coeff n := by
    cases n with
    | zero => simp
    | succ n => rw [coeff_X_mul, coeff_derivative, mul_comm, Nat.cast_succ]
  simp only [connection, coeff_add, hd, finsetSum_coeff, coeff_C_mul, sum_add_distrib]
  exact U.add_mem (U.smul_mem (n : K) (hp n)) (U.add_mem (hu _ (hp n)).1 (hu _ (hx n)).2)

variable [DecidableEq ι]

/-- The cyclic row of the normal-form operator `∑ x^j Q_j(δ)`. -/
def operatorRow (A B : Matrix ι ι K) (i : ι) {d : ℕ} (Q : Fin (d+1) → K[X]) :
    ι → K[X] :=
  ∑ j, (X ^ j.val : K[X]) •
    (Q j).sum (fun k a => C a • (connection A B)^[k] (Pi.single i 1))

/-- If a scalar annihilator gives a relation in the module, it gives the
identically zero jet row. Only constant relations have to be tested at `i`. -/
theorem Stable.operatorRow_zero [LinearOrder K] [IsStrictOrderedRing K]
    (h : Stable A B N) (hg : Grading g r A B) (hn : (A+B) * (A+B)ᵀ = (A+B)ᵀ * (A+B))
    (i : ι) (hi : ∀ c : ι → K, (fun j => C (c j)) ∈ N → c i = 0)
    {d : ℕ} (Q : Fin (d+1) → K[X]) (hp : operatorRow A B i Q ∈ N) :
    operatorRow A B i Q = 0 := by
  let U := visible g N
  let V := coefficientModule U
  have hv (k : ℕ) : (connection A B)^[k] (Pi.single i 1) ∈ V := by
    induction k with
    | zero =>
      intro n
      have he : (fun j => ((Pi.single i 1 : ι → K[X]) j).coeff n) =
          (1 : K[X]).coeff n • Pi.single i (1 : K) := by
        funext j
        by_cases hij : i = j
        · subst j
          simp
        · simp [Ne.symm hij]
      rw [Function.iterate_zero_apply, he]
      exact U.smul_mem _ (visible_single i hi)
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact connection_mem (h.visible_shifts hg hn) ih
  have hv' : operatorRow A B i Q ∈ V := by
    refine V.sum_mem fun j _ => V.smul_mem _ ?_
    rw [Polynomial.sum_def]
    exact V.sum_mem fun k _ => V.smul_mem _ (hv k)
  funext j
  ext n
  rw [Pi.zero_apply, coeff_zero]
  exact congrFun (visible_disjoint (hv' n) (h.coefficient hg hn _ hp n)) j

end
end BinomialPowerSums.SeedPropagation


-- SOURCE: BinomialPowerSums/SeedJetRelations.lean

/-!
# Propagating an Euler equation from one solution vector

The logarithmic evaluation kernel is saturated since the forward shift is
injective. Its stability comes from the jet equations. The distinguished
constant coefficient detects the cyclic coordinate of every constant row.
-/

namespace BinomialPowerSums.SeedJetEvaluation

open Polynomial SeedFactorialContinuation SeedPropagation Matrix
noncomputable section

variable {ι K : Type*} [Fintype ι] [Field K]
variable {A B : Matrix ι ι K} {H : ι → LogSeries K}

def Horizontal (A B : Matrix ι ι K) (H : ι → LogSeries K) : Prop :=
  ∀ i, eulerAction X (H i) = ∑ j, (A j i • H j + B j i • shift 1 (H j))

theorem Horizontal.evaluate (h : Horizontal A B H) (p : ι → K[X]) :
    value H (connection A B p) = delta (value H p) := by
  have hδ (i) : delta (H i) = ∑ j, (A j i • H j + B j i • move (H j)) := h i
  change (∑ k, act (connection A B p k) (H k)) = delta (∑ i, act (p i) (H i))
  rw [map_sum]
  simp only [connection,map_add,map_sum,LinearMap.add_apply,LinearMap.sum_apply,
    delta_act,hδ,Finset.sum_add_distrib]
  congr 1
  congr 1
  · rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_comm (C _),map_mul,Module.End.mul_apply,act_C]
  · rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_comm X,mul_comm (C _),mul_assoc,map_mul,Module.End.mul_apply,
      map_mul,Module.End.mul_apply,act_C,act_X,map_smul]

theorem Horizontal.stable (h : Horizontal A B H) : Stable A B (relations H) where
  saturated p hp := by
    change value H (X • p) = 0 at hp
    rw [value_smul,act_X] at hp
    exact move_injective (hp.trans (map_zero move).symm)
  closed p hp := by
    change value H p = 0 at hp
    change value H (connection A B p) = 0
    rw [h.evaluate,hp,map_zero]

variable [DecidableEq ι]

theorem Horizontal.operator (h : Horizontal A B H) (i : ι) {d : ℕ}
    (Q : Fin (d+1) → K[X]) :
    value H (operatorRow A B i Q) = applyOperator Q (H i) := by
  have hi (n : ℕ) : value H ((connection A B)^[n] (Pi.single i 1)) =
      delta^[n] (H i) := by
    induction n with
    | zero => exact value_single H i
    | succ n ih =>
      rw [Function.iterate_succ_apply',h.evaluate,ih,Function.iterate_succ_apply']
  rw [operatorRow,map_sum]
  have he : applyOperator Q (H i) = ∑ j : Fin (d+1), shift j.val (eulerAction (Q j) (H i)) := by
    funext n
    simp only [applyOperator,Finset.sum_apply]
  rw [he]
  apply Finset.sum_congr rfl
  intro j _
  rw [value_smul,act_X_pow]
  simp only [Polynomial.sum,map_sum,value_smul,act_C,hi,euler_expansion]

theorem initial_detects (i : ι) (hi : ∀ j, H j 0 = if j = i then 1 else 0)
    (c : ι → K) (hc : (fun j => C (c j)) ∈ relations H) : c i = 0 := by
  change (∑ j, act (C (c j)) (H j)) = 0 at hc
  have hh := congrFun hc 0
  simp [act_C,Finset.sum_apply,hi,smul_ite] at hh
  exact hh

/-- Any equation on the normalized vector holds on every horizontal vector. -/
theorem propagate [LinearOrder K] [IsStrictOrderedRing K] {g : ι → ℕ} {r : ℕ}
    (hg : Grading g r A B) (hn : (A+B) * (A+B)ᵀ = (A+B)ᵀ * (A+B))
    (h : Horizontal A B H) (i : ι) (hi : ∀ j, H j 0 = if j = i then 1 else 0)
    {d : ℕ} (Q : Fin (d+1) → K[X]) (hp : applyOperator Q (H i) = 0)
    {G : ι → LogSeries K} (hG : Horizontal A B G) :
    applyOperator Q (G i) = 0 := by
  have hz := h.stable.operatorRow_zero hg hn i (initial_detects i hi) Q
    ((h.operator i Q).trans hp)
  rw [← hG.operator,hz,map_zero]

end
end BinomialPowerSums.SeedJetEvaluation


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


-- SOURCE: BinomialPowerSums/SeedPropagationPair.lean

/-!
# The two signed Bessel factors in the usual pair coordinates

The two matrices are the specialization of the finite tensor action to
a pair. This file records explicit formulas both on polynomial rows and
on columns with values in an arbitrary module.
-/

namespace BinomialPowerSums.SeedPropagation.Pair

open Polynomial Matrix Finset
noncomputable section

variable {K : Type*} [Field K] {s : ℕ}

abbrev Index (s : ℕ) := Fin (s+1) × Fin (s+1)

def toTensor (s : ℕ) : Index s ≃ Tensor.Index Bool s where
  toFun p b := if b then p.1 else p.2
  invFun f := (f true, f false)
  left_inv _ := rfl
  right_inv f := by funext b; cases b <;> rfl

def signs (ε : K) (b : Bool) := if b then 1 else ε

def raise (s : ℕ) (ε : K) : Matrix (Index s) (Index s) K :=
  (Tensor.raise s (signs ε)).submatrix (toTensor s) (toTensor s)

def wrap (s : ℕ) (ε : K) : Matrix (Index s) (Index s) K :=
  (Tensor.wrap s (signs ε)).submatrix (toTensor s) (toTensor s)

theorem grading (hs : 0 < s) (ε : K) :
    Grading (Tensor.grade ∘ toTensor s) (s+1) (raise s ε) (wrap s ε) := by
  have h := Tensor.grading hs (signs ε)
  exact ⟨h.order, fun i j => h.raise _ _, fun i j => h.wrap _ _⟩

theorem normal (s : ℕ) (ε : K) (hε : ε * ε = 1) :
    (raise s ε + wrap s ε) * (raise s ε + wrap s ε)ᵀ =
    (raise s ε + wrap s ε)ᵀ * (raise s ε + wrap s ε) := by
  let M := Tensor.raise s (signs ε) + Tensor.wrap s (signs ε)
  have hn : M * Mᵀ = Mᵀ * M := by
    unfold M
    rw [Tensor.raise_add_wrap]
    exact Tensor.cycles_normal _ _ (fun j => by cases j <;> simp [signs, hε])
  let e := toTensor s
  change M.submatrix e e * Mᵀ.submatrix e e = Mᵀ.submatrix e e * M.submatrix e e
  rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, hn]

theorem raise_apply (ε : K) (a b : Fin (s+1)) (j : Index s) :
    raise s ε (a,b) j =
      (if (a-1,b) = j then (if a = 0 then 0 else 1) else 0) +
      (if (a,b-1) = j then (if b = 0 then 0 else 1) else 0) := by
  have h₁ : Tensor.prev true (toTensor s (a,b)) = toTensor s (a-1,b) := by
    funext t
    cases t <;> rfl
  have h₂ : Tensor.prev false (toTensor s (a,b)) = toTensor s (a,b-1) := by
    funext t
    cases t <;> rfl
  simp only [raise, Matrix.submatrix_apply, Tensor.raise, Matrix.of_apply,
    Fintype.sum_bool, Tensor.cycle, h₁, h₂, Equiv.apply_eq_iff_eq]
  change (if a = 0 then 0 else if (a-1,b) = j then (if a = 0 then (1 : K) else 1) else 0) +
    (if b = 0 then 0 else if (a,b-1) = j then (if b = 0 then ε else 1) else 0) = _
  split_ifs <;> simp

theorem wrap_apply (ε : K) (a b : Fin (s+1)) (j : Index s) :
    wrap s ε (a,b) j =
      (if (a-1,b) = j then (if a = 0 then 1 else 0) else 0) +
      (if (a,b-1) = j then (if b = 0 then ε else 0) else 0) := by
  have h₁ : Tensor.prev true (toTensor s (a,b)) = toTensor s (a-1,b) := by
    funext t
    cases t <;> rfl
  have h₂ : Tensor.prev false (toTensor s (a,b)) = toTensor s (a,b-1) := by
    funext t
    cases t <;> rfl
  simp only [wrap, Matrix.submatrix_apply, Tensor.wrap, Matrix.of_apply,
    Fintype.sum_bool, Tensor.cycle, h₁, h₂, Equiv.apply_eq_iff_eq]
  change (if a = 0 then (if (a-1,b) = j then (if a = 0 then (1 : K) else 1) else 0) else 0) +
    (if b = 0 then (if (a,b-1) = j then (if b = 0 then ε else 1) else 0) else 0) = _
  split_ifs <;> simp

theorem connection_apply (ε : K) (p : Index s → K[X]) (a b : Fin (s+1)) :
    connection (raise s ε) (wrap s ε) p (a,b) = X * derivative (p (a,b)) +
      ((if a = 0 then X * p (a-1,b) else p (a-1,b)) +
       (if b = 0 then C ε * (X * p (a,b-1)) else p (a,b-1))) := by
  by_cases ha : a = 0 <;> by_cases hb : b = 0 <;>
    simp [connection, raise_apply, wrap_apply, ha, hb, apply_ite C, ite_mul,
      add_mul, sum_add_distrib, add_comm]

theorem column {V : Type*} [AddCommGroup V] [Module K V]
    (ε : K) (H G : Index s → V) (a b : Fin (s+1)) :
    (∑ j, (raise s ε j (a,b) • H j + wrap s ε j (a,b) • G j)) =
      (if a+1 = 0 then G (a+1,b) else H (a+1,b)) +
      (if b+1 = 0 then ε • G (a,b+1) else H (a,b+1)) := by
  have h₁ (j : Index s) : (j.1-1, j.2) = (a,b) ↔ j = (a+1,b) := by
    simp [Prod.ext_iff, sub_eq_iff_eq_add]
  have h₂ (j : Index s) : (j.1, j.2-1) = (a,b) ↔ j = (a,b+1) := by
    simp [Prod.ext_iff, sub_eq_iff_eq_add]
  have hr (j : Index s) : raise s ε j (a,b) =
      (if j = (a+1,b) then (if j.1 = 0 then 0 else 1) else 0) +
      (if j = (a,b+1) then (if j.2 = 0 then 0 else 1) else 0) := by
    simpa only [h₁, h₂] using raise_apply ε j.1 j.2 (a,b)
  have hw (j : Index s) : wrap s ε j (a,b) =
      (if j = (a+1,b) then (if j.1 = 0 then 1 else 0) else 0) +
      (if j = (a,b+1) then (if j.2 = 0 then ε else 0) else 0) := by
    simpa only [h₁, h₂] using wrap_apply ε j.1 j.2 (a,b)
  simp only [hr, hw, add_smul, ite_smul, zero_smul, sum_add_distrib, sum_ite_eq',
    mem_univ, if_true, one_smul]
  split_ifs <;> simp [add_comm]

end
end BinomialPowerSums.SeedPropagation.Pair


-- SOURCE: BinomialPowerSums/SeedPropagationVector.lean

/-!
# Horizontal jet columns for actual logarithmic Bessel products

All pairs of members of the two canonical Bessel bases give horizontal
columns of the same polynomial system. The holomorphic pair singles
out the coordinate `(0,0)` at the origin.
-/

namespace BinomialPowerSums.SeedPropagation.Pair

open Polynomial Finset SeedFactorialContinuation SeedBesselContinuation
  SeedBesselBasisContinuation SeedBesselProductContinuation

noncomputable section
variable {K : Type*} [Field K] {s : ℕ}

theorem euler_convolution (f g : LogSeries K) :
    eulerAction X (convolution f g) =
      convolution (eulerAction X f) g + convolution f (eulerAction X g) := by
  funext n
  simp only [eulerAction, convolution, map_sum, Pi.add_apply, ← sum_add_distrib]
  refine sum_congr rfl fun ij hij => ?_
  have he : (n : K) = (ij.1 : K) + (ij.2 : K) := by
    have hadd : ij.1 + ij.2 = n := by simpa using hij
    rw [← hadd, Nat.cast_add]
  rw [he]
  simp only [X_comp, action_add, action_C, action_X, derivative_mul, smul_eq_C_mul, map_add]
  ring

theorem shift_convolution_left (f g : LogSeries K) :
    convolution (shift 1 f) g = shift 1 (convolution f g) := by
  funext n
  cases n with
  | zero => simp [convolution, shift]
  | succ n =>
    rw [convolution, Finset.Nat.sum_antidiagonal_succ]
    simp [shift, convolution]

theorem shift_convolution_right (f g : LogSeries K) :
    convolution f (shift 1 g) = shift 1 (convolution f g) := by
  funext n
  cases n with
  | zero => simp [convolution, shift]
  | succ n =>
    rw [convolution, Finset.Nat.sum_antidiagonal_succ']
    simp [shift, convolution]

theorem euler_one (f : LogSeries K) : eulerAction (X^0) f = f := by
  funext n
  simp [eulerAction, action]

theorem jet_step {ε : K} {f : LogSeries K} (hf : BesselSolution (s+1) ε f)
    (a : Fin (s+1)) :
    eulerAction X (eulerAction (X^a.val) f) =
      if a+1 = 0 then ε • shift 1 (eulerAction (X^(a+1 : Fin (s+1)).val) f)
      else eulerAction (X^(a+1 : Fin (s+1)).val) f := by
  have he : eulerAction X (eulerAction (X^a.val) f) = eulerAction (X^(a.val+1)) f := by
    funext n
    rw [eulerAction, eulerAction, eulerAction, pow_succ', mul_comp, action_mul]
  rw [he]
  rcases eq_or_lt_of_le (Fin.le_last a) with ha | ha
  · subst a
    rw [Fin.last_add_one, if_pos rfl, Fin.val_zero, euler_one, Fin.val_last,
      (bessel_iff_euler_equation _ _ _).mp hf]
    funext n
    simp [shift, smul_ite]
  · rw [if_neg (Fin.add_one_pos a ha).ne', Fin.val_add_one_of_lt ha]

variable [CharZero K]

/-- A full horizontal column, one for each pair of local basis solutions. -/
def vector (ε : K) (a b : Fin (s+1)) (i : Index s) : LogSeries K :=
  convolution (eulerAction (X ^ i.1.val) (basisSeries (s+1) 1 a.val))
    (eulerAction (X ^ i.2.val) (basisSeries (s+1) ε b.val))

theorem vector_zero (ε : K) (a b : Fin (s+1)) :
    vector ε a b (0,0) = convolution (basisSeries (s+1) 1 a.val)
      (basisSeries (s+1) ε b.val) := by
  simp only [vector, Fin.val_zero, euler_one]

theorem vector_equation (ε : K) (a b : Fin (s+1)) (i : Index s) :
    eulerAction X (vector ε a b i) =
      ∑ j, (raise s ε j i • vector ε a b j + wrap s ε j i • shift 1 (vector ε a b j)) := by
  obtain ⟨u,v⟩ := i
  rw [column ε (vector ε a b) (fun j => shift 1 (vector ε a b j)) u v]
  simp only [vector, euler_convolution,
    jet_step (basisSeries_solution (1 : K) a.isLt), jet_step (basisSeries_solution ε b.isLt)]
  split_ifs <;> simp only [one_smul, convolution_smul_right,
    shift_convolution_left, shift_convolution_right]

theorem vector_initial (s : ℕ) (ε : K) (i : Index s) :
    vector ε 0 0 i 0 = if i = (0,0) then 1 else 0 := by
  have he (e : K) (j : Fin (s+1)) :
      eulerAction (X^j.val) (basisSeries (s+1) e 0) 0 =
      if j = 0 then 1 else 0 := by
    simp only [eulerAction, Nat.cast_zero, map_zero, add_zero, comp_X,
      basisSeries_initial, dividedPower_zero, action_X_pow]
    by_cases hj : j = 0
    · simp [hj]
    rw [if_neg hj]
    exact iterate_derivative_eq_zero (by
      rw [natDegree_one]
      exact Nat.pos_of_ne_zero
        (Fin.val_ne_zero_iff.mpr hj))
  simp only [vector, convolution, Finset.Nat.antidiagonal_zero, sum_singleton,
    Fin.val_zero, he, Prod.ext_iff]
  split_ifs <;> simp_all

end
end BinomialPowerSums.SeedPropagation.Pair


-- SOURCE: BinomialPowerSums/GeometricObstructionIndicial.lean


/-! # Indicial bounds for the full logarithmic solution space

A nonzero polynomial-coefficient Euler operator has at most its order
many independent solutions in K[log x][[x]]. Its first nonzero row q
gives a finer bound. At a natural exponent n the only free data are
the coefficients of log degrees below the multiplicity of n as a root
of q. We retain these jets at every natural root and prove uniqueness
by induction on n, without imposing a uniform bound on log degrees.
-/



namespace BinomialPowerSums.SeedIndicialBound

open SeedFactorialContinuation Polynomial
noncomputable section

variable {K : Type*} [Field K] {d m : ℕ} {Q : Fin (d+1) → K[X]}

/-- All logarithmic solutions of the given Euler operator. -/
def solutionSpace (Q : Fin (d+1) → K[X]) : Submodule K (LogSeries K) where
  carrier := {f | applyOperator Q f = 0}
  zero_mem' := by
    change applyOperator Q 0 = 0
    funext n
    simp [applyOperator,shift,eulerAction]
  add_mem' := by
    intro f g hf hg
    change applyOperator Q f = 0 at hf
    change applyOperator Q g = 0 at hg
    change applyOperator Q (f+g) = 0
    have he : applyOperator Q (f+g) = applyOperator Q f + applyOperator Q g := by
      funext n
      simp only [applyOperator,Pi.add_apply,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : i.val ≤ n <;> simp [shift,hi,eulerAction]
    rw [he,hf,hg,zero_add]
  smul_mem' := by
    intro a f hf
    change applyOperator Q f = 0 at hf
    change applyOperator Q (a • f) = 0
    have he : applyOperator Q (a • f) = a • applyOperator Q f := by
      funext n
      simp only [applyOperator,Pi.smul_apply,Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : i.val ≤ n <;> simp [shift,hi,eulerAction]
    rw [he,hf,smul_zero]

@[simp] theorem mem_solutionSpace {f : LogSeries K} :
    f ∈ solutionSpace Q ↔ applyOperator Q f = 0 := Iff.rfl

/-- The shifted indicial action has the same kernel as a pure derivative. -/
theorem indicial_kernel {q : K[X]} (hq : q ≠ 0) (a : K) (p : K[X]) :
    action (q.comp (X + C a)) p = 0 ↔ derivative^[rootMultiplicity a q] p = 0 := by
  obtain ⟨r,he,hr⟩ := q.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hq a
  have hr0 : (r.comp (X + C a)).coeff 0 ≠ 0 := by
    rw [coeff_zero_eq_eval_zero,eval_comp,eval_add,eval_X,eval_C,zero_add]
    exact fun h => hr (dvd_iff_isRoot.mpr h)
  have hq' : q.comp (X + C a) = r.comp (X + C a) * X ^ rootMultiplicity a q := by
    conv_lhs => rw [he,mul_comp,pow_comp,sub_comp,X_comp,C_comp,add_sub_cancel_right,mul_comm]
  rw [hq',action_mul,action_X_pow]
  exact map_eq_zero_iff _ (action_injective _ hr0)

/-- When lower coefficients vanish, just one row contributes to the
coefficient at n plus the first nonzero operator index. -/
theorem first_row {k : Fin (d+1)} (hk : ∀ i < k, Q i = 0)
    {f : LogSeries K} (hf : applyOperator Q f = 0)
    (n : ℕ) (h : ∀ j < n, f j = 0) :
    action ((Q k).comp (X + C (n : K))) (f n) = 0 := by
  have he := congrFun hf (n+k.val)
  rw [applyOperator,Finset.sum_eq_single k] at he
  · simpa only [shift,if_pos (Nat.le_add_left k.val n),eulerAction,
      Nat.add_sub_cancel,Pi.zero_apply] using he
  · intro i _ hi
    rcases lt_or_gt_of_ne hi with hlt | hgt
    · simp [hk i hlt,shift,eulerAction,action]
    · by_cases he' : i.val ≤ n+k.val
      · rw [shift,if_pos he',eulerAction,h _ (by omega),map_zero]
      · rw [shift,if_neg he']
  · simp

variable [CharZero K]

/-- The restriction to the indicial jets is injective. -/
theorem zero_of_jets {k : Fin (d+1)} (hne : Q k ≠ 0) (hk : ∀ i < k, Q i = 0)
    {f : LogSeries K} (hf : applyOperator Q f = 0)
    (hj : ∀ n : ℕ, ∀ i < rootMultiplicity (n : K) (Q k), (f n).coeff i = 0) :
    f = 0 := by
  funext n
  change f n = 0
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hder := (indicial_kernel hne (n : K) (f n)).mp (first_row hk hf n ih)
    rcases (iterate_derivative_zero_iff _ _).mp hder with he | hd
    · exact he
    · exact leadingCoeff_eq_zero.mp (hj n (f n).natDegree hd)

section Coordinates

variable [DecidableEq K]

private abbrev Jets (q : K[X]) :=
  Σ a : ↥q.roots.toFinset, Fin (rootMultiplicity a.val q)

omit [CharZero K] in
private theorem card_jets (q : K[X]) : Fintype.card (Jets q) = q.roots.card := by
  unfold Jets
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin,← count_roots]
  rw [Finset.sum_coe_sort q.roots.toFinset (fun a => q.roots.count a)]
  exact Multiset.toFinset_sum_count_eq q.roots

private def jetMap (Q : Fin (d+1) → K[X]) (k : Fin (d+1)) :
    solutionSpace Q →ₗ[K] (Jets (Q k) → K) where
  toFun f j := (f.val (Function.invFun (Nat.cast : ℕ → K) j.1.val)).coeff j.2.val
  map_add' f g := by funext j; simp
  map_smul' a f := by funext j; simp

private theorem jetMap_injective {k : Fin (d+1)} (hne : Q k ≠ 0)
    (hk : ∀ i < k, Q i = 0) : Function.Injective (jetMap Q k) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro f hf
  apply Subtype.ext
  apply zero_of_jets hne hk f.property
  intro n i hi
  have hroot : (n : K) ∈ (Q k).roots.toFinset := by
    rw [Multiset.mem_toFinset,mem_roots',← rootMultiplicity_pos']
    exact Nat.zero_lt_of_lt hi
  have he := congrFun hf ⟨⟨(n : K),hroot⟩,⟨i,hi⟩⟩
  change (f.val (Function.invFun (Nat.cast : ℕ → K) (n : K))).coeff i = 0 at he
  rwa [Function.leftInverse_invFun (Nat.cast_injective (R := K)) n] at he

end Coordinates

/-- A fine bound counting roots with multiplicity of the first nonzero
row. Only natural roots enter the injectivity argument. -/
theorem first_row_bound {k : Fin (d+1)} (hne : Q k ≠ 0) (hk : ∀ i < k, Q i = 0) :
    FiniteDimensional K (solutionSpace Q) ∧
      Module.finrank K (solutionSpace Q) ≤ (Q k).roots.card := by
  classical
  have hi := jetMap_injective hne hk
  refine ⟨FiniteDimensional.of_injective (jetMap Q k) hi,?_⟩
  simpa only [Module.finrank_pi,card_jets] using LinearMap.finrank_le_finrank_of_injective hi

/-- A nonzero Euler operator of order at most m admits at most m
independent logarithmic solutions. -/
theorem dimension_bound (hne : Q ≠ 0) (ho : ∀ j, (Q j).natDegree ≤ m) :
    FiniteDimensional K (solutionSpace Q) ∧ Module.finrank K (solutionSpace Q) ≤ m := by
  classical
  let s := Finset.univ.filter (fun i => Q i ≠ 0)
  have hs : s.Nonempty := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
    exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  let k := s.min' hs
  have hk : Q k ≠ 0 := (Finset.mem_filter.mp (s.min'_mem hs)).2
  have hmin (i) (hi : i < k) : Q i = 0 := by
    by_contra h
    exact hi.not_ge (Finset.min'_le s i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))
  obtain ⟨hfd,hb⟩ := first_row_bound hk hmin
  exact ⟨hfd,hb.trans ((Polynomial.card_roots' _).trans (ho k))⟩

/-- A full-dimensional family of solutions exhausts the solution space. -/
theorem eq_of_le {W : Submodule K (LogSeries K)} (hne : Q ≠ 0)
    (ho : ∀ j, (Q j).natDegree ≤ m) (h : W ≤ solutionSpace Q)
    (hr : Module.finrank K W = m) : W = solutionSpace Q := by
  obtain ⟨hfd,hb⟩ := dimension_bound hne ho
  exact Submodule.eq_of_le_of_finrank_le h (hb.trans_eq hr.symm)

end
end BinomialPowerSums.SeedIndicialBound


-- SOURCE: BinomialPowerSums/SeedSharpPropagation.lean

/-!
# Every seed equation propagates to the restored product space

After flattening an Euler operator, vanishing on the initial Bessel product
forces its polynomial jet row to vanish. Apply the same row to every pair
of Frobenius vectors, then restore the factorials on the image of logarithmic
differentiation.
-/

namespace BinomialPowerSums.SeedSharp

open Polynomial Companions TensorChains SeedFactorialContinuation SeedBesselBasisContinuation
  SeedBesselProductContinuation SeedBesselTensorContinuation SeedBesselCompanionContinuation
  SeedOrdinaryProductRankContinuation SeedAlternatingProductRankContinuation
  SeedRestoredTaylorContinuation SeedAlternatingTaylorContinuation SeedIndicialBound
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

open SeedPropagation

theorem primitive_zero (r : ℕ) (ε : ℚ) :
    primitive r ε 0 = convolution (basisSeries r 1 0) (basisSeries r ε 0) := by
  simp [primitive]

variable {s d : ℕ}

theorem on_basis (hs : 0 < s) (ε : ℚ) (hε : ε*ε = 1)
    (Q : Fin (d+1) → ℚ[X]) (h : applyOperator Q (primitive (s+1) ε 0) = 0)
    (a b : Fin (s+1)) :
    applyOperator Q (convolution (basisSeries (s+1) 1 a.val)
      (basisSeries (s+1) ε b.val)) = 0 := by
  rw [primitive_zero] at h
  have h0 : applyOperator Q (Pair.vector ε (0 : Fin (s+1)) 0 (0,0)) = 0 := by
    rw [Pair.vector_zero]
    exact h
  rw [← Pair.vector_zero]
  exact SeedJetEvaluation.propagate (Pair.grading hs ε) (Pair.normal s ε hε)
    (Pair.vector_equation ε 0 0) (0,0) (Pair.vector_initial s ε) Q h0
    (Pair.vector_equation ε a b)

theorem on_products (hs : 0 < s) (ε : ℚ) (hε : ε*ε = 1)
    (Q : Fin (d+1) → ℚ[X]) (h : applyOperator Q (primitive (s+1) ε 0) = 0)
    (v : Space ℚ (s+1)) :
    applyOperator Q (productMap (s+1) ε v) = 0 := by
  change productMap (s+1) ε v ∈ solutionSpace Q
  rw [productMap_apply]
  refine Submodule.sum_mem _ (fun a _ => Submodule.sum_mem _ fun b _ => ?_)
  exact Submodule.smul_mem _ _ (on_basis hs ε hε Q h a b)

/-- Propagation for either sign at every exponent at least two. -/
theorem restored_equation (hs : 0 < s) (ε : ℚ) (hε : ε*ε = 1)
    (Q : Fin (d+1) → ℚ[X])
    (h : applyOperator Q (restore (s+1) (primitive (s+1) ε 0)) = 0)
    (v : Space ℚ (s+1)) :
    applyOperator Q (restore (s+1) (logDerivative^[s+1] (productMap (s+1) ε v))) = 0 := by
  apply restored_derivatives_solution
  apply on_products hs ε hε
  apply restore_injective (s+1)
  rw [restore_intertwining,h]
  funext n
  simp [restore,eulerAction]

theorem ordinary_inclusion (hs : 0 < s) (Q : Fin (d+1) → ℚ[X])
    (h : applyOperator Q (restore (s+1) (primitive (s+1) (1 : ℚ) 0)) = 0) :
    restoredProductSpace (s+1) ≤ solutionSpace Q := by
  intro f hf
  obtain ⟨v,_,rfl⟩ := (mem_restoredProductSpace_iff _ _).mp hf
  exact restored_equation hs 1 (by norm_num) Q h v

theorem alternating_inclusion (hs : 0 < s) (Q : Fin (d+1) → ℚ[X])
    (h : applyOperator Q (restore (s+1) (primitive (s+1) (-1 : ℚ) 0)) = 0) :
    restoredAlternatingProductSpace (s+1) ≤ solutionSpace Q := by
  intro f hf
  obtain ⟨v,rfl⟩ := (mem_restoredAlternatingProductSpace_iff _ _).mp hf
  exact restored_equation hs (-1) (by norm_num) Q h v

end
end BinomialPowerSums.SeedSharp


-- SOURCE: BinomialPowerSums/GeometricObstructionIndicialPropagation.lean

/-! # Detection from any nonzero scalar Bessel product

The raising operator applied 2s times carries the distinguished entry
to the opposite corner with a positive integral multiplicity. Two wrap
steps send that corner back to the distinguished coordinate and kill
all other entries. Constant relations are stable under both operations.
Thus a nonzero distinguished series detects the distinguished coordinate
of every constant relation, without any normalization of its initial jets.
-/

namespace BinomialPowerSums.SeedPropagation.Pair

open Polynomial Matrix Finset SeedFactorialContinuation SeedJetEvaluation
noncomputable section

variable {K : Type*} [Field K] {s : ℕ}

private theorem raise_vec (ε : K) (v : Index s → K) (a b : Fin (s+1)) :
    (raise s ε *ᵥ v) (a,b) =
      (if a = 0 then 0 else v (a-1,b)) + (if b = 0 then 0 else v (a,b-1)) := by
  by_cases ha : a = 0 <;> by_cases hb : b = 0 <;>
    simp [Matrix.mulVec,dotProduct,raise_apply,ha,hb,ite_mul,add_mul,sum_add_distrib]

private theorem wrap_vec (ε : K) (v : Index s → K) (a b : Fin (s+1)) :
    (wrap s ε *ᵥ v) (a,b) =
      (if a = 0 then v (a-1,b) else 0) + (if b = 0 then ε * v (a,b-1) else 0) := by
  by_cases ha : a = 0 <;> by_cases hb : b = 0 <;>
    simp [Matrix.mulVec,dotProduct,wrap_apply,ha,hb,ite_mul,add_mul,sum_add_distrib]

/-- Exactly the initial scalar coordinate reaches a given index after
the minimum number of raises. Its multiplicity counts directed paths. -/
theorem raise_paths (ε : K) (c : Index s → K) (n : ℕ) (a b : Fin (s+1))
    (h : a.val + b.val = n) :
    ∃ m : ℕ, 0 < m ∧ ((raise s ε).mulVec^[n] c) (a,b) = (m : K) * c (0,0) := by
  have hz : (0 : Fin (s+1)).val = 0 := rfl
  induction n generalizing a b with
  | zero =>
    have ha : a = 0 := Fin.ext (by simp; omega)
    have hb : b = 0 := Fin.ext (by simp; omega)
    exact ⟨1,one_pos,by simp [ha,hb]⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply',raise_vec]
    by_cases ha : a = 0
    · have hb : b ≠ 0 := by intro he; simp [ha,he] at h
      rw [if_pos ha,if_neg hb,zero_add]
      exact ih a (b-1) (by rw [Fin.val_sub_one_of_ne_zero hb]; omega)
    by_cases hb : b = 0
    · rw [if_neg ha,if_pos hb,add_zero]
      exact ih (a-1) b (by rw [Fin.val_sub_one_of_ne_zero ha]; omega)
    obtain ⟨m,hm,he⟩ := ih (a-1) b (by rw [Fin.val_sub_one_of_ne_zero ha]; omega)
    obtain ⟨l,hl,hf⟩ := ih a (b-1) (by rw [Fin.val_sub_one_of_ne_zero hb]; omega)
    exact ⟨m+l,by omega,by rw [if_neg ha,if_neg hb,he,hf,Nat.cast_add,add_mul]⟩

/-- Two wrap steps extract the opposite corner, even with an arbitrary
vector in the remaining coordinates. -/
theorem wrap_twice (hs : 0 < s) (ε : K) (v : Index s → K) :
    wrap s ε *ᵥ (wrap s ε *ᵥ v) =
      Pi.single (0,0) (2 * ε * v (Fin.last s,Fin.last s)) := by
  have hlast : (0 : Fin (s+1)) - 1 = Fin.last s := by
    apply Fin.ext
    rw [zero_sub,Fin.coe_neg_one,Fin.val_last]
  have hn : Fin.last s ≠ 0 := by
    intro h
    have he := congrArg Fin.val h
    simp only [Fin.val_last,Fin.val_zero] at he
    omega
  funext ⟨a,b⟩
  by_cases ha : a = 0 <;> by_cases hb : b = 0
  · subst a b
    simp only [wrap_vec,hlast,if_true,if_neg hn,zero_add,add_zero,Pi.single_eq_same]
    ring
  · rw [Pi.single_eq_of_ne (by simp [ha,hb])]
    simp [wrap_vec,ha,hb,hlast,hn]
  · rw [Pi.single_eq_of_ne (by simp [ha,hb])]
    simp [wrap_vec,ha,hb,hlast,hn]
  · rw [Pi.single_eq_of_ne (by simp [ha,hb])]
    simp [wrap_vec,ha,hb]

variable [LinearOrder K] [IsStrictOrderedRing K] {ε : K} {H : Index s → LogSeries K}

/-- Every horizontal vector with a nonzero scalar entry detects every
constant relation at the distinguished index. -/
theorem detect_nonzero (hs : 0 < s) (hε : ε * ε = 1)
    (h : Horizontal (raise s ε) (wrap s ε) H) (h₀ : H (0,0) ≠ 0)
    (c : Index s → K) (hc : (fun i => C (c i)) ∈ relations H) : c (0,0) = 0 := by
  have hrel := h.stable.constant_shifts (grading hs ε) (normal s ε hε)
  have ha (n : ℕ) : (fun i => C (((raise s ε).mulVec^[n] c) i)) ∈ relations H := by
    induction n with
    | zero => exact hc
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact (hrel _ ih).1
  obtain ⟨m,hm,he⟩ := raise_paths ε c (2*s) (Fin.last s) (Fin.last s)
    (by rw [Fin.val_last,two_mul])
  have hw := (hrel _ (hrel _ (ha (2*s))).2).2
  rw [wrap_twice hs,he] at hw
  let u := 2 * ε * ((m : K) * c (0,0))
  have hval : u • H (0,0) = 0 := by
    change (∑ i, act (C ((Pi.single (0,0) u : Index s → K) i)) (H i)) = 0 at hw
    rw [Finset.sum_eq_single (0,0)] at hw
    · simpa only [Pi.single_eq_same,act_C] using hw
    · intro i _ hi
      simp [Pi.single_eq_of_ne hi]
    · simp
  have hε' : ε ≠ 0 := by intro hz; simp [hz] at hε
  by_contra hne
  have hu : u ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hε')
    (mul_ne_zero (Nat.cast_ne_zero.mpr hm.ne') hne)
  exact h₀ ((smul_eq_zero.mp hval).resolve_left hu)

end
end BinomialPowerSums.SeedPropagation.Pair


-- SOURCE: BinomialPowerSums/SeedSharpReverse.lean

/-!
# The same annihilator for every nonzero restored solution

Given a nonzero restored product in the kernel, flatten the operator and
apply the detection theorem to a linear combination of Bessel vectors.
This gives the equation on the entire restored image, including the seed.
-/

namespace BinomialPowerSums.SeedSharp

open Polynomial Companions TensorChains SeedFactorialContinuation SeedBesselBasisContinuation
  SeedBesselProductContinuation SeedBesselTensorContinuation SeedBesselCompanionContinuation
  SeedOrdinaryProductRankContinuation SeedAlternatingProductRankContinuation
  SeedRestoredTaylorContinuation SeedAlternatingTaylorContinuation SeedIndicialBound
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

open SeedJetEvaluation SeedPropagation SeedLowerImageContinuation SeedChainKernelContinuation

variable {s d : ℕ}

theorem horizontal_sum {K : Type*} [Field K] {ι α : Type*} [Fintype ι] [Fintype α]
    {A B : Matrix ι ι K} (c : α → K) (H : α → ι → LogSeries K)
    (h : ∀ a, Horizontal A B (H a)) :
    Horizontal A B (fun i => ∑ a, c a • H a i) := by
  intro i
  change delta (∑ a, c a • H a i) =
    ∑ j, (A j i • (∑ a, c a • H a j) + B j i • move (∑ a, c a • H a j))
  have he (a : α) : delta (H a i) = ∑ j, (A j i • H a j + B j i • move (H a j)) :=
    h a i
  rw [map_sum]
  simp only [map_smul,he,Finset.smul_sum,smul_add,map_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  rw [smul_comm (c a) (A j i),smul_comm (c a) (B j i)]

theorem vector_of_product {K : Type*} [Field K] [CharZero K] (ε : K) (v : Space K (s+1)) :
    ∃ H : Pair.Index s → LogSeries K,
      Horizontal (Pair.raise s ε) (Pair.wrap s ε) H ∧ H (0,0) = productMap (s+1) ε v := by
  let F (a : Fin (s+1)) (i : Pair.Index s) := ∑ b, v a b • Pair.vector ε a b i
  have hF (a) : Horizontal (Pair.raise s ε) (Pair.wrap s ε) (F a) :=
    horizontal_sum (v a) (Pair.vector ε a) (Pair.vector_equation ε a)
  refine ⟨_,horizontal_sum (fun _ => 1) F hF,?_⟩
  simp only [one_smul,F,Pair.vector_zero,productMap_apply]

theorem reverse_product (hs : 0 < s) (ε : ℚ) (hε : ε*ε = 1)
    (P : Fin (d+1) → ℚ[X]) (v : Space ℚ (s+1))
    (hne : restore (s+1) (productMap (s+1) ε v) ≠ 0)
    (hp : applyOperator P (restore (s+1) (productMap (s+1) ε v)) = 0) :
    applyOperator (flatten (s+1) P) (primitive (s+1) ε 0) = 0 := by
  obtain ⟨H,hH,he⟩ := vector_of_product ε v
  have hn : H (0,0) ≠ 0 := by
    intro hz
    apply hne
    rw [← he,hz]
    funext n
    simp [restore]
  have hflat : applyOperator (flatten (s+1) P) (H (0,0)) = 0 := by
    apply restore_injective (s+1)
    rw [he,restore_intertwining,hp]
    funext n
    simp [restore,eulerAction]
  have hz := hH.stable.operatorRow_zero (Pair.grading hs ε) (Pair.normal s ε hε)
    (0,0) (Pair.detect_nonzero hs hε hH hn) (flatten (s+1) P)
    ((hH.operator _ _).trans hflat)
  have h0 : Horizontal (Pair.raise s ε) (Pair.wrap s ε)
      (Pair.vector ε (0 : Fin (s+1)) 0) := Pair.vector_equation ε 0 0
  have h := h0.operator (0,0) (flatten (s+1) P)
  rw [hz,map_zero,Pair.vector_zero] at h
  rw [primitive_zero]
  exact h.symm

theorem reverse_equation (hs : 0 < s) (ε : ℚ) (hε : ε*ε = 1)
    (P : Fin (d+1) → ℚ[X]) (v : Space ℚ (s+1))
    (hne : restore (s+1) (logDerivative^[s+1] (productMap (s+1) ε v)) ≠ 0)
    (hp : applyOperator P (restore (s+1)
      (logDerivative^[s+1] (productMap (s+1) ε v))) = 0)
    (u : Space ℚ (s+1)) :
    applyOperator P (restore (s+1) (logDerivative^[s+1] (productMap (s+1) ε u))) = 0 := by
  rw [productMap_iterate] at hne hp
  exact restored_derivatives_solution _ _ _ (on_products hs ε hε _
    (reverse_product hs ε hε P _ hne hp) u)

theorem ordinary_reverse {r : ℕ} (hr : 2 ≤ r) {d : ℕ}
    (P : Fin (d+1) → ℚ[X]) (w : LogSeries ℚ)
    (hw : w ∈ restoredProductSpace r) (hne : w ≠ 0) (hp : applyOperator P w = 0) :
    applyOperator P (restore r (primitive r 1 0)) = 0 := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  obtain ⟨v,_,rfl⟩ := (mem_restoredProductSpace_iff _ _).mp hw
  have hk : 0 < symmetricRemaining (s+1) (s+1) (0 : Fin (s+1)) := by
    simp [symmetricRemaining,len]
    omega
  have ht := ((ordinary_log_free_iff s _).mpr
    (Submodule.subset_span (Set.mem_range_self
      (⟨0,hk⟩ : OrdinaryBottom (s+1))))).1
  obtain ⟨u,_,hu⟩ := (mem_restoredProductSpace_iff _ _).mp ht
  have h := reverse_equation (s := s) (by omega) 1 (by norm_num) P v hne hp u
  rw [hu] at h
  exact h

theorem alternating_reverse {r : ℕ} (hr : 2 ≤ r) {d : ℕ}
    (P : Fin (d+1) → ℚ[X]) (w : LogSeries ℚ)
    (hw : w ∈ restoredAlternatingProductSpace r) (hne : w ≠ 0) (hp : applyOperator P w = 0) :
    applyOperator P (restore r (primitive r (-1) 0)) = 0 := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  obtain ⟨v,rfl⟩ := (mem_restoredAlternatingProductSpace_iff _ _).mp hw
  have hk : 0 < remainingHeights (s+1) (s+1) (0 : Fin (s+1)) := by
    dsimp [remainingHeights,len]
    omega
  have ht := ((alternating_log_free_iff s _).mpr
    (Submodule.subset_span (Set.mem_range_self
      (⟨0,hk⟩ : AlternatingBottom (s+1))))).1
  obtain ⟨u,hu⟩ := (mem_restoredAlternatingProductSpace_iff _ _).mp ht
  have h := reverse_equation (s := s) (by omega) (-1) (by norm_num) P v hne hp u
  rw [hu] at h
  exact h

end
end BinomialPowerSums.SeedSharp


-- SOURCE: BinomialPowerSums/SeedPropagationFactors.lean

/-!
# Composition and detection of proper right factors

Distribute two polynomial Euler operators, translating each left symbol
by the shift contributed by the right symbol. On a full space of formal
logarithmic solutions, a left factor of smaller order cannot annihilate
the image of an injective right factor.
-/

namespace BinomialPowerSums.SeedPropagation

open SeedIndicialBound SeedFactorialContinuation Polynomial Finset
noncomputable section

variable {K : Type*} [Field K] {d e : ℕ}

/-- The linear action of a polynomial Euler operator. -/
def evaluate (P : Fin (d+1) → K[X]) : Module.End K (LogSeries K) where
  toFun := applyOperator P
  map_add' f g := by
    funext n
    simp only [applyOperator, Pi.add_apply, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : i.val ≤ n <;> simp [shift, hi, eulerAction]
  map_smul' a f := by
    funext n
    simp only [applyOperator, Pi.smul_apply, Finset.smul_sum, RingHom.id_apply]
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : i.val ≤ n <;> simp [shift, hi, eulerAction]

theorem euler_shift (q p : K[X]) (i j : ℕ) (f : LogSeries K) :
    shift i (eulerAction q (shift j (eulerAction p f))) =
      shift (i+j) (eulerAction (q.comp (X+C (j : K)) * p) f) := by
  funext n
  by_cases hn : i+j ≤ n
  · have hc : ((n-i-j : ℕ) : K) + (j : K) = ((n-i : ℕ) : K) := by
      rw [Nat.cast_sub (by omega : j ≤ n-i), sub_add_cancel]
    simp only [shift, if_pos (by omega : i ≤ n), if_pos (by omega : j ≤ n-i),
      if_pos hn, eulerAction, ← Nat.sub_sub, mul_comp, comp_assoc,
      add_comp, X_comp, C_comp, add_assoc, ← map_add, hc, action_mul]
  · by_cases hi : i ≤ n
    · simp [shift, hi, hn, show ¬ j ≤ n-i by omega, eulerAction]
    · simp [shift, hi, hn]

theorem shift_sum {J : Type*} [Fintype J] (i : ℕ) (f : J → LogSeries K) :
    shift i (∑ j, f j) = ∑ j, shift i (f j) := by
  funext n
  by_cases hi : i ≤ n <;> simp [shift, hi, Finset.sum_apply]

theorem row_sum {J : Type*} [Fintype J] (p : J → K[X]) (f : LogSeries K) :
    eulerAction (∑ j, p j) f = ∑ j, eulerAction (p j) f := by
  funext n
  simp only [eulerAction, Polynomial.sum_comp, action, map_sum, LinearMap.sum_apply,
    Finset.sum_apply]

/-- Coefficients in the normal form of `Q ∘ P`. -/
def compose (Q : Fin (e+1) → K[X]) (P : Fin (d+1) → K[X]) (k : Fin (e+d+1)) : K[X] :=
  ∑ i, ∑ j, if i.val+j.val = k.val then (Q i).comp (X+C (j.val : K)) * P j else 0

theorem as_sum (P : Fin (d+1) → K[X]) (f : LogSeries K) :
    applyOperator P f = ∑ j, shift j.val (eulerAction (P j) f) := by
  funext n
  simp only [applyOperator, Finset.sum_apply]

theorem composition (Q : Fin (e+1) → K[X]) (P : Fin (d+1) → K[X]) (f : LogSeries K) :
    applyOperator (compose Q P) f = applyOperator Q (applyOperator P f) := by
  rw [as_sum, as_sum Q, as_sum P]
  simp only [compose, row_sum, shift_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  have he : eulerAction (Q i) (∑ j, shift j.val (eulerAction (P j) f)) =
      ∑ j, eulerAction (Q i) (shift j.val (eulerAction (P j) f)) := by
    funext n
    simp only [eulerAction, Finset.sum_apply, map_sum]
  rw [he, shift_sum, sum_comm]
  refine sum_congr rfl fun j _ => ?_
  let k : Fin (e+d+1) := ⟨i.val+j.val, by omega⟩
  rw [sum_eq_single k]
  · rw [if_pos (show i.val+j.val = k.val from rfl), euler_shift]
  · intro l _ hl
    rw [if_neg (show i.val+j.val ≠ l.val from fun h => hl (Fin.ext h.symm))]
    funext n
    simp [shift, eulerAction, action]
  · exact fun h => (h (mem_univ _)).elim

/-- Two-way transfer of annihilators between one seed and each nonzero
member of the candidate full logarithmic solution space. -/
structure CommonEquations (f : LogSeries K) (W : Submodule K (LogSeries K)) : Prop where
  forward : ∀ {d : ℕ} (P : Fin (d+1) → K[X]), applyOperator P f = 0 → W ≤ solutionSpace P
  backward : ∀ {d : ℕ} (P : Fin (d+1) → K[X]) (w : LogSeries K),
    w ∈ W → w ≠ 0 → applyOperator P w = 0 → applyOperator P f = 0

/-- If a left factor of order less than the solution rank kills the image
of the seed under the right factor, the right factor already kills the seed. -/
theorem CommonEquations.factor [CharZero K] {f : LogSeries K} {W : Submodule K (LogSeries K)}
    (h : CommonEquations f W) {m : ℕ} (hm : m < Module.finrank K W)
    (Q : Fin (e+1) → K[X]) (hQ : Q ≠ 0) (hd : ∀ i, (Q i).natDegree ≤ m)
    (P : Fin (d+1) → K[X]) (hQP : applyOperator Q (applyOperator P f) = 0) :
    applyOperator P f = 0 := by
  have hall := h.forward (compose Q P) ((composition Q P f).trans hQP)
  let F : W →ₗ[K] solutionSpace Q :=
    ((evaluate P).comp W.subtype).codRestrict _ (fun w => by
      change applyOperator Q (applyOperator P w.val) = 0
      rw [← composition]
      exact hall w.prop)
  by_contra hne
  have hi : Function.Injective F := by
    apply (injective_iff_map_eq_zero _).mpr
    intro w hw
    by_contra hne'
    exact hne (h.backward P w.val w.prop (fun hz => hne' (Subtype.ext hz)) (congrArg Subtype.val hw))
  obtain ⟨hfin, hb⟩ := dimension_bound hQ hd
  exact hm.not_ge ((LinearMap.finrank_le_finrank_of_injective hi).trans hb)

end
end BinomialPowerSums.SeedPropagation


-- SOURCE: BinomialPowerSums/SeedJetCommon.lean

/-!
# From polynomial jet propagation to irreducibility for Euler operators

The argument applies in characteristic zero over any field for which the
two-factor jet propagation property is proved. Both signs are handled on
the Bessel variable, before quadratic descent.
-/

namespace BinomialPowerSums.SeedJetCommon

open Polynomial TensorChains SeedFactorialContinuation SeedBesselProductContinuation
  SeedBesselTensorContinuation SeedScalarProductRankContinuation SeedScalarTaylorContinuation
  SeedIndicialBound SeedPropagation SeedJetEvaluation
  SeedLowerImageContinuation SeedChainKernelContinuation

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

variable {K : Type*} [Field K] [CharZero K] {s : ℕ} {ε : K}

def Transfers (s : ℕ) (ε : K) : Prop :=
  ∀ {d : ℕ} {H G : Pair.Index s → LogSeries K},
    Horizontal (Pair.raise s ε) (Pair.wrap s ε) H → H (0,0) ≠ 0 →
    ∀ Q : Fin (d+1) → K[X], applyOperator Q (H (0,0)) = 0 →
      Horizontal (Pair.raise s ε) (Pair.wrap s ε) G → applyOperator Q (G (0,0)) = 0

def image (ε : K) (v : Space K (s+1)) :=
  restore (s+1) (logDerivative^[s+1] (productMap (s+1) ε v))

theorem transfer (ht : Transfers s ε) {d : ℕ} (Q : Fin (d+1) → K[X])
    (v w : Space K (s+1)) (hne : image ε v ≠ 0)
    (hp : applyOperator Q (image ε v) = 0) : applyOperator Q (image ε w) = 0 := by
  obtain ⟨H,hH,he⟩ := SeedSharp.vector_of_product ε ((lower K (s+1) ^ (s+1)) v)
  obtain ⟨G,hG,hg⟩ := SeedSharp.vector_of_product ε w
  rw [← productMap_iterate] at he
  have hn : H (0,0) ≠ 0 := by
    intro hz
    apply hne
    rw [image,← he,hz]
    funext n
    simp [restore]
  have hflat : applyOperator (flatten (s+1) Q) (H (0,0)) = 0 := by
    apply restore_injective (s+1)
    rw [he,restore_intertwining,show applyOperator Q (restore (s+1)
      (logDerivative^[s+1] (productMap (s+1) ε v))) = 0 from hp]
    funext n
    simp [restore,eulerAction]
  have hf := ht hH hn _ hflat hG
  rw [hg] at hf
  exact restored_derivatives_solution _ _ _ hf

theorem common (ht : Transfers s ε) (W : Submodule K (LogSeries K))
    (hw : ∀ f ∈ W, ∃ v : Space K (s+1), image ε v = f)
    (f : LogSeries K) (hf : f ∈ W) (hne : f ≠ 0) :
    CommonEquations f W := by
  obtain ⟨v,rfl⟩ := hw f hf
  constructor
  · intro d Q h w hw'
    obtain ⟨u,rfl⟩ := hw w hw'
    exact transfer ht Q v u hne h
  · intro d Q w hw' hn h
    obtain ⟨u,rfl⟩ := hw w hw'
    exact transfer ht Q u v hn h

def seed (r : ℕ) (ε : K) := restore r (primitive r ε 0)

theorem seed_ne_zero (r : ℕ) (ε : K) : seed r ε ≠ 0 := by
  intro hz
  have h := congrFun hz 0
  simp [seed,SeedBesselContinuation.restore_zero,primitive,convolution,
    basisSeries_zero_coefficient] at h

theorem ordinary_common (hs : 0 < s) (ht : Transfers s (1 : K)) :
    CommonEquations (seed (s+1) (1 : K)) (restoredProductSpace (s+1)) := by
  refine common ht _ ?_ _ ?_ (seed_ne_zero _ _)
  · intro f hf
    obtain ⟨v,_,hv⟩ := (mem_restoredProductSpace_iff _ _).mp hf
    exact ⟨v,hv⟩
  · have hk : 0 < symmetricRemaining (s+1) (s+1) (0 : Fin (s+1)) := by
      simp [symmetricRemaining,len]
      omega
    exact ((ordinary_log_free_iff s _).mpr
      (Submodule.subset_span ⟨⟨0,hk⟩,rfl⟩)).1

theorem alternating_common (hs : 0 < s) (ht : Transfers s (-1 : K)) :
    CommonEquations (seed (s+1) (-1 : K)) (restoredAlternatingProductSpace (s+1)) := by
  refine common ht _ ?_ _ ?_ (seed_ne_zero _ _)
  · intro f hf
    exact (mem_restoredAlternatingProductSpace_iff _ _).mp hf
  · have hk : 0 < remainingHeights (s+1) (s+1) (0 : Fin (s+1)) := by
      dsimp [remainingHeights,len]
      omega
    exact ((alternating_log_free_iff s _).mpr
      (Submodule.subset_span ⟨⟨0,hk⟩,rfl⟩)).1

/-- No composition of two nonzero lower-order polynomial Euler operators
annihilates the series. No restriction is placed on the shift degrees. -/
def NoFactorization (f : LogSeries K) (r : ℕ) : Prop :=
  ∀ {e d : ℕ} (Q : Fin (e+1) → K[X]) (P : Fin (d+1) → K[X]),
    Q ≠ 0 → P ≠ 0 → (∀ j, (Q j).natDegree < r) → (∀ i, (P i).natDegree < r) →
    applyOperator Q (applyOperator P f) ≠ 0

theorem noFactorization {W : Submodule K (LogSeries K)} {f : LogSeries K}
    (hf : CommonEquations f W) :
    NoFactorization f (Module.finrank K W) := by
  intro e d Q P hn hp hqord hpord he
  let r := Module.finrank K W
  have hr : r - 1 < r := by have := hqord 0; dsimp [r]; omega
  have hP := hf.factor hr Q hn (fun j => Nat.le_sub_one_of_lt (hqord j)) P he
  obtain ⟨hfd,hb⟩ := dimension_bound hp (m := r - 1)
    (fun i => Nat.le_sub_one_of_lt (hpord i))
  exact hr.not_ge ((Submodule.finrank_mono (hf.forward P hP)).trans hb)

theorem ordinary_noFactorization (hs : 0 < s) (ht : Transfers s (1 : K)) :
    NoFactorization (seed (s+1) (1 : K)) ((s+2)^2/8) := by
  rw [← restoredProductSpace_finrank (K := K) s]
  exact noFactorization (ordinary_common hs ht)

theorem alternating_noFactorization (hs : 0 < s) (ht : Transfers s (-1 : K)) :
    NoFactorization (seed (s+1) (-1 : K)) ((s+1)^2/4) := by
  rw [← restoredAlternatingProductSpace_finrank (K := K) s]
  exact noFactorization (alternating_common hs ht)

end
end BinomialPowerSums.SeedJetCommon


-- SOURCE: BinomialPowerSums/SeedPropagationRealification.lean

/-!
# Realification of a complex relation space

For a connection with real matrices, a complex polynomial row is the
sum of two real rows with coefficients 1 and i. Pull a stable complex
submodule back to this doubled real system. This retains both grading
and normality, including for relations with genuinely complex entries.
-/

namespace BinomialPowerSums.SeedPropagation.Realification

open Matrix Polynomial Finset
noncomputable section

variable {ι : Type*}

def dup (A : Matrix ι ι ℝ) : Matrix (ι × Bool) (ι × Bool) ℝ :=
  blockDiagonal fun _ => A

def ofR : ℝ[X] →+* ℂ[X] := Polynomial.mapRingHom Complex.ofRealHom

theorem ofR_C (a : ℝ) : ofR (C a) = C (a : ℂ) := by simp [ofR]

theorem ofR_X : ofR X = X := by simp [ofR]

def join : (ι × Bool → ℝ[X]) →+ (ι → ℂ[X]) where
  toFun p i := ofR (p (i,true)) + C Complex.I * ofR (p (i,false))
  map_zero' := by ext1; simp
  map_add' p q := by ext1; simp; ring

theorem join_apply (p : ι × Bool → ℝ[X]) (i : ι) :
    join p i = ofR (p (i,true)) + C Complex.I * ofR (p (i,false)) := rfl

theorem join_smul (a : ℝ[X]) (p : ι × Bool → ℝ[X]) :
    join (a • p) = ofR a • join p := by
  funext i
  simp only [join_apply, Pi.smul_apply, smul_eq_mul, map_mul]
  ring

def pre (N : Submodule ℂ[X] (ι → ℂ[X])) : Submodule ℝ[X] (ι × Bool → ℝ[X]) where
  carrier := {p | join p ∈ N}
  zero_mem' := by simpa only [Set.mem_ofPred_eq, map_zero] using N.zero_mem
  add_mem' {p q} hp hq := by
    change join (p+q) ∈ N
    rw [map_add]
    exact N.add_mem hp hq
  smul_mem' a p hp := by
    change join (a • p) ∈ N
    rw [join_smul]
    exact N.smul_mem _ hp

variable {A B : Matrix ι ι ℝ} {g : ι → ℕ} {r : ℕ}

theorem grading (hg : Grading g r A B) :
    Grading (fun i => g i.1) r (dup A) (dup B) := by
  refine ⟨hg.order, fun i j hij => hg.raise i.1 j.1 ?_, fun i j hij => hg.wrap i.1 j.1 ?_⟩
  · exact fun h => hij (by simp [dup, blockDiagonal_apply, h])
  · exact fun h => hij (by simp [dup, blockDiagonal_apply, h])

variable [Fintype ι]

theorem normal (h : (A+B) * (A+B)ᵀ = (A+B)ᵀ * (A+B)) :
    (dup A + dup B) * (dup A + dup B)ᵀ = (dup A + dup B)ᵀ * (dup A + dup B) := by
  have he : dup A + dup B = dup (A+B) := (blockDiagonal_add _ _).symm
  rw [he]
  simp only [dup, blockDiagonal_transpose, ← blockDiagonal_mul, h]

theorem dup_mulVec (A : Matrix ι ι ℝ) (c : ι × Bool → ℝ) (i : ι) (b : Bool) :
    (dup A *ᵥ c) (i,b) = (A *ᵥ fun j => c (j,b)) i := by
  cases b <;> simp [dup, mulVec, dotProduct, Fintype.sum_prod_type, blockDiagonal_apply']

theorem dup_connection (p : ι × Bool → ℝ[X]) (i : ι) (b : Bool) :
    connection (dup A) (dup B) p (i,b) = connection A B (fun j => p (j,b)) i := by
  cases b <;> simp [dup, connection, Fintype.sum_prod_type, blockDiagonal_apply']

theorem join_connection (p : ι × Bool → ℝ[X]) :
    join (connection (dup A) (dup B) p) =
      connection (A.map Complex.ofRealHom) (B.map Complex.ofRealHom) (join p) := by
  have hd (q : ℝ[X]) : ofR (derivative q) = derivative (ofR q) :=
    (Polynomial.derivative_map _ _).symm
  funext i
  rw [join_apply, dup_connection, dup_connection]
  simp only [connection, join_apply, map_add, map_sum, map_mul, ofR_C, ofR_X, hd,
    derivative_mul, derivative_C, Matrix.map_apply, Complex.ofRealHom_eq_coe]
  rw [mul_add (C Complex.I), Finset.mul_sum, ← add_assoc,
    add_right_comm _ (∑ _, _), add_assoc, ← sum_add_distrib]
  congr 1
  · ring
  · exact sum_congr rfl fun j _ => by ring

theorem stable {N : Submodule ℂ[X] (ι → ℂ[X])}
    (h : Stable (A.map Complex.ofRealHom) (B.map Complex.ofRealHom) N) :
    Stable (dup A) (dup B) (pre N) := by
  refine ⟨fun p hp => h.saturated _ ?_, fun p hp => ?_⟩
  · change join (X • p) ∈ N at hp
    rwa [join_smul, ofR_X] at hp
  · change join (connection (dup A) (dup B) p) ∈ N
    rw [join_connection]
    exact h.closed _ hp

end
end BinomialPowerSums.SeedPropagation.Realification


-- SOURCE: BinomialPowerSums/SeedPropagationComplexRows.lean

/-!
# Complex cyclic rows in the doubled real system

Lift each constant multiple of a jet row to the real visible subspace
and then assemble the polynomial operator there. Its intersection with
the pulled-back relation space is zero.
-/

namespace BinomialPowerSums.SeedPropagation.Realification

open Matrix Polynomial Finset
noncomputable section

variable {ι : Type*} [Fintype ι] {A B : Matrix ι ι ℝ}
  {N : Submodule ℂ[X] (ι → ℂ[X])} {g : ι → ℕ} {r : ℕ}

theorem connection_C_smul (M T : Matrix ι ι ℂ) (a : ℂ) (p : ι → ℂ[X]) :
    connection M T (C a • p) = C a • connection M T p := by
  funext i
  simp only [Pi.smul_apply, smul_eq_mul, connection, derivative_mul, derivative_C]
  rw [mul_add (C a), Finset.mul_sum]
  congr 1
  · ring
  · exact sum_congr rfl fun j _ => by ring

variable [DecidableEq ι]

theorem operatorRow_zero
    (h : Stable (A.map Complex.ofRealHom) (B.map Complex.ofRealHom) N)
    (hg : Grading g r A B) (hn : (A+B) * (A+B)ᵀ = (A+B)ᵀ * (A+B))
    (i : ι) (hi : ∀ b : Bool, ∀ c : ι × Bool → ℝ, (fun j => C (c j)) ∈ pre N → c (i,b) = 0)
    {d : ℕ} (Q : Fin (d+1) → ℂ[X])
    (hp : operatorRow (A.map Complex.ofRealHom) (B.map Complex.ofRealHom) i Q ∈ N) :
    operatorRow (A.map Complex.ofRealHom) (B.map Complex.ofRealHom) i Q = 0 := by
  let U := visible (fun j => g j.1) (pre N)
  let V := coefficientModule U
  let D := connection (A.map Complex.ofRealHom) (B.map Complex.ofRealHom)
  have he (b : Bool) : Pi.single (i,b) (1 : ℝ[X]) ∈ V := by
    intro n
    have hcoeff : (fun j => ((Pi.single (i,b) 1 : ι × Bool → ℝ[X]) j).coeff n) =
        (1 : ℝ[X]).coeff n • Pi.single (i,b) (1 : ℝ) := by
      funext j
      by_cases hj : j = (i,b)
      · simp [hj]
      · simp [hj]
    rw [hcoeff]
    exact U.smul_mem _ (visible_single _ (hi b))
  have hv (a : ℂ) (k : ℕ) : ∃ v ∈ V, join v = C a • D^[k] (Pi.single i 1) := by
    induction k with
    | zero =>
      refine ⟨_, V.add_mem (V.smul_mem (C a.re) (he true)) (V.smul_mem (C a.im) (he false)), ?_⟩
      funext j
      by_cases hj : j = i
      · subst j
        have ha : C (a.re : ℂ) + C (a.im : ℂ) * C Complex.I = C a := by
          rw [← map_mul, ← map_add, Complex.re_add_im]
        simp [join_apply, ofR_C, mul_comm (C Complex.I), ha]
      · simp [join_apply, hj]
    | succ k ih =>
      obtain ⟨v, hv, hv'⟩ := ih
      refine ⟨_, connection_mem ((stable h).visible_shifts (grading hg) (normal hn)) hv, ?_⟩
      rw [join_connection, hv', connection_C_smul, Function.iterate_succ_apply']
  choose v hv hv' using hv
  let w := ∑ j : Fin (d+1), (X ^ j.val : ℝ[X]) •
    ∑ k ∈ (Q j).support, v ((Q j).coeff k) k
  have hw : w ∈ V := V.sum_mem fun j _ => V.smul_mem _ (V.sum_mem fun k _ => hv _ k)
  have hrow : join w = operatorRow (A.map Complex.ofRealHom) (B.map Complex.ofRealHom) i Q := by
    simp only [w, map_sum, join_smul, map_pow, ofR_X, hv', D, operatorRow, Polynomial.sum_def]
  have hw' : w ∈ pre N := by
    change join w ∈ N
    rwa [hrow]
  have hz : w = 0 := by
    funext j
    ext n
    rw [Pi.zero_apply, coeff_zero]
    exact congrFun (visible_disjoint (hw n) ((stable h).coefficient
      (grading hg) (normal hn) _ hw' n)) j
  rw [← hrow, hz, map_zero]

end
end BinomialPowerSums.SeedPropagation.Realification


-- SOURCE: BinomialPowerSums/SeedPropagationComplex.lean

/-!
# Propagation from any nonzero scalar solution over the complex numbers

Realifying the entire polynomial relation space permits arbitrary complex
coefficients in both the operator and the two solution columns. The same
two wrap steps detect the two real coordinates at the origin.
-/

namespace BinomialPowerSums.SeedPropagation.Pair

open Matrix Polynomial Finset SeedFactorialContinuation SeedJetEvaluation
open Realification (dup pre dup_mulVec join_apply ofR_C)
noncomputable section

variable {s : ℕ} {η : ℝ} {H : Index s → LogSeries ℂ}

theorem complex_detect (hs : 0 < s) (hη : η * η = 1)
    (h : Stable ((raise s η).map Complex.ofRealHom) ((wrap s η).map Complex.ofRealHom)
      (relations H)) (h₀ : H (0,0) ≠ 0)
    (b : Bool) (c : Index s × Bool → ℝ) (hc : (fun i => C (c i)) ∈ pre (relations H)) :
    c ((0,0),b) = 0 := by
  have hrel := (Realification.stable h).constant_shifts (Realification.grading (grading hs η))
    (Realification.normal (normal s η hη))
  let A := dup (raise s η)
  let B := dup (wrap s η)
  have ha (n : ℕ) : (fun i => C ((A.mulVec^[n] c) i)) ∈ pre (relations H) := by
    induction n with
    | zero => exact hc
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact (hrel _ ih).1
  have hei (n : ℕ) (t : Bool) : (fun i => (A.mulVec^[n] c) (i,t)) =
      (raise s η).mulVec^[n] (fun i => c (i,t)) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      funext i
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
      exact dup_mulVec _ _ _ _
  let v := A.mulVec^[2*s] c
  let u (t : Bool) := 2 * η * v ((Fin.last s,Fin.last s),t)
  have he (i : Index s) (t : Bool) :
      (B *ᵥ (B *ᵥ v)) (i,t) = (Pi.single (0,0) (u t) : Index s → ℝ) i := by
    simp only [B, dup_mulVec, wrap_twice hs, u]
  have hw := (hrel _ (hrel _ (ha (2*s))).2).2
  have hval : ((u true : ℂ) + Complex.I * (u false : ℂ)) • H (0,0) = 0 := by
    change (∑ i, act (Realification.join (fun j => C ((B *ᵥ (B *ᵥ v)) j)) i) (H i)) = 0 at hw
    rw [Finset.sum_eq_single (0,0)] at hw
    · simpa only [join_apply, he, Pi.single_eq_same, ofR_C, ← map_mul, ← map_add, act_C] using hw
    · intro i _ hi
      simp [join_apply, he, Pi.single_eq_of_ne hi]
    · simp
  have hu := (smul_eq_zero.mp hval).resolve_right h₀
  have huz : u b = 0 := by
    cases b
    · simpa using congrArg Complex.im hu
    · simpa using congrArg Complex.re hu
  obtain ⟨m, hm, hm'⟩ := raise_paths η (fun i => c (i,b)) (2*s) (Fin.last s) (Fin.last s)
    (by rw [Fin.val_last, two_mul])
  have hv : v ((Fin.last s,Fin.last s),b) = (m : ℝ) * c ((0,0),b) :=
    (congrFun (hei (2*s) b) _).trans hm'
  have hη' : η ≠ 0 := by intro hz; simp [hz] at hη
  unfold u at huz
  rw [hv] at huz
  exact (mul_eq_zero.mp ((mul_eq_zero.mp huz).resolve_left
    (mul_ne_zero two_ne_zero hη'))).resolve_left (Nat.cast_ne_zero.mpr hm.ne')

theorem complex_propagate {d : ℕ} {ε : ℂ} {G : Index s → LogSeries ℂ}
    (hs : 0 < s) (hε : ε*ε=1) (h : Horizontal (raise s ε) (wrap s ε) H)
    (h₀ : H (0,0) ≠ 0) (Q : Fin (d+1) → ℂ[X]) (hp : applyOperator Q (H (0,0)) = 0)
    (hG : Horizontal (raise s ε) (wrap s ε) G) : applyOperator Q (G (0,0)) = 0 := by
  obtain ⟨a, ha, he⟩ : ∃ a : ℝ, a*a=1 ∧ (a : ℂ) = ε := by
    rcases mul_self_eq_one_iff.mp hε with hh | hh
    · exact ⟨1, by simp, by simp [hh]⟩
    · exact ⟨-1, by simp, by simp [hh]⟩
  have hA : (raise s a).map Complex.ofRealHom = raise s ε := by
    ext ⟨i,j⟩ k
    simp only [Matrix.map_apply, raise_apply]
    split_ifs <;> simp
  have hB : (wrap s a).map Complex.ofRealHom = wrap s ε := by
    ext ⟨i,j⟩ k
    simp only [Matrix.map_apply, wrap_apply]
    split_ifs <;> simp [he]
  have hr := h.stable
  rw [← hA, ← hB] at hr
  have hz := Realification.operatorRow_zero hr (grading hs a) (normal s a ha)
    (0,0) (complex_detect hs ha hr h₀) Q
  rw [hA, hB] at hz
  rw [← hG.operator, hz ((h.operator _ _).trans hp), map_zero]

end
end BinomialPowerSums.SeedPropagation.Pair


-- SOURCE: BinomialPowerSums/SeedJetComplex.lean

/-!
# Complex Euler operators on the full restored solution spaces

The alternating assertion uses the variable x after z = -x².
-/

namespace BinomialPowerSums.SeedJetCommon

open SeedPropagation SeedScalarProductRankContinuation
noncomputable section

theorem complex_transfers {s : ℕ} (hs : 0 < s) (ε : ℂ) (hε : ε * ε = 1) :
    Transfers s ε := by
  intro d H G h hh Q hp hG
  exact Pair.complex_propagate hs hε h hh Q hp hG

theorem complex_ordinary (r : ℕ) (hr : 2 ≤ r) :
    CommonEquations (seed r (1 : ℂ)) (restoredProductSpace r) ∧
      NoFactorization (seed r (1 : ℂ)) ((r+1)^2/8) := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  have hs : 0 < s := by omega
  have ht : Transfers s (1 : ℂ) := complex_transfers hs (1 : ℂ) (by simp)
  exact ⟨ordinary_common hs ht,ordinary_noFactorization hs ht⟩

theorem complex_alternating (r : ℕ) (hr : 2 ≤ r) :
    CommonEquations (seed r (-1 : ℂ)) (restoredAlternatingProductSpace r) ∧
      NoFactorization (seed r (-1 : ℂ)) (r^2/4) := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  have hs : 0 < s := by omega
  have ht : Transfers s (-1 : ℂ) := complex_transfers hs (-1 : ℂ) (by simp)
  exact ⟨alternating_common hs ht,alternating_noFactorization hs ht⟩

end
end BinomialPowerSums.SeedJetCommon


-- SOURCE: BinomialPowerSums/SeedJetFullKernel.lean

/-!
# Full formal logarithmic kernels in complex Euler normal form

Every nonzero operator of seed order annihilating the seed has exactly
the restored product space as its kernel in ℂ[log x][[x]]. The signed
Taylor solutions use the even part before descent.
-/

namespace BinomialPowerSums.SeedJetCommon

open Polynomial Companions SeedFactorialContinuation SeedIndicialBound
  SeedScalarProductRankContinuation SeedScalarTaylorContinuation SeedScalarCompatibilityContinuation
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {r d : ℕ}

theorem ordinary_seed (r : ℕ) :
    seed r (1 : ℂ) = constantSeries (fun n => ((ordinary r n : ℚ) : ℂ)) := by
  funext n
  simpa only [Nat.mul_zero,ordinaryCompanion_zero,seed,constantSeries_apply]
    using (restore_ordinary_primitive (K := ℂ) r 0 n)

theorem signed_seed (r : ℕ) :
    evenPullback (seed r (-1 : ℂ)) =
      constantSeries (fun n => ((alternating r n : ℚ) : ℂ)) ∧
      seed r (-1 : ℂ) ∈ evenXSpace := by
  refine ⟨?_,even_primitive_mem_evenXSpace r 0⟩
  simpa only [Nat.mul_zero,alternatingCompanion_zero,seed]
    using (evenPullback_even_primitive (K := ℂ) r 0)

theorem ordinary_kernel (hr : 2 ≤ r)
    (Q : Fin (d+1) → ℂ[X]) (hne : Q ≠ 0)
    (ho : ∀ j, (Q j).natDegree ≤ (r+1)^2/8)
    (h : applyOperator Q (seed r 1) = 0) :
    solutionSpace Q = restoredProductSpace r := by
  symm
  apply SeedIndicialBound.eq_of_le hne ho ((complex_ordinary r hr).1.forward Q h)
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  exact restoredProductSpace_finrank s

theorem alternating_kernel (hr : 2 ≤ r)
    (Q : Fin (d+1) → ℂ[X]) (hne : Q ≠ 0)
    (ho : ∀ j, (Q j).natDegree ≤ r^2/4)
    (h : applyOperator Q (seed r (-1)) = 0) :
    solutionSpace Q = restoredAlternatingProductSpace r := by
  symm
  apply SeedIndicialBound.eq_of_le hne ho ((complex_alternating r hr).1.forward Q h)
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  exact restoredAlternatingProductSpace_finrank s

theorem ordinary_complex_taylor (hr : 2 ≤ r)
    (Q : Fin (d+1) → ℂ[X]) (hne : Q ≠ 0)
    (ho : ∀ j, (Q j).natDegree ≤ (r+1)^2/8)
    (h : applyOperator Q (seed r 1) = 0) (u : ℕ → ℂ) :
    applyOperator Q (constantSeries u) = 0 ↔
      ∃ c : Fin ((r+2)/4) → ℂ,
        ∀ n, u n = ∑ j, c j * (ordinaryCompanion r j.val n : ℂ) := by
  change constantSeries u ∈ solutionSpace Q ↔ _
  rw [ordinary_kernel hr Q hne ho h]
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  exact ordinary_taylor_iff s u

theorem alternating_complex_taylor (hr : 2 ≤ r)
    (Q : Fin (d+1) → ℂ[X]) (hne : Q ≠ 0)
    (ho : ∀ j, (Q j).natDegree ≤ r^2/4)
    (h : applyOperator Q (seed r (-1)) = 0) (u : ℕ → ℂ) :
    (∃ g : LogSeries ℂ, applyOperator Q g = 0 ∧ logDerivative g = 0 ∧
      (∀ n, g (2*n+1) = 0) ∧ evenPullback g = constantSeries u) ↔
      ∃ c : Fin ((r+2)/4) → ℂ,
        ∀ n, u n = ∑ j, c j * (alternatingCompanion r j.val n : ℂ) := by
  change (∃ g : LogSeries ℂ, g ∈ solutionSpace Q ∧ logDerivative g = 0 ∧
      (∀ n, g (2*n+1) = 0) ∧ evenPullback g = constantSeries u) ↔ _
  rw [alternating_kernel hr Q hne ho h,← mem_alternatingTaylorDescent_iff]
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  exact alternating_taylor_iff s u

end
end BinomialPowerSums.SeedJetCommon


-- SOURCE: BinomialPowerSums/SeedJetOrdered.lean

/-!
# Irreducibility in polynomial Euler normal form over ordered fields

Every nonzero restored logarithmic solution has the same annihilating
Euler operators. In particular neither seed can satisfy a composition
of two nonzero operators each of order below the seed order.
-/

namespace BinomialPowerSums.SeedJetCommon

open Polynomial SeedFactorialContinuation SeedPropagation SeedJetEvaluation
  SeedScalarProductRankContinuation
noncomputable section

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

theorem ordered_transfers {s : ℕ} (hs : 0 < s) (ε : K) (hε : ε * ε = 1) :
    Transfers s ε := by
  intro d H G h hh Q hp hG
  have hz := h.stable.operatorRow_zero (Pair.grading hs ε) (Pair.normal s ε hε)
    (0,0) (Pair.detect_nonzero hs hε h hh) Q ((h.operator _ Q).trans hp)
  rw [← hG.operator,hz,map_zero]

theorem ordered_ordinary (r : ℕ) (hr : 2 ≤ r) :
    CommonEquations (seed r (1 : K)) (restoredProductSpace r) ∧
      NoFactorization (seed r (1 : K)) ((r+1)^2/8) := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  have hs : 0 < s := by omega
  have ht : Transfers s (1 : K) := ordered_transfers hs (1 : K) (by simp)
  exact ⟨ordinary_common hs ht,ordinary_noFactorization hs ht⟩

theorem ordered_alternating (r : ℕ) (hr : 2 ≤ r) :
    CommonEquations (seed r (-1 : K)) (restoredAlternatingProductSpace r) ∧
      NoFactorization (seed r (-1 : K)) (r^2/4) := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  have hs : 0 < s := by omega
  have ht : Transfers s (-1 : K) := ordered_transfers hs (-1 : K) (by simp)
  exact ⟨alternating_common hs ht,alternating_noFactorization hs ht⟩

end
end BinomialPowerSums.SeedJetCommon


-- SOURCE: BinomialPowerSums/SeedPropagationDescent.lean

/-!
# Excluding complex Euler factorizations in the original variable

Substitution of -x² for z sends an Euler monomial zʲ P(δ_z) to
(-1)ʲ x²ʲ P(δ_x/2). It respects the action on every Taylor sequence.
In particular the second factor is transported on the actual output
of the first. Neither factor vanishes, even when its shift-zero
coefficient vanishes. The argument bounds the Euler order independently
of the number of shifts.
-/

namespace BinomialPowerSums.SeedPropagation.Descent

open Polynomial Finset SeedJetCommon SeedFactorialContinuation SeedScalarTaylorContinuation
  SeedScalarCompatibilityContinuation Companions
noncomputable section

variable {K : Type*} [Field K] {d m : ℕ}

/-- The Euler polynomial acts before the shift. -/
def output (P : Fin (d+1) → K[X]) (u : ℕ → K) (n : ℕ) : K :=
  ∑ i, if i.val ≤ n then (P i).eval ((n-i.val : ℕ) : K) * u (n-i.val) else 0

theorem action_output (P : Fin (d+1) → K[X]) (u : ℕ → K) :
    applyOperator P (constantSeries u) = constantSeries (output P u) := by
  funext n
  rw [constantSeries_apply, output, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [shift]
  by_cases hi : i.val ≤ n
  · rw [if_pos hi, if_pos hi, eulerAction, constantSeries_apply, action_constant,
      coeff_zero_eq_eval_zero, eval_comp, eval_add, eval_X, eval_C, zero_add]
  · rw [if_neg hi, if_neg hi, map_zero]

def signed (u : ℕ → K) (n : ℕ) : K :=
  if n % 2 = 0 then (-1 : K)^(n/2) * u (n/2) else 0

theorem signed_even (u : ℕ → K) (n : ℕ) : signed u (2*n) = (-1 : K)^n * u n := by
  rw [signed, if_pos (by omega), show 2*n/2=n by omega]

private def twice (i : Fin (d+1)) : Fin (2*d+1) :=
  ⟨2*i.val, by have := i.isLt; omega⟩

private theorem twice_injective (d : ℕ) : Function.Injective (@twice d) := by
  intro i j h
  have he : 2*i.val=2*j.val := congrArg Fin.val h
  exact Fin.ext (by omega)

def liftRow (P : Fin (d+1) → K[X]) (k : Fin (2*d+1)) : K[X] :=
  if k.val%2=0 then C ((-1 : K)^(k.val/2)) *
    (P ⟨k.val/2, by have := k.isLt; omega⟩).comp (C (1/2)*X) else 0

private theorem liftRow_twice (P : Fin (d+1) → K[X]) (i : Fin (d+1)) :
    liftRow P (twice i) = C ((-1 : K)^i.val) * (P i).comp (C (1/2)*X) := by
  unfold liftRow
  have he : (twice i).val%2=0 := by dsimp [twice]; omega
  have hv : (twice i).val/2=i.val := by dsimp [twice]; omega
  rw [if_pos he]
  simp only [hv, Fin.eta]

theorem liftRow_bound (P : Fin (d+1) → K[X]) (hp : ∀ i, (P i).natDegree < m)
    (k : Fin (2*d+1)) : (liftRow P k).natDegree < m := by
  unfold liftRow
  split
  · apply lt_of_le_of_lt (natDegree_mul_le ..)
    rw [natDegree_C, zero_add]
    apply lt_of_le_of_lt natDegree_comp_le
    apply lt_of_le_of_lt (Nat.mul_le_mul_left _ (natDegree_mul_le ..))
    simpa using hp ⟨k.val/2, by have := k.isLt; omega⟩
  · exact (natDegree_zero.trans_le (Nat.zero_le _)).trans_lt (hp 0)

variable [CharZero K]

theorem liftRow_ne (P : Fin (d+1) → K[X]) (hp : P ≠ 0) : liftRow P ≠ 0 := by
  intro h
  apply hp
  funext i
  have he := congrFun h (twice i)
  rw [liftRow_twice, Pi.zero_apply] at he
  have hz := (mul_eq_zero.mp he).resolve_left
    (C_ne_zero.mpr (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)))
  have hh := congrArg (fun f : K[X] => f.comp (C 2*X)) hz
  have hc : (C (1/2)*X : K[X]).comp (C 2*X) = X := by
    rw [mul_comp, C_comp, X_comp, ← mul_assoc, ← map_mul]
    norm_num
  simpa only [comp_assoc, hc, comp_X, zero_comp, Pi.zero_apply] using hh

theorem liftRow_output (P : Fin (d+1) → K[X]) (u : ℕ → K) :
    output (liftRow P) (signed u) = signed (output P u) := by
  funext n
  have he : output (liftRow P) (signed u) n =
      ∑ i : Fin (d+1), if 2*i.val ≤ n then
        (C ((-1 : K)^i.val) * (P i).comp (C (1/2)*X)).eval ((n-2*i.val : ℕ) : K) *
          signed u (n-2*i.val) else 0 := by
    unfold output
    symm
    apply Fintype.sum_of_injective twice (twice_injective d)
    · intro k hk
      have ho : k.val%2 ≠ 0 := by
        intro h
        apply hk
        exact ⟨⟨k.val/2, by have := k.isLt; omega⟩, Fin.ext (by dsimp [twice]; omega)⟩
      simp [liftRow, ho]
    · intro i
      simp only [liftRow_twice]
      rfl
  rw [he]
  by_cases hn : n%2=0
  · obtain ⟨a,rfl⟩ : ∃ a, n=2*a := ⟨n/2, by omega⟩
    rw [signed_even, output, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i.val ≤ a
    · rw [if_pos (by omega), if_pos hi, ← Nat.mul_sub, signed_even, eval_mul, eval_C,
        eval_comp, eval_mul, eval_C, eval_X, Nat.cast_mul, Nat.cast_ofNat]
      have heval (t : K) : (1/2 : K)*(2*t) = t := by ring
      rw [heval]
      have hs : (-1 : K)^i.val * (-1 : K)^(a-i.val) = (-1 : K)^a := by
        rw [← pow_add, Nat.add_sub_of_le hi]
      calc
        _ = ((-1 : K)^i.val * (-1 : K)^(a-i.val)) *
            ((P i).eval ((a-i.val : ℕ) : K) * u (a-i.val)) := by ring
        _ = _ := by rw [hs]
    · rw [if_neg (by omega), if_neg hi, mul_zero]
  · rw [show signed (output P u) n=0 from if_neg hn]
    refine Finset.sum_eq_zero fun i _ => ?_
    split
    · rw [signed, if_neg (by omega), mul_zero]
    · rfl

theorem descend {u : ℕ → K} (h : NoFactorization (constantSeries (signed u)) m) :
    NoFactorization (constantSeries u) m := by
  intro e d Q P hQ hP hq hp hz
  apply h (liftRow Q) (liftRow P) (liftRow_ne Q hQ) (liftRow_ne P hP)
    (liftRow_bound Q hq) (liftRow_bound P hp)
  rw [action_output, action_output, ← map_zero constantSeries, constantSeries_injective.eq_iff] at hz
  rw [action_output, liftRow_output, action_output, liftRow_output, hz]
  have hzero : signed (0 : ℕ → K) = 0 := by funext n; simp [signed]
  rw [hzero, map_zero]

theorem signed_seed (r : ℕ) :
    constantSeries (signed (fun n => (alternating r n : K))) = seed r (-1 : K) := by
  funext n
  by_cases hn : n%2=0
  · obtain ⟨a,rfl⟩ : ∃ a, n=2*a := ⟨n/2, by omega⟩
    have h := restore_alternating_primitive (K := K) r 0 a
    simp only [Nat.mul_zero, alternatingCompanion_zero, Rat.cast_intCast] at h
    have hs : (-1 : K)^a * (-1 : K)^a = 1 := by rw [← mul_pow]; simp
    rw [constantSeries_apply, signed_even, ← smul_eq_mul, ← smul_C, ← h,
      smul_smul, hs, one_smul]
    rfl
  · obtain ⟨a,rfl⟩ : ∃ a, n=2*a+1 := ⟨n/2, by omega⟩
    rw [constantSeries_apply, signed, if_neg hn, map_zero]
    exact (even_primitive_mem_evenXSpace (K := K) r 0 a).symm

theorem ordinary_seed (r : ℕ) :
    constantSeries (fun n => (ordinary r n : K)) = seed r (1 : K) := by
  funext n
  simpa only [constantSeries_apply, seed, Nat.mul_zero, ordinaryCompanion_zero, Rat.cast_natCast]
    using (restore_ordinary_primitive (K := K) r 0 n).symm

/-- Exclusion for the original ordinary series over complex coefficients. -/
theorem complex_ordinary_series (r : ℕ) (hr : 2 ≤ r) :
    NoFactorization (constantSeries (fun n => (ordinary r n : ℂ))) ((r+1)^2/8) := by
  rw [ordinary_seed]
  exact (complex_ordinary r hr).2

/-- Exclusion for the normalized alternating series in its original variable. -/
theorem complex_alternating_series (r : ℕ) (hr : 2 ≤ r) :
    NoFactorization (constantSeries (fun n => (alternating r n : ℂ))) (r^2/4) := by
  apply descend
  rw [signed_seed]
  exact (complex_alternating r hr).2

end
end BinomialPowerSums.SeedPropagation.Descent


-- SOURCE: BinomialPowerSums/CompanionBlocksEuler.lean

/-!
# From rational differential equations to restored Euler operators

After clearing denominators the coefficient recurrence evaluates its
polynomial at the output index. In the normal form used for factorial
restoration the Euler operator acts before shifting, so each polynomial
must be translated by its shift. For the alternating sign we first
transport the coefficient recurrence through the substitution z = -x².
Both constructions respect the order bound and work simultaneously on
all Taylor inputs, including the initial rows.
-/

namespace BinomialPowerSums.SeedEulerTransfer

open Polynomial Finset DifferentialBound SeedFactorialContinuation
  SeedRestoredTaylorContinuation SeedAlternatingTaylorContinuation
  SeedBesselProductContinuation Companions
open scoped RatFunc
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {d m : ℕ}

/-- Translate each polynomial so that the Euler action precedes the shift. -/
def translate (P : Fin (d+1) → ℚ[X]) (i : Fin (d+1)) : ℚ[X] :=
  (P i).comp (X+C (i.val:ℚ))

theorem translate_ne (P : Fin (d+1) → ℚ[X]) (h : P 0 ≠ 0) :
    translate P ≠ 0 := by
  intro he
  apply h
  simpa [translate] using congrFun he 0

theorem translate_bound (P : Fin (d+1) → ℚ[X]) (h : ∀ i,(P i).natDegree ≤ m)
    (i : Fin (d+1)) : (translate P i).natDegree ≤ m :=
  natDegree_comp_le.trans ((Nat.mul_le_mul_left _ (natDegree_add_le ..)).trans
    (by simpa using h i))

def outputs (P : Fin (d+1) → ℚ[X]) (u : ℕ → ℚ) (n : ℕ) : ℚ :=
  ∑ i,if i.val ≤ n then (P i).eval (n:ℚ)*u (n-i.val) else 0

theorem translate_apply (P : Fin (d+1) → ℚ[X]) (u : ℕ → ℚ) :
    applyOperator (translate P) (constantSeries u) = constantSeries (outputs P u) := by
  funext n
  rw [constantSeries_apply,outputs,map_sum]
  unfold applyOperator
  apply Finset.sum_congr rfl
  intro i _
  rw [shift]
  by_cases hi : i.val ≤ n
  · rw [if_pos hi,if_pos hi,eulerAction,constantSeries_apply,action_constant,
      coeff_zero_eq_eval_zero,translate,eval_comp,eval_add,eval_X,eval_C,zero_add,
      eval_comp,eval_add,eval_X,eval_C,Nat.cast_sub hi,sub_add_cancel]
  · rw [if_neg hi,if_neg hi,map_zero]

theorem translate_iff (P : Fin (d+1) → ℚ[X]) (u : ℕ → ℚ) :
    EulerEquation P u ↔ applyOperator (translate P) (constantSeries u) = 0 := by
  rw [translate_apply,← map_zero constantSeries,constantSeries_injective.eq_iff]
  exact ⟨fun h => funext h,fun h n => congrFun h n⟩

/-- A fixed nonzero rational differential operator on ordinary Taylor
series has one nonzero Euler operator of no greater order. -/
theorem ordinary_of_ne (R : Fin (m+1) → RatFunc ℚ) (hR : ∃ i,R i ≠ 0) :
    ∃ (d : ℕ) (Q : Fin (d+1) → ℚ[X]), Q ≠ 0 ∧ (∀ i,(Q i).natDegree ≤ m) ∧
      (∀ u : ℕ → ℚ, RationalOperatorAnnihilates R (PowerSeries.mk u) ↔
        applyOperator Q (constantSeries u) = 0) := by
  obtain ⟨d,P,hP,hdeg,h⟩ := eulerEquation_of_rational_operator R hR
  exact ⟨d,translate P,translate_ne P hP,translate_bound P hdeg,
    fun u => (h u).trans (translate_iff P u)⟩

/-- Coefficients of a Taylor series after substituting -x². -/
def signed (u : ℕ → ℚ) (n : ℕ) : ℚ :=
  if n%2=0 then (-1:ℚ)^(n/2)*u (n/2) else 0

@[simp] theorem signed_even (u : ℕ → ℚ) (n : ℕ) :
    signed u (2*n) = (-1:ℚ)^n*u n := by
  rw [signed,if_pos (by omega),show 2*n/2=n by omega]

@[simp] theorem signed_odd (u : ℕ → ℚ) (n : ℕ) :
    signed u (2*n+1)=0 := by
  rw [signed,if_neg (by omega)]

def evenInput (u : ℕ → ℚ) : LogSeries ℚ := constantSeries (signed u)

theorem evenInput_even (u : ℕ → ℚ) (n : ℕ) :
    evenInput u (2*n) = C ((-1:ℚ)^n*u n) := by
  rw [evenInput,constantSeries_apply,signed_even]

theorem evenInput_odd (u : ℕ → ℚ) (n : ℕ) :
    evenInput u (2*n+1) = 0 := by
  rw [evenInput,constantSeries_apply,signed_odd,map_zero]

theorem evenInput_mem (u : ℕ → ℚ) : evenInput u ∈ evenXSpace :=
  evenInput_odd u

private theorem sign_sq (n : ℕ) : (-1:ℚ)^n*(-1:ℚ)^n=1 := by
  rw [← mul_pow]
  norm_num

theorem evenPullback_evenInput (u : ℕ → ℚ) : evenPullback (evenInput u)=constantSeries u := by
  funext n
  change (-1:ℚ)^n • evenInput u (2*n)=C (u n)
  rw [evenInput_even,smul_C,smul_eq_mul,← mul_assoc,sign_sq,one_mul]

theorem evenInput_eq {u : ℕ → ℚ} {f : LogSeries ℚ} (hf : f ∈ evenXSpace)
    (he : evenPullback f=constantSeries u) : evenInput u=f := by
  funext n
  rcases (show (∃ k,n=2*k) ∨ ∃ k,n=2*k+1 from by
    by_cases h : n%2=0
    · exact .inl ⟨n/2,by omega⟩
    · exact .inr ⟨n/2,by omega⟩) with ⟨k,rfl⟩|⟨k,rfl⟩
  · have hk := congrFun he k
    change (-1:ℚ)^k • f (2*k)=C (u k) at hk
    rw [evenInput_even,← smul_eq_mul ((-1:ℚ)^k) (u k),← smul_C,← hk,smul_smul,sign_sq,one_smul]
  · exact (evenInput_odd u k).trans (hf k).symm

theorem evenInput_companion (r j : ℕ) :
    evenInput (alternatingCompanion r j) = restore r (primitive r (-1:ℚ) (2*j)) :=
  evenInput_eq (even_primitive_mem_evenXSpace r j) (evenPullback_even_primitive r j)

private def twice (i : Fin (d+1)) : Fin (2*d+1) :=
  ⟨2*i.val,by have := i.isLt; omega⟩

private theorem twice_injective (d : ℕ) : Function.Injective (@twice d) := by
  intro i j h
  have he : 2*i.val=2*j.val := congrArg Fin.val h
  exact Fin.ext (by omega)

/-- Only even shifts occur under the quadratic substitution. -/
def double (P : Fin (d+1) → ℚ[X]) (k : Fin (2*d+1)) : ℚ[X] :=
  if k.val%2=0 then C ((-1:ℚ)^(k.val/2))*
    (P ⟨k.val/2,by have := k.isLt; omega⟩).comp (C (1/2)*X) else 0

private theorem double_twice (P : Fin (d+1) → ℚ[X]) (i : Fin (d+1)) :
    double P (twice i) = C ((-1:ℚ)^i.val)*(P i).comp (C (1/2)*X) := by
  unfold double
  have he : (twice i).val%2=0 := by dsimp [twice]; omega
  have hv : (twice i).val/2=i.val := by dsimp [twice]; omega
  rw [if_pos he]
  simp only [hv,Fin.eta]

private theorem double_ne (P : Fin (d+1) → ℚ[X]) (hP : P 0 ≠ 0) :
    double P 0 ≠ 0 := by
  intro h
  change double P (twice 0)=0 at h
  rw [double_twice,Fin.val_zero,pow_zero,map_one,one_mul] at h
  have hh := congrArg (fun f : ℚ[X] => f.comp (C 2*X)) h
  have hc : (C (1/2)*X : ℚ[X]).comp (C 2*X)=X := by
    rw [mul_comp,C_comp,X_comp,← mul_assoc,← map_mul]
    norm_num
  apply hP
  simpa only [comp_assoc,hc,comp_X,zero_comp] using hh

private theorem double_bound (P : Fin (d+1) → ℚ[X]) (hP : ∀ i,(P i).natDegree ≤ m)
    (k : Fin (2*d+1)) : (double P k).natDegree ≤ m := by
  unfold double
  split
  · apply (natDegree_mul_le ..).trans
    rw [natDegree_C,zero_add]
    exact natDegree_comp_le.trans ((Nat.mul_le_mul_left _ (natDegree_mul_le ..)).trans
      (by simpa using hP ⟨k.val/2,by have := k.isLt; omega⟩))
  · simp

theorem double_outputs (P : Fin (d+1) → ℚ[X]) (u : ℕ → ℚ) :
    outputs (double P) (signed u)=signed (outputs P u) := by
  funext n
  have he : outputs (double P) (signed u) n =
      ∑ i : Fin (d+1),if 2*i.val ≤ n then
        (C ((-1:ℚ)^i.val)*(P i).comp (C (1/2)*X)).eval (n:ℚ)*
          signed u (n-2*i.val) else 0 := by
    unfold outputs
    symm
    apply Fintype.sum_of_injective twice (twice_injective d)
    · intro k hk
      have ho : k.val%2 ≠ 0 := by
        intro h
        apply hk
        exact ⟨⟨k.val/2,by have := k.isLt; omega⟩, Fin.ext (by dsimp [twice]; omega)⟩
      simp [double,ho]
    · intro i
      simp only [double_twice]
      rfl
  rw [he]
  by_cases hn : n%2=0
  · obtain ⟨a,rfl⟩ : ∃ a,n=2*a := ⟨n/2,by omega⟩
    rw [signed_even,outputs,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i.val ≤ a
    · rw [if_pos (by omega),if_pos hi,← Nat.mul_sub,signed_even,eval_mul,eval_C,
        eval_comp,eval_mul,eval_C,eval_X,Nat.cast_mul,Nat.cast_ofNat]
      have heval : (1/2:ℚ)*(2*a)=(a:ℚ) := by ring
      rw [heval]
      have hs : (-1:ℚ)^i.val*(-1:ℚ)^(a-i.val)=(-1:ℚ)^a := by
        rw [← pow_add,Nat.add_sub_of_le hi]
      calc
        _ = ((-1:ℚ)^i.val*(-1:ℚ)^(a-i.val))*((P i).eval (a:ℚ)*u (a-i.val)) := by ring
        _ = _ := by rw [hs]
    · rw [if_neg (by omega),if_neg hi,mul_zero]
  · rw [show signed (outputs P u) n=0 from if_neg hn]
    apply Finset.sum_eq_zero
    intro i _
    split
    · rw [signed,if_neg (by omega),mul_zero]
    · rfl

theorem double_iff (P : Fin (d+1) → ℚ[X]) (u : ℕ → ℚ) :
    EulerEquation P u ↔ EulerEquation (double P) (signed u) := by
  change (∀ n, outputs P u n=0) ↔ ∀ n, outputs (double P) (signed u) n=0
  rw [double_outputs]
  constructor
  · intro h n
    simp [signed,h]
  · intro h n
    have hh := h (2*n)
    rw [signed_even] at hh
    exact (mul_eq_zero.mp hh).resolve_left (pow_ne_zero _ (by norm_num))

/-- The signed Taylor input is transported by -x². Its Euler degree
is unchanged because the Euler variable is merely divided by two. -/
theorem alternating_of_ne (R : Fin (m+1) → RatFunc ℚ) (hR : ∃ i,R i ≠ 0) :
    ∃ (d : ℕ) (Q : Fin (d+1) → ℚ[X]), Q ≠ 0 ∧ (∀ i,(Q i).natDegree ≤ m) ∧
      (∀ u : ℕ → ℚ, RationalOperatorAnnihilates R (PowerSeries.mk u) ↔
        applyOperator Q (evenInput u) = 0) := by
  obtain ⟨d,P,hP,hdeg,h⟩ := eulerEquation_of_rational_operator R hR
  exact ⟨2*d,translate (double P),translate_ne _ (double_ne P hP),
    translate_bound _ (double_bound P hdeg),
    fun u => (h u).trans ((double_iff P u).trans (translate_iff _ _))⟩

theorem ordinary (R : Fin (m+1) → RatFunc ℚ) (hR : R (Fin.last m) ≠ 0) :
    ∃ (d : ℕ) (Q : Fin (d+1) → ℚ[X]), Q ≠ 0 ∧ (∀ i,(Q i).natDegree ≤ m) ∧
      (∀ u : ℕ → ℚ, RationalOperatorAnnihilates R (PowerSeries.mk u) ↔
        applyOperator Q (constantSeries u) = 0) :=
  ordinary_of_ne R ⟨_,hR⟩

theorem alternating (R : Fin (m+1) → RatFunc ℚ) (hR : R (Fin.last m) ≠ 0) :
    ∃ (d : ℕ) (Q : Fin (d+1) → ℚ[X]), Q ≠ 0 ∧ (∀ i,(Q i).natDegree ≤ m) ∧
      (∀ u : ℕ → ℚ, RationalOperatorAnnihilates R (PowerSeries.mk u) ↔
        applyOperator Q (evenInput u) = 0) :=
  alternating_of_ne R ⟨_,hR⟩

end
end BinomialPowerSums.SeedEulerTransfer


-- SOURCE: BinomialPowerSums/SeedPropagationScaled.lean

/-!
# Polynomial Euler representatives of arbitrary elements of a cyclic module

Every vector in the Laurent derivative span can be scaled by a nonzero
rational function to an Euler transform of the original Taylor sequence.
We keep the *value* of the operator throughout, so this applies equally
well to rows which do not annihilate the seed.
-/

namespace BinomialPowerSums.SeedPropagation

open DifferentialBound DifferentialEquation SeedEulerTransfer HarmonicPeriods Polynomial Finset
open scoped LaurentSeries RatFunc HahnSeries PowerSeries
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

local notation "F" => RatFunc ℚ
local notation "L" => LaurentSeries ℚ

/-- Finite Euler rows without a prescribed bound on the shift. -/
def combine (u : ℕ → ℚ) : (ℕ →₀ ℚ[X]) →+ Series where
  toFun P := PowerSeries.mk fun n => ∑ i ∈ range (n+1), (P i).eval (n : ℚ) * u (n-i)
  map_zero' := by ext n; simp
  map_add' P Q := by ext n; simp [add_mul, sum_add_distrib]

theorem combine_output (u : ℕ → ℚ) (P : ℕ →₀ ℚ[X]) :
    ∃ (d : ℕ) (Q : Fin (d+1) → ℚ[X]), combine u P = PowerSeries.mk (outputs Q u) := by
  let d := P.support.sup id
  refine ⟨d, fun i => P i.val, ?_⟩
  ext n
  let h := fun j => if j ≤ n then (P j).eval (n : ℚ) * u (n-j) else 0
  simp only [combine, AddMonoidHom.coe_mk, ZeroHom.coe_mk, PowerSeries.coeff_mk, outputs]
  calc
    _ = ∑ j ∈ range (n+1), h j := by
      refine sum_congr rfl fun j hj => ?_
      exact (if_pos (mem_range_succ_iff.mp hj)).symm
    _ = ∑ j ∈ range (d+1), h j := by
      by_cases hn : n ≤ d
      · exact sum_subset (range_mono (by omega)) fun j _ hj =>
          if_neg (by simp at hj; omega)
      · symm
        apply sum_subset (range_mono (by omega))
        intro j _ hj
        have hp : P j = 0 := by
          apply Finsupp.notMem_support_iff.mp
          intro hc
          have hd : j ≤ d := Finset.le_sup (f := id) hc
          exact hj (mem_range_succ_iff.mpr hd)
        simp [h, hp]
    _ = _ := (Fin.sum_univ_eq_sum_range h _).symm

theorem combine_term (u : ℕ → ℚ) (m k : ℕ) (hk : k ≤ m) (p : ℚ[X]) :
    ∃ P, combine u P =
      PowerSeries.X^m * ((p : Series) * ((PowerSeries.derivative ℚ)^[k]) (PowerSeries.mk u)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨P, hP⟩ := hp
    obtain ⟨Q, hQ⟩ := hq
    exact ⟨P+Q, by rw [map_add, hP, hQ, Polynomial.coe_add, add_mul, mul_add]⟩
  | monomial l a =>
    let i := m-k+l
    let q := C a * (descPochhammer ℚ k).comp (X-C (i:ℚ))
    refine ⟨Finsupp.single i q, ?_⟩
    have hm (g : Series) : PowerSeries.X^m * (((monomial l a : ℚ[X]) : Series) * g) =
        PowerSeries.C a * (PowerSeries.X^(m+l) * g) := by
      rw [← C_mul_X_pow_eq_monomial, Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_pow,
        Polynomial.coe_X, pow_add]
      ring
    ext n
    rw [hm, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
    simp only [combine, AddMonoidHom.coe_mk, ZeroHom.coe_mk, PowerSeries.coeff_mk]
    by_cases hi : i ≤ n
    · rw [sum_eq_single_of_mem i (mem_range_succ_iff.mpr hi)]
      · simp only [Finsupp.single_eq_same, q, eval_mul, eval_C, eval_comp,
          eval_sub, eval_X, ← Nat.cast_sub hi, descPochhammer_eval_eq_descFactorial]
        by_cases hn : m+l ≤ n
        · rw [if_pos hn, PowerSeries.coeff_iterate_derivative, PowerSeries.coeff_mk,
            show n-i = (n-(m+l))+k by dsimp [i]; omega, Nat.add_descFactorial_eq_ascFactorial]
          ring
        · rw [if_neg hn, Nat.descFactorial_eq_zero_iff_lt.mpr (by dsimp [i]; omega)]
          simp
      · intro j _ hj
        simp [Finsupp.single_eq_of_ne hj]
    · rw [if_neg (by dsimp [i] at hi; omega), mul_zero]
      refine sum_eq_zero fun j hj => ?_
      have hji : j ≠ i := by have := mem_range.mp hj; omega
      simp [Finsupp.single_eq_of_ne hji]

theorem scaled_value (u : ℕ → ℚ) {m : ℕ} (R : Fin (m+1) → F) :
    ∃ c : F, c ≠ 0 ∧ ∃ (d : ℕ) (Q : Fin (d+1) → ℚ[X]),
      (HahnSeries.ofPowerSeries ℤ ℚ) (PowerSeries.mk (outputs Q u)) =
        c • ∑ i, R i • laurentJet (PowerSeries.mk u) i.val := by
  obtain ⟨D,P,hD,hP,_⟩ := exists_polynomial_operator R
  choose T hT using fun i : Fin (m+1) => combine_term u m i.val (by omega) (P i)
  obtain ⟨d,Q,hQ⟩ := combine_output u (∑ i, T i)
  let φ := algebraMap ℚ[X] F
  let ψ := algebraMap F L
  refine ⟨φ (X^m * D), (map_ne_zero_iff _ (RatFunc.algebraMap_injective ℚ)).mpr
    (mul_ne_zero (pow_ne_zero _ X_ne_zero) hD), d, Q, ?_⟩
  have hp (p : ℚ[X]) : HahnSeries.ofPowerSeries ℤ ℚ (p : Series) = ψ (φ p) :=
    RatFunc.coe_coe p
  rw [← hQ, map_sum, map_sum]
  have hs (z : F) (v : L) : z • v = ψ z * v := Algebra.smul_def z v
  simp only [hs, Finset.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [hT, ← Polynomial.coe_X, ← Polynomial.coe_pow, map_mul, map_mul, hp, hp]
  simp only [φ, ψ, hP, map_mul, mul_assoc]
  rfl

/-- The scaling does not require the vector to be a Taylor series before
the polynomial denominators and the derivative poles are removed. -/
theorem scaled_vector {m : ℕ} {u : ℕ → ℚ}
    (hm : IsLeast {k | HasRationalOrderAtMost k (PowerSeries.mk u)} m)
    (x : (formalJetMap (PowerSeries.mk u)).range) :
    ∃ c : F, c ≠ 0 ∧ ∃ (d : ℕ) (Q : Fin (d+1) → ℚ[X]),
      (HahnSeries.ofPowerSeries ℤ ℚ) (PowerSeries.mk (outputs Q u)) = c • x.val := by
  have hx := (span_jets_eq_range_of_least hm).ge x.prop
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp hx
  let R : Fin (m+1) → F := Fin.snoc (α := fun _ => F) a 0
  have he : ∑ i, R i • laurentJet (PowerSeries.mk u) i.val = x.val := by
    rw [Fin.sum_univ_castSucc]
    have hz (v : L) : (0 : F) • v = 0 := by
      rw [Algebra.smul_def, map_zero, zero_mul]
    simpa only [R, Fin.snoc_castSucc, Fin.snoc_last, hz, add_zero, Fin.val_castSucc] using ha
  simpa only [he] using scaled_value u R

end
end BinomialPowerSums.SeedPropagation


-- SOURCE: BinomialPowerSums/SeedPropagationSimple.lean

/-!
# Simplicity of the Laurent derivative span from two-way propagation

Any nonzero vector of a proper differential submodule scales to a
nonzero polynomial Euler transform. This transform has differential order
at most the dimension of the submodule. A common space of logarithmic
solutions of full rank excludes such an order drop.
-/

namespace BinomialPowerSums.SeedPropagation

open PeriodSubquotient RelativePeriodAlgebra DifferentialBound DifferentialEquation
  HarmonicPeriods CentralBinomialGeometry SeedEulerTransfer SeedFactorialContinuation
  SeedRestoredTaylorContinuation SeedAlternatingTaylorContinuation
open scoped LaurentSeries RatFunc HahnSeries PowerSeries
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] rationalParameter

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000

local notation "F" => RatFunc ℚ
local notation "L" => LaurentSeries ℚ

theorem dependent_order {g : Series} {k : ℕ}
    (h : ¬ LinearIndependent F (fun j : Fin (k+1) => laurentJet g j.val)) :
    HasRationalOrderAtMost k g := by
  obtain ⟨R, hR, i, hi⟩ := Fintype.not_linearIndependent_iff.mp h
  exact ⟨R, ⟨i, hi⟩, hR⟩

theorem short_stable {V : Type*} [AddCommGroup V] [Module F V] (D : Connection F V)
    {m : ℕ} (hdim : Module.finrank F V = m) (hm0 : 0 < m)
    (h : ∀ S : Submodule F V, D.Stable S → ∀ [FiniteDimensional F S],
      Module.finrank F S < m → ∀ x ∈ S, x = 0) : D.Simple := by
  have hpos := hm0.trans_eq hdim.symm
  have := Module.finite_of_finrank_pos hpos
  refine ⟨Module.nontrivial_of_finrank_pos hpos, fun S hS => ?_⟩
  by_cases ht : S = ⊤
  · exact Or.inr ht
  have hk : Module.finrank F S < m := (Submodule.finrank_lt ht).trans_eq hdim
  exact Or.inl (eq_bot_iff.mpr fun x hx => by rw [Submodule.mem_bot]; exact h S hS hk x hx)

theorem order_in_stable {f : Series} {S : Submodule F (formalJetMap f).range}
    (hS : (formalDerivativeConnection f).Stable S) [FiniteDimensional F S]
    (y : (formalJetMap f).range) (hy : y ∈ S) (g : Series)
    (he : HahnSeries.ofPowerSeries ℤ ℚ g = y.val) :
    HasRationalOrderAtMost (Module.finrank F S) g := by
  let k := Module.finrank F S
  let D := formalDerivativeConnection f
  have hs (n : ℕ) : (D.deriv^[n]) y ∈ S :=
    Set.MapsTo.iterate (s := (S : Set _)) (fun v hv => hS v hv) n hy
  let v (i : Fin (k+1)) : S := ⟨_, hs i.val⟩
  have hdep : ¬ LinearIndependent F v := by
    intro h
    have hh := h.fintype_card_le_finrank
    rw [Fintype.card_fin] at hh
    exact Nat.not_succ_le_self k hh
  let π : S →ₗ[F] L := (formalJetMap f).range.subtype.comp S.subtype
  have hv (j : Fin (k+1)) : π (v j) = laurentJet g j.val := by
    have ht (n : ℕ) : ((D.deriv^[n]) y).val = (expansionConnection.deriv^[n]) y.val := by
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
        rfl
    change ((D.deriv^[j.val]) y).val = _
    rw [ht, ← he, expansionConnection_iterate_ofPowerSeries]
    rfl
  apply dependent_order
  intro hh
  exact hdep (LinearIndependent.of_comp π (by rw [show π ∘ v =
    (fun j : Fin (k+1) => laurentJet g j.val) from funext hv]; exact hh))

theorem simple_of_outputs {u : ℕ → ℚ} {m : ℕ}
    (hm : IsLeast {k | HasRationalOrderAtMost k (PowerSeries.mk u)} m)
    (hm0 : 0 < m)
    (hout : ∀ {d : ℕ} (P : Fin (d+1) → Polynomial ℚ) {k : ℕ}, k < m →
      HasRationalOrderAtMost k (PowerSeries.mk (outputs P u)) → outputs P u = 0) :
    (formalDerivativeConnection (PowerSeries.mk u)).Simple := by
  have hdim := finrank_formalJetMap_range_of_least hm
  apply short_stable _ hdim hm0
  intro S hS hfin hk x hx
  obtain ⟨c, hc, d, P, hp⟩ := scaled_vector hm x
  have hq := hout P hk (order_in_stable hS (c • x) (S.smul_mem c hx) _ hp)
  have hz : PowerSeries.mk (outputs P u) = 0 := by
    ext n
    simp [hq]
  rw [hz, map_zero] at hp
  exact (smul_eq_zero.mp (show c • x = 0 from Subtype.ext hp.symm)).resolve_left hc

variable {W : Submodule ℚ (LogSeries ℚ)} {u : ℕ → ℚ} {m : ℕ}

theorem ordinary_simple_of_common (h : CommonEquations (constantSeries u) W)
    (hr : Module.finrank ℚ W = m)
    (hm : IsLeast {k | HasRationalOrderAtMost k (PowerSeries.mk u)} m)
    (hm0 : 0 < m) : (formalDerivativeConnection (PowerSeries.mk u)).Simple := by
  apply simple_of_outputs hm hm0
  rintro d P k hk ⟨R, hn, he⟩
  obtain ⟨e, Q, hQ, hd, ht⟩ := ordinary_of_ne R hn
  have hs := (ht _).mp he
  rw [← translate_apply] at hs
  have hz := h.factor (hk.trans_eq hr.symm) Q hQ hd (translate P) hs
  rw [translate_apply, ← map_zero constantSeries, constantSeries_injective.eq_iff] at hz
  exact hz

theorem alternating_simple_of_common (h : CommonEquations (evenInput u) W)
    (hr : Module.finrank ℚ W = m)
    (hm : IsLeast {k | HasRationalOrderAtMost k (PowerSeries.mk u)} m)
    (hm0 : 0 < m) : (formalDerivativeConnection (PowerSeries.mk u)).Simple := by
  apply simple_of_outputs hm hm0
  rintro d P k hk ⟨R, hn, he⟩
  obtain ⟨e, Q, hQ, hd, ht⟩ := alternating_of_ne R hn
  have hs := (ht _).mp he
  have hp : applyOperator (translate (double P)) (evenInput u) = evenInput (outputs P u) := by
    rw [evenInput, translate_apply, double_outputs]
    rfl
  rw [← hp] at hs
  have hz := h.factor (hk.trans_eq hr.symm) Q hQ hd (translate (double P)) hs
  rw [hp] at hz
  have hz' := congrArg evenPullback hz
  rw [evenPullback_evenInput, map_zero, ← map_zero constantSeries, constantSeries_injective.eq_iff] at hz'
  exact hz'

/-- A horizontal linear equivalence transports simplicity without
changing the coefficient field. -/
theorem simple_of_equiv {V W : Type*} [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] {D : Connection F V} {E : Connection F W}
    (e : V ≃ₗ[F] W) (he : D.Horizontal E e.toLinearMap) (h : E.Simple) : D.Simple := by
  have := h.1
  refine ⟨e.surjective.nontrivial, ?_⟩
  intro S hS
  have ht : E.Stable (S.map e.toLinearMap) := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨_, hS x hx, he x⟩
  rcases h.2 _ ht with hb | ht'
  · left
    apply eq_bot_iff.mpr
    intro x hx
    have h0 : e.toLinearMap x ∈ S.map e.toLinearMap := ⟨x,hx,rfl⟩
    rw [hb, Submodule.mem_bot] at h0
    rw [Submodule.mem_bot]
    exact e.injective (h0.trans (map_zero e).symm)
  · right
    apply top_unique
    intro x _
    have hx : e.toLinearMap x ∈ S.map e.toLinearMap := ht' ▸ Submodule.mem_top
    obtain ⟨y, hy, hxy⟩ := hx
    exact e.injective hxy ▸ hy

theorem minimal_operator_simple {f : Series}
    (hm : IsLeast {k | HasRationalOrderAtMost k f} m)
    (hs : (formalDerivativeConnection f).Simple)
    {R : Fin (m+1) → F} (hR : RationalOperatorAnnihilates R f) (hl : R (Fin.last m) ≠ 0) :
    (scalarOperatorConnection (differentialCoefficients R)).Simple :=
  simple_of_equiv (minimalOperatorEquiv hm hR hl) (minimalOperatorEquiv_horizontal hm hR hl) hs

end
end BinomialPowerSums.SeedPropagation


-- SOURCE: BinomialPowerSums/SeedSharpOrders.lean

/-!
# Sharp scalar differential orders at all exponents

Every nontrivial rational equation yields a nonzero Euler operator whose
formal logarithmic kernel contains the corresponding restored product
space. The indicial bound and the previously proved tensor dimensions
give the matching lower bound, including after quadratic pullback.
-/

namespace BinomialPowerSums.SeedSharp

open Polynomial Companions TensorChains SeedFactorialContinuation SeedBesselBasisContinuation
  SeedBesselProductContinuation SeedBesselTensorContinuation SeedBesselCompanionContinuation
  SeedOrdinaryProductRankContinuation SeedAlternatingProductRankContinuation
  SeedRestoredTaylorContinuation SeedAlternatingTaylorContinuation SeedIndicialBound
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
open DifferentialBound DifferentialEquation
open scoped LaurentSeries RatFunc
attribute [local instance 2000] Ring.toIntAlgebra


abbrev primary (r : ℕ) := PowerSeries.mk fun n => (ordinary r n : ℚ)
abbrev signedPrimary (r : ℕ) := PowerSeries.mk fun n => (alternating r n : ℚ)

theorem ordinary_input (r : ℕ) :
    constantSeries (fun n => (ordinary r n : ℚ)) =
      restore r (primitive r (1 : ℚ) 0) := by
  funext n
  change C (ordinary r n : ℚ) = _
  simpa only [Nat.mul_zero,ordinaryCompanion_zero] using (restore_ordinary_primitive r 0 n).symm

theorem alternating_input (r : ℕ) :
    SeedEulerTransfer.evenInput (fun n => (alternating r n : ℚ)) =
      restore r (primitive r (-1 : ℚ) 0) := by
  rw [← show alternatingCompanion r 0 = (fun n => (alternating r n : ℚ)) from
    funext (alternatingCompanion_zero r)]
  exact SeedEulerTransfer.evenInput_companion r 0

variable {s m : ℕ}

theorem ordinary_transfer (hs : 0 < s)
    (R : Fin (m+1) → RatFunc ℚ) (hne : ∃ i, R i ≠ 0)
    (hann : RationalOperatorAnnihilates R (primary (s+1))) :
    ∃ (d : ℕ) (Q : Fin (d+1) → ℚ[X]), Q ≠ 0 ∧ (∀ i, (Q i).natDegree ≤ m) ∧
      restoredProductSpace (s+1) ≤ solutionSpace Q ∧
      ∀ u : ℕ → ℚ, RationalOperatorAnnihilates R (PowerSeries.mk u) ↔
        constantSeries u ∈ solutionSpace Q := by
  obtain ⟨d,Q,hQ,hdeg,ht⟩ := SeedEulerTransfer.ordinary_of_ne R hne
  refine ⟨d,Q,hQ,hdeg,ordinary_inclusion hs Q ?_,ht⟩
  rw [← ordinary_input]
  exact (ht _).mp hann

theorem alternating_transfer (hs : 0 < s)
    (R : Fin (m+1) → RatFunc ℚ) (hne : ∃ i, R i ≠ 0)
    (hann : RationalOperatorAnnihilates R (signedPrimary (s+1))) :
    ∃ (d : ℕ) (Q : Fin (d+1) → ℚ[X]), Q ≠ 0 ∧ (∀ i, (Q i).natDegree ≤ m) ∧
      restoredAlternatingProductSpace (s+1) ≤ solutionSpace Q ∧
      ∀ u : ℕ → ℚ, RationalOperatorAnnihilates R (PowerSeries.mk u) ↔
        SeedEulerTransfer.evenInput u ∈ solutionSpace Q := by
  obtain ⟨d,Q,hQ,hdeg,ht⟩ := SeedEulerTransfer.alternating_of_ne R hne
  refine ⟨d,Q,hQ,hdeg,alternating_inclusion hs Q ?_,ht⟩
  rw [← alternating_input]
  exact (ht _).mp hann

/-- Exact ordinary differential order over the rational function field. -/
theorem ordinary_least (r : ℕ) (hr : 2 ≤ r) :
    IsLeast {m | HasRationalOrderAtMost m (primary r)} ((r+1)^2/8) := by
  refine ⟨ordinary_order_upper r hr,?_⟩
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  rintro m ⟨R,hne,hann⟩
  obtain ⟨d,Q,hQ,hdeg,hsub,_⟩ := ordinary_transfer (s := s) (by omega) R hne hann
  obtain ⟨hfd,hb⟩ := dimension_bound hQ hdeg
  exact (restoredProductSpace_finrank s).symm.le.trans ((Submodule.finrank_mono hsub).trans hb)

/-- Exact normalized alternating differential order over the rational function field. -/
theorem alternating_least (r : ℕ) (hr : 2 ≤ r) :
    IsLeast {m | HasRationalOrderAtMost m (signedPrimary r)} (r^2/4) := by
  refine ⟨alternating_order_upper r hr,?_⟩
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  rintro m ⟨R,hne,hann⟩
  obtain ⟨d,Q,hQ,hdeg,hsub,_⟩ := alternating_transfer (s := s) (by omega) R hne hann
  obtain ⟨hfd,hb⟩ := dimension_bound hQ hdeg
  exact (restoredAlternatingProductSpace_finrank s).symm.le.trans
    ((Submodule.finrank_mono hsub).trans hb)

theorem ordinary_least_complex (r : ℕ) (hr : 2 ≤ r) :
    IsLeast {m | HasComplexOrderAtMost m (primary r)} ((r+1)^2/8) :=
  (least_complex_order_iff _ _).mpr (ordinary_least r hr)

theorem alternating_least_complex (r : ℕ) (hr : 2 ≤ r) :
    IsLeast {m | HasComplexOrderAtMost m (signedPrimary r)} (r^2/4) :=
  (least_complex_order_iff _ _).mpr (alternating_least r hr)

end
end BinomialPowerSums.SeedSharp


-- SOURCE: BinomialPowerSums/SeedPropagationSeeds.lean

/-!
# Simplicity of every rational seed differential module

For both signs and every exponent at least two the actual Laurent
derivative module and the quotient by any minimal differential equation
are simple over the original rational function field. The alternating
statement concerns the normalized seed, before quadratic substitution.
-/

namespace BinomialPowerSums.SeedPropagation

open SeedSharp SeedEulerTransfer SeedOrdinaryProductRankContinuation
  SeedAlternatingProductRankContinuation SeedRestoredTaylorContinuation
  HarmonicPeriods DifferentialBound DifferentialEquation RelativePeriodAlgebra

open scoped LaurentSeries RatFunc PowerSeries
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] rationalParameter
noncomputable section
set_option backward.isDefEq.respectTransparency false

theorem ordinary_common (r : ℕ) (hr : 2 ≤ r) :
    CommonEquations (constantSeries (fun n => (ordinary r n : ℚ))) (restoredProductSpace r) := by
  rw [ordinary_input]
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  exact ⟨fun P => ordinary_inclusion (by omega : 0 < s) P, fun P => ordinary_reverse hr P⟩

theorem alternating_common (r : ℕ) (hr : 2 ≤ r) :
    CommonEquations (evenInput (fun n => (alternating r n : ℚ)))
      (restoredAlternatingProductSpace r) := by
  rw [alternating_input]
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  exact ⟨fun P => alternating_inclusion (by omega : 0 < s) P, fun P => alternating_reverse hr P⟩

/-- The actual ordinary Laurent derivative module is simple over ℚ(z). -/
theorem ordinary_simple (r : ℕ) (hr : 2 ≤ r) :
    (formalDerivativeConnection (primary r)).Simple := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  apply ordinary_simple_of_common (ordinary_common (s+1) hr)
    (restoredProductSpace_finrank s) (ordinary_least (s+1) hr)
  exact Nat.div_pos (by nlinarith) (by decide)

/-- The normalized alternating Laurent derivative module is simple over ℚ(z). -/
theorem alternating_simple (r : ℕ) (hr : 2 ≤ r) :
    (formalDerivativeConnection (signedPrimary r)).Simple := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  apply alternating_simple_of_common (alternating_common (s+1) hr)
    (restoredAlternatingProductSpace_finrank s) (alternating_least (s+1) hr)
  exact Nat.div_pos (by nlinarith) (by decide)

theorem ordinary_quotient_simple (r : ℕ) (hr : 2 ≤ r)
    (R : Fin ((r+1)^2/8+1) → RatFunc ℚ) (hR : RationalOperatorAnnihilates R (primary r))
    (hl : R (Fin.last _) ≠ 0) :
    (scalarOperatorConnection (differentialCoefficients R)).Simple :=
  minimal_operator_simple (ordinary_least r hr) (ordinary_simple r hr) hR hl

theorem alternating_quotient_simple (r : ℕ) (hr : 2 ≤ r)
    (R : Fin (r^2/4+1) → RatFunc ℚ) (hR : RationalOperatorAnnihilates R (signedPrimary r))
    (hl : R (Fin.last _) ≠ 0) :
    (scalarOperatorConnection (differentialCoefficients R)).Simple :=
  minimal_operator_simple (alternating_least r hr) (alternating_simple r hr) hR hl

end
end BinomialPowerSums.SeedPropagation


-- SOURCE: BinomialPowerSums/SeedSharpTaylor.lean

/-!
# The canonical homogeneous-solution criterion for every exponent

The indicial bound is attained by the restored products, so the earlier
log-free classifications apply to all rational Taylor solutions.
-/

namespace BinomialPowerSums.SeedSharp

open Polynomial Companions TensorChains SeedFactorialContinuation SeedBesselBasisContinuation
  SeedBesselProductContinuation SeedBesselTensorContinuation SeedBesselCompanionContinuation
  SeedOrdinaryProductRankContinuation SeedAlternatingProductRankContinuation
  SeedRestoredTaylorContinuation SeedAlternatingTaylorContinuation SeedIndicialBound
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
open DifferentialBound DifferentialEquation
open scoped LaurentSeries RatFunc
attribute [local instance 2000] Ring.toIntAlgebra


variable {s m : ℕ}

theorem ordinary_formal_solutions (hs : 0 < s)
    (R : Fin (m+1) → RatFunc ℚ) (hne : ∃ i, R i ≠ 0)
    (hann : RationalOperatorAnnihilates R (primary (s+1)))
    (hm : m = (s+2)^2/8) (u : ℕ → ℚ) :
    RationalOperatorAnnihilates R (PowerSeries.mk u) ↔
      ∃ c : Fin ((s+3)/4) → ℚ,
        ∀ n, u n = ∑ j, c j * ordinaryCompanion (s+1) j.val n := by
  obtain ⟨d,Q,hQ,hdeg,hsub,ht⟩ := ordinary_transfer hs R hne hann
  have he := SeedIndicialBound.eq_of_le hQ hdeg hsub
    ((restoredProductSpace_finrank s).trans hm.symm)
  rw [ht,← he,ordinary_taylor_iff]

theorem signed_input_criterion (r : ℕ) (u : ℕ → ℚ) :
    SeedEulerTransfer.evenInput u ∈ restoredAlternatingProductSpace r ↔
      constantSeries u ∈ alternatingTaylorDescent r := by
  rw [mem_alternatingTaylorDescent_iff]
  constructor
  · intro hu
    exact ⟨_,hu,logDerivative_constantSeries _,SeedEulerTransfer.evenInput_odd u,
      SeedEulerTransfer.evenPullback_evenInput u⟩
  · rintro ⟨f,hf,_,he,hg⟩
    rw [SeedEulerTransfer.evenInput_eq he hg]
    exact hf

theorem alternating_formal_solutions (hs : 0 < s)
    (R : Fin (m+1) → RatFunc ℚ) (hne : ∃ i, R i ≠ 0)
    (hann : RationalOperatorAnnihilates R (signedPrimary (s+1)))
    (hm : m = (s+1)^2/4) (u : ℕ → ℚ) :
    RationalOperatorAnnihilates R (PowerSeries.mk u) ↔
      ∃ c : Fin ((s+3)/4) → ℚ,
        ∀ n, u n = ∑ j, c j * alternatingCompanion (s+1) j.val n := by
  obtain ⟨d,Q,hQ,hdeg,hsub,ht⟩ := alternating_transfer hs R hne hann
  have he := SeedIndicialBound.eq_of_le hQ hdeg hsub
    ((restoredAlternatingProductSpace_finrank s).trans hm.symm)
  rw [ht,← he,signed_input_criterion,alternating_taylor_iff]

theorem pad_iff {b k q : ℕ} (hk : k = b+1) (hq : k ≤ q)
    (A : ℕ → ℕ → ℚ) (u : ℕ → ℚ) :
    (∃ c : Fin k → ℚ, ∀ n, u n = ∑ j, c j * A j.val n) ↔
      ∃ c : Fin q → ℚ, (∀ j, c j ≠ 0 → j.val ≤ b) ∧
        ∀ n, u n = ∑ j, c j * A j.val n := by
  let e : Fin k → Fin q := Fin.castLE hq
  have hi : Function.Injective e := fun _ _ h =>
    Fin.ext (congrArg (fun x : Fin q => x.val) h)
  have hj (j : Fin q) (h : j ∉ Set.range e) : ¬j.val < k := by
    intro hlt
    exact h ⟨⟨j.val,hlt⟩,rfl⟩
  constructor
  · rintro ⟨c,hc⟩
    let a (j : Fin q) := if h : j.val < k then c ⟨j.val,h⟩ else 0
    refine ⟨a,?_,?_⟩
    · intro j hne
      by_contra h
      exact hne (dif_neg (by omega))
    · intro n
      rw [hc]
      apply Fintype.sum_of_injective e hi
      · intro j hj'
        simp [a,hj j hj']
      · intro i
        simp [a,e]
  · rintro ⟨c,hc,hu⟩
    refine ⟨fun i => c (e i),fun n => ?_⟩
    rw [hu]
    symm
    apply Fintype.sum_of_injective e hi
    · intro j h
      have hz : c j = 0 := by
        by_contra hne
        exact hj j h (by have := hc j hne; omega)
      rw [hz,zero_mul]
    · intro i
      rfl

/-- The full seed-span hypothesis for every minimal ordinary equation. -/
theorem ordinary_seedSolutionSpan {r : ℕ} (hr : 2 ≤ r)
    (R : Fin (m+1) → RatFunc ℚ) (hne : ∃ i, R i ≠ 0)
    (hann : RationalOperatorAnnihilates R (primary r))
    (hm : m = (r+1)^2/8) :
    SeedSolutionSpan (fun j : Fin ((r+1)/2) => ordinaryCompanion r j.val)
      R ((r-2)/4) := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  intro u
  rw [ordinary_formal_solutions (s := s) (by omega) R hne hann hm]
  exact pad_iff (by omega) (by omega) (ordinaryCompanion (s+1)) u

/-- The full seed-span hypothesis for every minimal alternating equation. -/
theorem alternating_seedSolutionSpan {r : ℕ} (hr : 2 ≤ r)
    (R : Fin (m+1) → RatFunc ℚ) (hne : ∃ i, R i ≠ 0)
    (hann : RationalOperatorAnnihilates R (signedPrimary r))
    (hm : m = r^2/4) :
    SeedSolutionSpan (fun j : Fin (r/2) => alternatingCompanion r j.val)
      R ((r-2)/4) := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  intro u
  rw [alternating_formal_solutions (s := s) (by omega) R hne hann hm]
  exact pad_iff (by omega) (by omega) (alternatingCompanion (s+1)) u

end
end BinomialPowerSums.SeedSharp


-- SOURCE: BinomialPowerSums/SeedSharpRepresentatives.lean

/-!
# Exact orders for every rational representative

A single least recurrence with complex rational-function coefficients
may be chosen arbitrarily. The exact expansion records the polynomial
of finite changes, including all exceptional indices. The order jump is
determined by this polynomial and the last nonzero companion coefficient.
-/

namespace BinomialPowerSums.SeedSharp

open DifferentialBound DifferentialEquation Polynomial Companions FactorCriterion Filter
open scoped LaurentSeries RatFunc Classical
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

def Canonical {q : ℕ} (p : (Fin q → ℚ) × ℚ[X]) (b : ℕ) : Prop :=
  p.2 = 0 ∧ ∀ j, p.1 j ≠ 0 → j.val ≤ b

theorem canonical_iff {q : ℕ} {p : (Fin q → ℚ) × ℚ[X]} {J : Fin q}
    (hJ : p.1 J ≠ 0) (hm : ∀ j, p.1 j ≠ 0 → j.val ≤ J.val) (b : ℕ) :
    Canonical p b ↔ p.2 = 0 ∧ J.val ≤ b :=
  ⟨fun h => ⟨h.1,h.2 J hJ⟩,fun h => ⟨h.1,fun j hj => (hm j hj).trans h.2⟩⟩

theorem output_criterion {q m b : ℕ} {A : Fin q → ℕ → ℚ} {u : ℕ → ℚ}
    {f : Series} {L : Fin (m+1) → RatFunc ℚ} {z : RatFunc ℚ}
    (h : InhomogeneousFormula f (PowerSeries.mk u) m L z)
    (hs : SeedSolutionSpan A L b) (hu : ∃! p, ExactExpansion A u p)
    {p : (Fin q → ℚ) × ℚ[X]} (hp : ExactExpansion A u p) :
    z = 0 ↔ Canonical p b := by
  constructor
  · intro hz
    obtain ⟨c,hc,he⟩ := (hs u).mp (h.homogeneous hz).2
    have hpc : p = (c,0) := hu.unique hp (by intro n; simpa using he n)
    rw [hpc]
    exact ⟨rfl,hc⟩
  · rintro ⟨h0,hb⟩
    have he : operatorValue L (PowerSeries.mk u) = 0 := by
      apply (hs u).mpr
      exact ⟨p.1,hb,fun n => by simpa [h0] using hp n⟩
    exact (map_eq_zero_iff _ (algebraMap (RatFunc ℚ) (LaurentSeries ℚ)).injective).mp
      (h.residual.symm.trans he)

/-- Includes existence and uniqueness of the complete expansion.
The same seed operator gives the rational output on the representative. -/
def RepresentativeResult {q : ℕ} (A : Fin q → ℕ → ℚ) (u : ℕ → ℚ)
    (f : Series) (m b : ℕ) : Prop :=
  (∃! p, ExactExpansion A u p) ∧
  ∃ (L : Fin (m+1) → RatFunc ℚ) (z : RatFunc ℚ),
    InhomogeneousFormula f (PowerSeries.mk u) m L z ∧
    ∀ p, ExactExpansion A u p →
      (z = 0 ↔ Canonical p b) ∧
      IsLeast {k | HasRationalOrderAtMost k (PowerSeries.mk u)}
        (if Canonical p b then m else m+1) ∧
      IsLeast {k | HasComplexOrderAtMost k (PowerSeries.mk u)}
        (if Canonical p b then m else m+1)

theorem representative_result {q m b : ℕ} {A : Fin q → ℕ → ℚ} {u : ℕ → ℚ}
    {f : Series} {L : Fin (m+1) → RatFunc ℚ} {z : RatFunc ℚ}
    (h : InhomogeneousFormula f (PowerSeries.mk u) m L z)
    (hs : SeedSolutionSpan A L b) (hu : ∃! p, ExactExpansion A u p) :
    RepresentativeResult A u f m b := by
  refine ⟨hu,L,z,h,?_⟩
  intro p hp
  have iff0 := output_criterion h hs hu hp
  refine ⟨iff0,?_⟩
  rw [least_complex_order_iff,and_self]
  split_ifs with hc
  · exact (h.homogeneous (iff0.mpr hc)).1
  · exact (h.inhomogeneous (mt iff0.mp hc)).1

/-- The ordinary order dichotomy for every nonzero rational recurrence germ. -/
theorem ordinary_representative {r d : ℕ} (hr : 2 ≤ r)
    (Q : Fin (d+1) → RatFunc ℂ) (hl : Q (Fin.last d) ≠ 0)
    (hm : HasLeastRecurrenceOrder (fun n => (ordinary r n : ℂ)) d)
    (hf : Ann Q (fun n => (ordinary r n : ℂ)))
    (u : ℕ → ℚ) (hu : Ann Q (fun n => (u n : ℂ))) (hn : ¬∀ᶠ n in atTop, u n = 0) :
    RepresentativeResult (fun j : Fin ((r+1)/2) => ordinaryCompanion r j.val)
      u (primary r) ((r+1)^2/8) ((r-2)/4) := by
  obtain ⟨m,L,z,h⟩ := ordinary_inhomogeneous_formula hr Q hl hm hf u hu hn
  have he := h.seedOrder.unique (ordinary_least r hr)
  have hs := ordinary_seedSolutionSpan hr L
    ⟨_,h.seedMonic.trans_ne one_ne_zero⟩ h.seedEquation he
  rw [← he]
  exact representative_result h hs (ordinary_exactExpansion hr Q hl hm hf u hu)

/-- The alternating order dichotomy for every nonzero rational recurrence germ. -/
theorem alternating_representative {r d : ℕ} (hr : 2 ≤ r)
    (Q : Fin (d+1) → RatFunc ℂ) (hl : Q (Fin.last d) ≠ 0)
    (hm : HasLeastRecurrenceOrder (fun n => (alternating r n : ℂ)) d)
    (hf : Ann Q (fun n => (alternating r n : ℂ)))
    (u : ℕ → ℚ) (hu : Ann Q (fun n => (u n : ℂ))) (hn : ¬∀ᶠ n in atTop, u n = 0) :
    RepresentativeResult (fun j : Fin (r/2) => alternatingCompanion r j.val)
      u (signedPrimary r) (r^2/4) ((r-2)/4) := by
  obtain ⟨m,L,z,h⟩ := alternating_inhomogeneous_formula hr Q hl hm hf u hu hn
  have he := h.seedOrder.unique (alternating_least r hr)
  have hs := alternating_seedSolutionSpan hr L
    ⟨_,h.seedMonic.trans_ne one_ne_zero⟩ h.seedEquation he
  rw [← he]
  exact representative_result h hs (alternating_exactExpansion hr Q hl hm hf u hu)

end
end BinomialPowerSums.SeedSharp
