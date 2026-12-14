module

public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.RingTheory.Polynomial.DegreeLT
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Tactic

/-! # Factorial restoration for formal logarithmic series

The factorial restoration transform acts on the coefficient of `x^n` by
`((∂_L + 1) ⋯ (∂_L + n))^r`. These operators are injective on polynomials
in the logarithm. This file proves the polynomial identities underlying
the intertwining formula used in the seed differential-order argument.
-/

@[expose] public section

namespace BinomialPowerSums.SeedFactorialContinuation

open Polynomial Finset
noncomputable section

variable {K : Type*} [Field K]

/-- The shifted falling-factorial polynomial. -/
def falling (a : K) (d : ℕ) : K[X] :=
  (descPochhammer K d).comp (X + C a)

/-- The coefficient multiplier for factorial restoration. -/
def factorialPolynomial (n : ℕ) : K[X] := falling (n : K) n

theorem falling_split (a : K) (i m : ℕ) :
    falling a (i + m) = falling a i * falling (a - (i : K)) m := by
  have hs : ((X : K[X]) - (i : K[X])).comp (X + C a) =
      X + C (a - (i : K)) := by
    simp only [sub_comp, X_comp, natCast_comp, map_sub, map_natCast]
    ring
  unfold falling
  rw [← descPochhammer_mul, mul_comp, comp_assoc, hs]

theorem falling_succ (a : K) (d : ℕ) :
    falling a (d + 1) = falling a d * (X + C (a - (d : K))) := by
  rw [falling_split]
  simp only [falling, descPochhammer_one, X_comp]

theorem falling_eval_zero (a : K) (d : ℕ) :
    (falling a d).eval 0 = ∏ j ∈ Finset.range d, (a - (j : K)) := by
  simp only [falling, eval_comp, eval_add, eval_X, eval_C, zero_add,
    descPochhammer_eval_eq_prod_range]

theorem falling_eval_zero_ne_zero (a : K) (d : ℕ)
    (ha : ∀ j, j < d → a ≠ (j : K)) : (falling a d).eval 0 ≠ 0 := by
  rw [falling_eval_zero]
  apply Finset.prod_ne_zero_iff.mpr
  intro j hj
  exact sub_ne_zero.mpr (ha j (Finset.mem_range.mp hj))

theorem factorialPolynomial_split (n i : ℕ) :
    factorialPolynomial (K := K) (n + i) =
      falling ((n + i : ℕ) : K) i * factorialPolynomial n := by
  have hs : ((n + i : ℕ) : K) - (i : K) = (n : K) := by push_cast; ring
  simpa only [factorialPolynomial, Nat.add_comm i n, hs] using
    falling_split ((n + i : ℕ) : K) i n

/-- The polynomial identity that restores factorials across a shift. -/
theorem factorial_intertwining (r n i m : ℕ) :
    factorialPolynomial (K := K) (n + i) ^ r * falling (n : K) m ^ r =
      falling ((n + i : ℕ) : K) (i + m) ^ r * factorialPolynomial n ^ r := by
  have hs : ((n + i : ℕ) : K) - (i : K) = (n : K) := by push_cast; ring
  rw [factorialPolynomial_split, falling_split, hs, mul_pow, mul_pow]
  ring

@[simp] theorem factorialPolynomial_eval_zero (n : ℕ) :
    (factorialPolynomial (K := K) n).eval 0 = (n.factorial : K) := by
  simp only [factorialPolynomial, falling, eval_comp, eval_add, eval_X, eval_C,
    zero_add, descPochhammer_eval_eq_descFactorial, Nat.descFactorial_self]

/-- A polynomial acts on log polynomials by substituting differentiation. -/
def action (q : K[X]) : Module.End K K[X] :=
  aeval (derivative : Module.End K K[X]) q

@[simp] theorem action_mul (q t p : K[X]) :
    action (q * t) p = action q (action t p) := by
  simp only [action, map_mul, Module.End.mul_apply]

@[simp] theorem action_add (q t p : K[X]) :
    action (q + t) p = action q p + action t p := by
  simp only [action, map_add, LinearMap.add_apply]

@[simp] theorem action_X (p : K[X]) : action X p = derivative p := by
  simp only [action, aeval_X]

@[simp] theorem action_C (a : K) (p : K[X]) : action (C a) p = a • p := by
  simp only [action, aeval_C, Module.algebraMap_end_apply]

@[simp] theorem action_X_pow (r : ℕ) (p : K[X]) :
    action (X ^ r) p = derivative^[r] p := by
  simp only [action, map_pow, aeval_X, Module.End.pow_apply]

/-- The top coefficient sees only the constant term of the operator. -/
theorem action_top_coefficient (q p : K[X]) :
    (action q p).coeff p.natDegree = q.coeff 0 * p.leadingCoeff := by
  induction q using Polynomial.induction_on' with
  | add q t hq ht =>
    rw [action_add, coeff_add, hq, ht, coeff_add, add_mul]
  | monomial n a =>
    cases n with
    | zero =>
      simp only [monomial_zero_left, action_C, coeff_smul, coeff_C_zero,
        coeff_natDegree, smul_eq_mul]
    | succ n =>
      have hz : p.coeff (p.natDegree + (n + 1)) = 0 :=
        coeff_eq_zero_of_natDegree_lt (by omega)
      simp only [action, aeval_monomial, Module.End.mul_apply, Module.algebraMap_end_apply,
        Module.End.pow_apply, coeff_smul, coeff_iterate_derivative, hz, smul_zero,
        coeff_monomial_succ, zero_mul]

/-- A constant-coefficient differential operator with nonzero constant
term is injective on the polynomial ring in the logarithm. -/
theorem action_injective (q : K[X]) (hq : q.coeff 0 ≠ 0) :
    Function.Injective (action q) := by
  apply (injective_iff_map_eq_zero (action q)).mpr
  intro p hp
  by_contra hne
  have h := action_top_coefficient q p
  rw [hp, coeff_zero] at h
  exact (mul_ne_zero hq (leadingCoeff_ne_zero.mpr hne)) h.symm

theorem action_mem_degreeLT (q : K[X]) (n : ℕ) (p : K[X])
    (hp : p ∈ degreeLT K n) : action q p ∈ degreeLT K n := by
  have hd (m : ℕ) : (derivative^[m] p).degree ≤ p.degree := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      exact degree_derivative_le.trans ih
  induction q using Polynomial.induction_on' with
  | add q t hq ht =>
    rw [action_add]
    exact (degreeLT K n).add_mem hq ht
  | monomial m a =>
    simp only [action, aeval_monomial, Module.End.mul_apply,
      Module.algebraMap_end_apply, Module.End.pow_apply]
    apply (degreeLT K n).smul_mem
    exact mem_degreeLT.mpr ((hd m).trans_lt (mem_degreeLT.mp hp))

/-- Constant-coefficient operators with nonzero constant term are also
surjective on log polynomials, by finite-dimensional restriction. -/
theorem action_surjective (q : K[X]) (hq : q.coeff 0 ≠ 0) :
    Function.Surjective (action q) := by
  intro p
  let N := p.natDegree + 1
  let T : degreeLT K N →ₗ[K] degreeLT K N :=
    (action q).restrict (fun v hv => action_mem_degreeLT q N v hv)
  have hi : Function.Injective T := by
    intro v w h
    exact Subtype.ext (action_injective q hq (congrArg Subtype.val h))
  have hp : p ∈ degreeLT K N :=
    mem_degreeLT.mpr (degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_self p.natDegree))
  obtain ⟨v, hv⟩ := LinearMap.surjective_of_injective hi ⟨p, hp⟩
  exact ⟨v.val, congrArg Subtype.val hv⟩

theorem action_constant (q : K[X]) (a : K) :
    action q (C a) = C (q.coeff 0 * a) := by
  induction q using Polynomial.induction_on' with
  | add q t hq ht =>
    rw [action_add, hq, ht, coeff_add, add_mul, map_add]
  | monomial n b =>
    cases n with
    | zero =>
      simp only [monomial_zero_left, action_C, coeff_C_zero, smul_C, smul_eq_mul]
    | succ n =>
      simp [action, aeval_monomial, Module.End.mul_apply,
        Module.algebraMap_end_apply, Module.End.pow_apply, iterate_derivative_C]

/-- Formal series in `x` with polynomial coefficients in a logarithm. -/
abbrev LogSeries (K : Type*) [Field K] := ℕ → K[X]

/-- Coefficientwise factorial restoration at exponent `r`. -/
def restore (r : ℕ) (f : LogSeries K) : LogSeries K :=
  fun n => action (factorialPolynomial n ^ r) (f n)

/-- Factorial restoration loses no formal logarithmic solutions. -/
theorem restore_injective [CharZero K] (r : ℕ) :
    Function.Injective (restore (K := K) r) := by
  intro f g h
  funext n
  apply action_injective (factorialPolynomial n ^ r) ?_ (congrFun h n)
  rw [coeff_zero_eq_eval_zero, eval_pow, factorialPolynomial_eval_zero]
  exact pow_ne_zero _ (by exact_mod_cast n.factorial_ne_zero)

/-- Factorial restoration is an invertible transformation on all formal
series whose coefficients are polynomials in the logarithm. -/
theorem restore_bijective [CharZero K] (r : ℕ) :
    Function.Bijective (restore (K := K) r) := by
  refine ⟨restore_injective r, ?_⟩
  intro f
  have h (n : ℕ) : ∃ p : K[X], action (factorialPolynomial n ^ r) p = f n := by
    apply action_surjective
    rw [coeff_zero_eq_eval_zero, eval_pow, factorialPolynomial_eval_zero]
    exact pow_ne_zero _ (by exact_mod_cast n.factorial_ne_zero)
  choose g hg using h
  exact ⟨g, funext hg⟩

/-- Without logarithms, the transformation restores the actual power
of the factorial in each coefficient. -/
theorem restore_constants (r : ℕ) (a : ℕ → K) (n : ℕ) :
    restore r (fun n => C (a n)) n = C ((n.factorial : K) ^ r * a n) := by
  rw [restore, action_constant, coeff_zero_eq_eval_zero, eval_pow,
    factorialPolynomial_eval_zero]

/-- Euler operators act by `n + ∂_L` at the coefficient of `x^n`. -/
def eulerAction (q : K[X]) (f : LogSeries K) : LogSeries K :=
  fun n => action (q.comp (X + C (n : K))) (f n)

/-- Multiplication of a logarithmic series by `x^i`. -/
def shift (i : ℕ) (f : LogSeries K) : LogSeries K :=
  fun n => if i ≤ n then f (n - i) else 0

/-- An operator in the normal form `∑ x^i Q_i(δ)`. -/
def applyOperator {d : ℕ} (Q : Fin (d + 1) → K[X]) (f : LogSeries K) :
    LogSeries K :=
  fun n => ∑ i, shift i.val (eulerAction (Q i) f) n

/-- The flattened operator used before factorial restoration. -/
def flatten {d : ℕ} (r : ℕ) (Q : Fin (d + 1) → K[X]) :
    Fin (d + 1) → K[X] :=
  fun i => Q i * descPochhammer K (d - i.val) ^ r

/-- Differentiation in the formal logarithm, coefficient by coefficient. -/
def logDerivative (f : LogSeries K) : LogSeries K :=
  fun n => derivative (f n)

theorem action_commute (q t p : K[X]) :
    action q (action t p) = action t (action q p) := by
  rw [← action_mul, ← action_mul, mul_comm]

theorem restore_logDerivative (r : ℕ) (f : LogSeries K) :
    restore r (logDerivative f) = logDerivative (restore r f) := by
  funext n
  simpa only [restore, logDerivative, action_X] using
    action_commute (factorialPolynomial n ^ r) X (f n)

theorem restore_eulerAction (r : ℕ) (q : K[X]) (f : LogSeries K) :
    restore r (eulerAction q f) = eulerAction q (restore r f) := by
  funext n
  exact action_commute _ _ _

theorem operator_logDerivative {d : ℕ} (Q : Fin (d + 1) → K[X])
    (f : LogSeries K) :
    applyOperator Q (logDerivative f) = logDerivative (applyOperator Q f) := by
  funext n
  simp only [applyOperator, logDerivative, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hn : i.val ≤ n
  · simp only [shift, if_pos hn, eulerAction, logDerivative]
    simpa only [action_X] using
      action_commute ((Q i).comp (X + C ((n - i.val : ℕ) : K))) X (f (n - i.val))
  · simp only [shift, if_neg hn, map_zero]

theorem iterate_logDerivative_apply (r : ℕ) (f : LogSeries K) (n : ℕ) :
    (logDerivative^[r] f) n = derivative^[r] (f n) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp only [Function.iterate_succ_apply', logDerivative, ih]

/-- The exact factorial-restoration intertwining identity, for every
exponent and every polynomial-coefficient Euler operator. -/
theorem restore_intertwining {d : ℕ} (r : ℕ)
    (Q : Fin (d + 1) → K[X]) (f : LogSeries K) :
    restore r (applyOperator (flatten r Q) f) =
      eulerAction (descPochhammer K d ^ r) (applyOperator Q (restore r f)) := by
  funext n
  simp only [restore, applyOperator, eulerAction, flatten, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hn : i.val ≤ n
  · simp only [shift, if_pos hn, eulerAction, restore, mul_comp, pow_comp, ← action_mul]
    apply congrArg (fun q => action q (f (n - i.val)))
    change factorialPolynomial n ^ r *
        ((Q i).comp (X + C ((n - i.val : ℕ) : K)) *
          falling ((n - i.val : ℕ) : K) (d - i.val) ^ r) =
      falling (n : K) d ^ r *
        ((Q i).comp (X + C ((n - i.val : ℕ) : K)) *
          factorialPolynomial (n - i.val) ^ r)
    have h := factorial_intertwining (K := K) r (n - i.val) i.val (d - i.val)
    rw [Nat.sub_add_cancel hn, Nat.add_sub_of_le (Nat.le_of_lt_succ i.isLt)] at h
    calc
      _ = (Q i).comp (X + C ((n - i.val : ℕ) : K)) *
          (factorialPolynomial n ^ r * falling ((n - i.val : ℕ) : K) (d - i.val) ^ r) := by
            ring
      _ = _ := by rw [h]; ring
  · simp only [shift, if_neg hn, map_zero]

/-- At an exceptional exponent `n < d`, precisely one Euler factor is
the log derivative, and the remaining factor has nonzero constant term. -/
theorem falling_small_factor [CharZero K] (n d : ℕ) (hn : n < d) :
    ∃ q : K[X], q.coeff 0 ≠ 0 ∧ falling (n : K) d = q * X := by
  let q : K[X] := factorialPolynomial n * falling (-1 : K) (d - (n + 1))
  refine ⟨q, ?_, ?_⟩
  · rw [coeff_zero_eq_eval_zero]
    change (factorialPolynomial (K := K) n *
      falling (-1 : K) (d - (n + 1))).eval 0 ≠ 0
    rw [eval_mul]
    apply mul_ne_zero
    · rw [factorialPolynomial_eval_zero]
      exact_mod_cast n.factorial_ne_zero
    · apply falling_eval_zero_ne_zero
      intro j _
      exact_mod_cast (show (-1 : ℤ) ≠ (j : ℤ) by omega)
  · have h := falling_split (n : K) (n + 1) (d - (n + 1))
    have hs : (n : K) - ((n + 1 : ℕ) : K) = -1 := by push_cast; ring
    rw [Nat.add_sub_of_le hn, falling_succ, sub_self, map_zero, add_zero, hs] at h
    change falling (n : K) d =
      (falling (n : K) n * falling (-1 : K) (d - (n + 1))) * X
    rw [h]
    ring

theorem action_falling_large [CharZero K] (r n d : ℕ) (hn : d ≤ n) (p : K[X]) :
    action (falling (n : K) d ^ r) p = 0 ↔ p = 0 := by
  apply map_eq_zero_iff _ (action_injective _ ?_)
  rw [coeff_zero_eq_eval_zero, eval_pow]
  apply pow_ne_zero
  simp only [falling, eval_comp, eval_add, eval_X, eval_C, zero_add,
    descPochhammer_eval_eq_descFactorial]
  exact_mod_cast (Nat.ne_of_gt (Nat.descFactorial_pos.mpr hn))

theorem action_falling_small [CharZero K] (r n d : ℕ) (hn : n < d) (p : K[X]) :
    action (falling (n : K) d ^ r) p = 0 ↔ derivative^[r] p = 0 := by
  obtain ⟨q, hq, he⟩ := falling_small_factor (K := K) n d hn
  rw [he, mul_pow, action_mul, action_X_pow]
  apply map_eq_zero_iff _ (action_injective _ ?_)
  simpa only [coeff_zero_eq_eval_zero, eval_pow] using pow_ne_zero r
    (show q.eval 0 ≠ 0 by simpa only [coeff_zero_eq_eval_zero] using hq)

/-- The complete kernel of a power of a falling Euler operator:
only the first `d` coefficients can survive, and each is killed by
the `r`th log derivative. -/
theorem euler_falling_kernel [CharZero K] (r d : ℕ) (f : LogSeries K) :
    eulerAction (descPochhammer K d ^ r) f = 0 ↔
      (∀ n, d ≤ n → f n = 0) ∧ (∀ n, n < d → derivative^[r] (f n) = 0) := by
  constructor
  · intro h
    have hc (n : ℕ) : action (falling (n : K) d ^ r) (f n) = 0 := by
      simpa only [eulerAction, pow_comp, falling, Pi.zero_apply] using congrFun h n
    exact ⟨fun n hn => (action_falling_large r n d hn (f n)).mp (hc n),
      fun n hn => (action_falling_small r n d hn (f n)).mp (hc n)⟩
  · rintro ⟨hl, hs⟩
    funext n
    change action ((descPochhammer K d ^ r).comp (X + C (n : K))) (f n) = 0
    rw [pow_comp]
    change action (falling (n : K) d ^ r) (f n) = 0
    by_cases hn : n < d
    · exact (action_falling_small r n d hn (f n)).mpr (hs n hn)
    · exact (action_falling_large r n d (by omega) (f n)).mpr (hl n (by omega))

/-- The falling Euler kernel consists precisely of finite series whose
logarithmic coefficient degrees are strictly less than `r`. The explicit
zero alternative handles `r = 0` without a degree convention. -/
theorem iterate_derivative_zero_iff [CharZero K] (r : ℕ) (p : K[X]) :
    derivative^[r] p = 0 ↔ p = 0 ∨ p.natDegree < r := by
  constructor
  · intro h
    by_cases hp : p = 0
    · exact Or.inl hp
    right
    by_contra hd
    have hr : r ≤ p.natDegree := by omega
    have hc := congrArg (fun q : K[X] => q.coeff (p.natDegree - r)) h
    rw [coeff_iterate_derivative, Nat.sub_add_cancel hr, coeff_zero] at hc
    have hf : (p.natDegree.descFactorial r : K) ≠ 0 := by
      exact_mod_cast (Nat.ne_of_gt (Nat.descFactorial_pos.mpr hr))
    have he : (p.natDegree.descFactorial r : K) * p.leadingCoeff = 0 := by
      simpa only [nsmul_eq_mul, coeff_natDegree] using hc
    exact (mul_ne_zero hf (leadingCoeff_ne_zero.mpr hp)) he
  · rintro (rfl | hp)
    · exact iterate_derivative_zero
    · exact iterate_derivative_eq_zero hp

theorem euler_falling_kernel_degree [CharZero K] (r d : ℕ) (f : LogSeries K) :
    eulerAction (descPochhammer K d ^ r) f = 0 ↔
      (∀ n, d ≤ n → f n = 0) ∧
      (∀ n, n < d → f n = 0 ∨ (f n).natDegree < r) := by
  simp only [euler_falling_kernel, iterate_derivative_zero_iff]

theorem falling_kernel_logDerivative [CharZero K] (r d : ℕ) (f : LogSeries K)
    (h : eulerAction (descPochhammer K d ^ r) f = 0) :
    logDerivative^[r] f = 0 := by
  obtain ⟨hl, hs⟩ := (euler_falling_kernel r d f).mp h
  funext n
  rw [iterate_logDerivative_apply]
  by_cases hn : n < d
  · exact hs n hn
  · rw [hl n (by omega)]
    exact iterate_derivative_zero

/-- The algebraic solution-space inclusion used after factorial
restoration. It follows from the exact intertwining and kernel formulas;
no Galois, convergence, or irreducibility assumption enters this lemma. -/
theorem restored_derivatives_solution [CharZero K] {d : ℕ} (r : ℕ)
    (Q : Fin (d + 1) → K[X]) (f : LogSeries K)
    (h : applyOperator (flatten r Q) f = 0) :
    applyOperator Q (restore r (logDerivative^[r] f)) = 0 := by
  have hz : eulerAction (descPochhammer K d ^ r)
      (applyOperator Q (restore r f)) = 0 := by
    rw [← restore_intertwining, h]
    funext n
    exact map_zero (action (factorialPolynomial n ^ r))
  have hT : Function.Commute (restore (K := K) r) logDerivative := restore_logDerivative r
  have hP : Function.Commute (applyOperator Q) logDerivative := operator_logDerivative Q
  rw [hT.iterate_right r f, hP.iterate_right r (restore r f)]
  exact falling_kernel_logDerivative r d _ hz

end
end BinomialPowerSums.SeedFactorialContinuation
