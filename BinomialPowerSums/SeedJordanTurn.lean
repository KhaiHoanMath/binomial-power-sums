import BinomialPowerSums.SeedJetFullKernel
import Mathlib.Algebra.Polynomial.Taylor

/-!
# Finite differences of logarithmic solutions

Write `L` for the logarithm. We let `x ↦ a x` act independently of the
translation `L ↦ L + c`. Their composite models both an ordinary turn
and the half-turn on the quadratic cover. The finite difference
`Δ = T_c - 1` has the same leading effect as `c ∂_L` in each positive
logarithmic degree. This argument uses only polynomial identities.
-/

namespace BinomialPowerSums.SeedJordan

open Polynomial SeedFactorialContinuation SeedBesselTensorContinuation SeedIndicialBound
noncomputable section

variable {K : Type*} [Field K]

/-- Substitution of `a x` for the series parameter, keeping the logarithm fixed. -/
def scaleX (a : K) : Module.End K (LogSeries K) where
  toFun f := fun n => a ^ n • f n
  map_add' f g := by funext n; exact smul_add _ _ _
  map_smul' b f := by funext n; exact smul_comm (a ^ n) b (f n)

/-- Coefficientwise translation in the logarithm. -/
def translate (c : K) : Module.End K (LogSeries K) where
  toFun f := fun n => taylor c (f n)
  map_add' f g := by funext n; exact map_add _ _ _
  map_smul' b f := by funext n; exact (taylor c).map_smul b (f n)

/-- The formal turn `(x,L) ↦ (a x,L+c)`. -/
def turn (a c : K) : Module.End K (LogSeries K) := (translate c).comp (scaleX a)

theorem turn_apply (a c : K) (f : LogSeries K) (n : ℕ) :
    turn a c f n = a ^ n • (f n).comp (X + C c) :=
  (taylor c).map_smul _ _

@[simp] theorem scaleX_one (f : LogSeries K) : scaleX 1 f = f := by
  funext n
  simp only [scaleX, LinearMap.coe_mk, AddHom.coe_mk, one_pow, one_smul]

theorem scaleX_translate (a c : K) (f : LogSeries K) :
    scaleX a (translate c f) = translate c (scaleX a f) := by
  funext n
  exact ((taylor c).map_smul _ _).symm

private theorem derivative_taylor (c : K) (p : K[X]) :
    derivative (taylor c p) = taylor c (derivative p) := by
  simp only [taylor_apply, derivative_comp, derivative_add, derivative_X, derivative_C,
    add_zero, one_mul]

private theorem action_taylor (c : K) (q p : K[X]) :
    action q (taylor c p) = taylor c (action q p) := by
  induction q using Polynomial.induction_on' with
  | add q t hq ht => rw [action_add, action_add, hq, ht, map_add]
  | monomial n a =>
    have h : derivative^[n] (taylor c p) = taylor c (derivative^[n] p) := by
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [Function.iterate_succ_apply', ih, derivative_taylor, Function.iterate_succ_apply']
    rw [← C_mul_X_pow_eq_monomial, action_mul, action_mul, action_C, action_C,
      action_X_pow, action_X_pow, h, map_smul]

theorem translate_solution {d : ℕ} (Q : Fin (d + 1) → K[X]) (c : K) {f : LogSeries K}
    (hf : f ∈ solutionSpace Q) : translate c f ∈ solutionSpace Q := by
  have he : applyOperator Q (translate c f) = translate c (applyOperator Q f) := by
    funext n
    change ∑ i, shift i.val (eulerAction (Q i) (translate c f)) n =
      taylor c (∑ i, shift i.val (eulerAction (Q i) f) n)
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    unfold shift
    split
    · exact action_taylor _ _ _
    · exact (map_zero _).symm
  rw [mem_solutionSpace, he, mem_solutionSpace.mp hf, map_zero]

/-- Difference in the logarithmic variable. -/
def diff (c : K) : Module.End K (LogSeries K) := translate c - 1

theorem diff_solution {d : ℕ} (Q : Fin (d + 1) → K[X]) (c : K) (k : ℕ)
    {f : LogSeries K} (hf : f ∈ solutionSpace Q) : (diff c ^ k) f ∈ solutionSpace Q := by
  induction k with
  | zero => exact hf
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply]
    exact (solutionSpace Q).sub_mem (translate_solution Q c ih) ih

theorem scaleX_diff {a b : K} (c : K) (k : ℕ) {f : LogSeries K}
    (hf : scaleX a f = b • f) : scaleX a ((diff c ^ k) f) = b • (diff c ^ k) f := by
  induction k with
  | zero => exact hf
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply]
    change scaleX a (translate c _ - (diff c ^ k) f) =
      b • (translate c _ - (diff c ^ k) f)
    rw [map_sub, scaleX_translate, ih, map_smul, smul_sub]

variable [CharZero K]

private theorem taylor_of_second_zero (c : K) (p : K[X]) (hp : derivative (derivative p) = 0) :
    taylor c p - p = c • derivative p := by
  let d := (derivative p).coeff 0
  have hd : derivative p = C d := eq_C_of_derivative_eq_zero hp
  have hq : derivative (p - C d * X) = 0 := by
    rw [map_sub, derivative_mul, derivative_C, derivative_X, hd, zero_mul, zero_add,
      mul_one, sub_self]
  have he := sub_eq_iff_eq_add.mp (eq_C_of_derivative_eq_zero hq)
  rw [hd]
  conv_lhs => rw [he, map_add, taylor_C, taylor_mul, taylor_C, taylor_X]
  rw [smul_eq_C_mul]
  ring

omit [CharZero K] in
private theorem log_diff (c : K) (k : ℕ) (f : LogSeries K) :
    (logLinear ^ k) (diff c f) = diff c ((logLinear ^ k) f) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, ih, Module.End.mul_apply]
    funext n
    change derivative (taylor c _ - ((logLinear ^ k) f) n) =
      taylor c (derivative _) - derivative (((logLinear ^ k) f) n)
    rw [map_sub, derivative_taylor]

/-- The top derivative of a logarithmic finite difference. The exponent
`b` may exceed the logarithmic degree, in which case both sides vanish. -/
theorem top_diff (c : K) (b a : ℕ) (f : LogSeries K)
    (hf : (logLinear ^ (a + b + 1)) f = 0) :
    (logLinear ^ a) ((diff c ^ b) f) = c ^ b • (logLinear ^ (a + b)) f := by
  induction b generalizing a with
  | zero => rw [pow_zero, Module.End.one_apply, pow_zero, one_smul, Nat.add_zero]
  | succ b ih =>
    have ht : (logLinear ^ (a + 1 + b + 1)) f = 0 := by
      rw [show a + 1 + b = a + (b+1) by omega, hf]
    rw [pow_succ', Module.End.mul_apply, log_diff]
    let g := (logLinear ^ a) ((diff c ^ b) f)
    have hg : logLinear (logLinear g) = 0 := by
      change logLinear (logLinear ((logLinear ^ a) ((diff c ^ b) f))) = 0
      rw [← Module.End.mul_apply logLinear (logLinear ^ a), ← pow_succ', ← Module.End.mul_apply, ← pow_succ',
        ih (a+1+1) (by rw [pow_succ', Module.End.mul_apply,
          show a + 1 + 1 + b = a + 1 + b + 1 by omega, ht, map_zero]),
        show a + 1 + 1 + b = a + 1 + b + 1 by omega, ht, smul_zero]
    have he : diff c g = c • logLinear g := by
      funext n
      exact taylor_of_second_zero c (g n) (congrFun hg n)
    rw [he]
    dsimp only [g]
    rw [← Module.End.mul_apply, ← pow_succ', ih (a+1) ht, smul_smul, ← pow_succ',
      show a + 1 + b = a + (b + 1) by omega]

end
end BinomialPowerSums.SeedJordan
