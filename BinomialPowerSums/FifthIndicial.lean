import BinomialPowerSums.FifthConifoldSeed
import Mathlib.Algebra.Polynomial.Taylor

/-!
# Exact indicial data of the fifth-power operator

The indicial polynomials below are computed from the actual translated
ordinary-derivative coefficients. The finite singularities are `0`,
`1/32`, the two roots of `z²-11z-1`, and `7/4`. Their indicial roots are,
respectively, `0,0,0,0`, `0,1,1,2`, `0,1,1,2`, and `0,1,3,4`.
The reversed Euler symbol at infinity has indicial polynomial
`512(s-1)^4`.

These are exact local operator data. No irreducibility theorem, factor
regular-singularity theorem, or global monodromy classification is assumed.
-/

namespace BinomialPowerSums.FifthLocal.Indicial

open Polynomial Finset
noncomputable section

variable {K : Type*} [Field K] [CharZero K]

@[simp] private theorem vector_first {A : Type*} (a b c d e : A) :
    (![a,b,c,d,e] : Fin 5 → A) 0 = a := rfl
@[simp] private theorem vector_second {A : Type*} (a b c d e : A) :
    (![a,b,c,d,e] : Fin 5 → A) 1 = b := rfl
@[simp] private theorem vector_third {A : Type*} (a b c d e : A) :
    (![a,b,c,d,e] : Fin 5 → A) 2 = c := rfl
@[simp] private theorem vector_fourth {A : Type*} (a b c d e : A) :
    (![a,b,c,d,e] : Fin 5 → A) 3 = d := rfl
@[simp] private theorem vector_fifth {A : Type*} (a b c d e : A) :
    (![a,b,c,d,e] : Fin 5 → A) 4 = e := rfl

/-- Taylor valuation conditions that make multiplication by `t^(4-m)`
regular in the Euler basis at `z=c+t`. -/
def RegularAt (c : K) (m : ℕ) : Prop :=
  ∀ i : Fin 5, ∀ n : ℕ, n+4 < i.val+m →
    (Polynomial.taylor c (ordinaryPolynomials i)).coeff n = 0

/-- The constant Euler row after that normalization. The conditional
suppresses terms with a strictly positive power of the local variable. -/
def indicialAt (c : K) (m : ℕ) : Polynomial K :=
  ∑ i : Fin 5, if 4 ≤ i.val+m then
    C ((Polynomial.taylor c (ordinaryPolynomials i)).coeff (i.val+m-4)) *
      FormalLog.fallingPolynomial i.val else 0

private def reduced : Fin 5 → Polynomial K :=
  ![2*X*(256*X^4-1472*X^3+1904*X^2-7868*X-49),
    7680*X^5-63616*X^4+192352*X^3-252504*X^2-5362*X+49,
    12800*X^5-135872*X^4+425704*X^3-419128*X^2-15239*X+343,
    2*(4*X-7)*(640*X^4-6992*X^3+12103*X^2+596*X-21),
    (4*X-7)^2*(32*X-1)*(X^2-11*X-1)]

omit [CharZero K] in
private theorem ordinary_reduced (i : Fin 5) :
    (ordinaryPolynomials i : Polynomial K) = reduced i*X^i.val := by
  fin_cases i <;> simp [ordinaryPolynomials,reduced] <;> ring

/-- The complete finite zero locus of the leading coefficient. -/
theorem leading_zero_iff (c : K) :
    (ordinaryPolynomials 4).eval c = 0 ↔
      c = 0 ∨ c = 7/4 ∨ c = 1/32 ∨ c^2-11*c-1 = 0 := by
  have h4 : 4*c-7 = 0 ↔ c = 7/4 := by
    constructor
    · intro h; linear_combination (1/4 : K)*h
    · intro h; rw [h]; norm_num
  have h32 : 32*c-1 = 0 ↔ c = 1/32 := by
    constructor
    · intro h; linear_combination (1/32 : K)*h
    · intro h; rw [h]; norm_num
  simp [ordinaryPolynomials,mul_eq_zero,or_assoc,h4,h32]

omit [CharZero K] in
theorem origin_leading :
    (Polynomial.taylor (0 : K) (ordinaryPolynomials 4)).coeff 4 = 49 := by
  norm_num [ordinary_reduced,Polynomial.coeff_mul_X_pow',reduced,
    Polynomial.coeff_zero_eq_eval_zero]

omit [CharZero K] in
theorem regular_zero : RegularAt (0 : K) 4 := by
  intro i n hn
  rw [Polynomial.taylor_zero,ordinary_reduced,Polynomial.coeff_mul_X_pow']
  exact if_neg (by omega)

omit [CharZero K] in
theorem at_zero : indicialAt (0 : K) 4 = 49*X^4 := by
  simp [indicialAt,Fin.sum_univ_succ,ordinary_reduced,
    Polynomial.coeff_mul_X_pow',reduced,FormalLog.fallingPolynomial,
    Polynomial.coeff_zero_eq_eval_zero,Polynomial.C_ofNat]
  ring

omit [CharZero K] in
private theorem simple_coefficient_identity (c : K) :
    (ordinaryPolynomials 3).eval c - 2*(ordinaryPolynomials 4).derivative.eval c =
      -2*c^3*(4*c-7)*(16*c-7)*((32*c-1)*(c^2-11*c-1)) := by
  simp [ordinaryPolynomials,Polynomial.derivative_mul,Polynomial.derivative_pow]
  ring

omit [CharZero K] in
theorem regular_conifold (c : K) (hc : (32*c-1)*(c^2-11*c-1) = 0) : RegularAt c 1 := by
  intro i n hn
  have hi := i.isLt
  have he : i = 4 := Fin.ext (by omega)
  have hn0 : n = 0 := by omega
  subst i
  subst n
  rw [Polynomial.taylor_coeff_zero]
  simp only [ordinaryPolynomials,vector_fifth,
    eval_mul,eval_pow,eval_sub,eval_X,eval_ofNat,eval_one]
  calc
    c^4*(4*c-7)^2*(32*c-1)*(c^2-11*c-1) =
        c^4*(4*c-7)^2*((32*c-1)*(c^2-11*c-1)) := by ring
    _ = 0 := by rw [hc,mul_zero]

omit [CharZero K] in
theorem at_conifold (c : K) (hc : (32*c-1)*(c^2-11*c-1) = 0) :
    indicialAt c 1 = C ((ordinaryPolynomials 4).derivative.eval c)*X*(X-1)^2*(X-2) := by
  have hr : (ordinaryPolynomials 3).eval c = 2*(ordinaryPolynomials 4).derivative.eval c := by
    apply sub_eq_zero.mp
    rw [simple_coefficient_identity,hc,mul_zero]
  simp [indicialAt,Fin.sum_univ_succ,Polynomial.taylor_coeff_zero,Polynomial.taylor_coeff_one,
    FormalLog.fallingPolynomial,hr,Polynomial.C_ofNat]
  ring

theorem rational_conifold_leading :
    (ordinaryPolynomials (K := K) 4).derivative.eval (1/32) = -4159375/2147483648 := by
  norm_num [ordinaryPolynomials,Polynomial.derivative_mul,Polynomial.derivative_pow]

theorem at_rational_conifold :
    indicialAt (1/32 : K) 1 = C (-4159375/2147483648)*X*(X-1)^2*(X-2) := by
  rw [at_conifold (1/32) (by norm_num),rational_conifold_leading]

theorem rational_conifold_leading_ne_zero :
    (ordinaryPolynomials (K := K) 4).derivative.eval (1/32) ≠ 0 := by
  rw [rational_conifold_leading]
  norm_num

omit [CharZero K] in
theorem quadratic_conifold_leading (c : K) (hc : c^2-11*c-1 = 0) :
    (ordinaryPolynomials 4).derivative.eval c = c^4*(4*c-7)^2*(32*c-1)*(2*c-11) := by
  simp [ordinaryPolynomials,Polynomial.derivative_mul,Polynomial.derivative_pow,hc]

theorem quadratic_conifold_leading_ne_zero (c : K) (hc : c^2-11*c-1 = 0) :
    (ordinaryPolynomials 4).derivative.eval c ≠ 0 := by
  have h0 : c ≠ 0 := by intro h; subst c; norm_num at hc
  have h4 : 4*c-7 ≠ 0 := by
    intro h
    have he : c = 7/4 := by linear_combination (1/4 : K)*h
    rw [he] at hc
    norm_num at hc
  have h32 : 32*c-1 ≠ 0 := by
    intro h
    have he : c = 1/32 := by linear_combination (1/32 : K)*h
    rw [he] at hc
    norm_num at hc
  have h2 : 2*c-11 ≠ 0 := by
    intro h
    have he : c = 11/2 := by linear_combination (1/2 : K)*h
    rw [he] at hc
    norm_num at hc
  rw [quadratic_conifold_leading c hc]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ h0) (pow_ne_zero _ h4)) h32) h2

omit [CharZero K] in
theorem at_quadratic_conifold (c : K) (hc : c^2-11*c-1 = 0) :
    indicialAt c 1 = C (c^4*(4*c-7)^2*(32*c-1)*(2*c-11))*X*(X-1)^2*(X-2) := by
  rw [at_conifold c (by rw [hc,mul_zero]),quadratic_conifold_leading c hc]

omit [CharZero K] in
private theorem taylor_coeff_two (c : K) (P : Polynomial K) :
    2*(Polynomial.taylor c P).coeff 2 = P.derivative.derivative.eval c := by
  have hh := congrArg (fun p : Polynomial K => p.eval c)
    (congrFun (Polynomial.factorial_smul_hasseDeriv (R := K) (k := 2)) P)
  simpa [Polynomial.taylor_coeff,Function.iterate_succ_apply',Polynomial.eval_smul] using hh

theorem regular_double_zero : RegularAt (7/4 : K) 2 := by
  intro i n hn
  have hi := i.isLt
  have hn2 : n < 2 := by omega
  interval_cases n <;> fin_cases i
  all_goals norm_num at hn
  all_goals simp only [Polynomial.taylor_coeff_zero,Polynomial.taylor_coeff_one]
  all_goals norm_num [ordinaryPolynomials,Polynomial.derivative_mul,Polynomial.derivative_pow]

theorem double_zero_leading :
    (Polynomial.taylor (7/4 : K) (ordinaryPolynomials 4)).coeff 2 = -36315125/256 := by
  apply mul_left_cancel₀ (by norm_num : (2 : K) ≠ 0)
  rw [taylor_coeff_two]
  norm_num [ordinaryPolynomials,Polynomial.derivative_mul,Polynomial.derivative_pow]

theorem double_zero_leading_ne_zero :
    (Polynomial.taylor (7/4 : K) (ordinaryPolynomials 4)).coeff 2 ≠ 0 := by
  rw [double_zero_leading]
  norm_num

theorem at_double_zero :
    indicialAt (7/4 : K) 2 = C (-36315125/256)*X*(X-1)*(X-3)*(X-4) := by
  let a : K := -36315125/256
  have h4 : (Polynomial.taylor (7/4 : K) (ordinaryPolynomials 4)).coeff 2 = a :=
    double_zero_leading
  have h3 : (ordinaryPolynomials 3).derivative.eval (7/4 : K) = -2*a := by
    norm_num [a,ordinaryPolynomials,Polynomial.derivative_mul,Polynomial.derivative_pow]
  have h2 : (ordinaryPolynomials 2).eval (7/4 : K) = 2*a := by
    norm_num [a,ordinaryPolynomials]
  change indicialAt (7/4 : K) 2 = C a*X*(X-1)*(X-3)*(X-4)
  simp [indicialAt,Fin.sum_univ_succ,Polynomial.taylor_coeff_zero,Polynomial.taylor_coeff_one,
    FormalLog.fallingPolynomial,h4,h3,h2,Polynomial.C_ofNat]
  ring

/-- The constant Euler row after `z=1/t` and multiplication by `t⁵`. -/
def atInfinity : Polynomial ℚ := (seedRows 5).comp (-X)

theorem at_infinity : atInfinity = 512*(X-1)^4 := by
  simp [atInfinity,seedRows]
  ring

/-- Exact reversal of the finite Euler symbol under inversion. -/
theorem infinity_symbol (t a : ℚ) (ht : t ≠ 0) :
    t^5*seedSymbol t⁻¹ (-a) =
      ∑ j : Fin 6, t^j.val*(seedRows (5-j.val)).eval (-a) := by
  simp [Fin.sum_univ_succ,seedRows,seedSymbol]
  field_simp [ht]
  ring

end
end BinomialPowerSums.FifthLocal.Indicial
