import BinomialPowerSums.CentralBinomialSeries
import BinomialPowerSums.SeedGaloisConnection

/-!
# The rank-one connection and its square class

The two exponent-two seeds are the central binomial series. On their
cyclic generators the equation is `(1 - 4z) y' = 2y`. Over ℂ(z) no
nonzero square times `1 - 4z` is constant, by parity of degrees.
-/

namespace BinomialPowerSums.SeedJordanQuadratic

open Polynomial CentralBinomialGeometry ComplexSeed SeedGalois
open FifthComplex (K L)
open scoped Differential PowerSeries LaurentSeries RatFunc
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] FifthComplex.parameter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

/-- The rational multiplier whose product with the square of a solution
is constant. -/
def factor : K := 1 - 4 * RatFunc.X

private theorem polynomial_factor : factor = algebraMap ℂ[X] K (1 - C 4 * X) := by
  rw [map_sub,map_one,map_mul,RatFunc.algebraMap_X,RatFunc.algebraMap_C]
  rw [factor, map_ofNat]

private theorem factor_degree : (1 - C 4 * X : ℂ[X]).natDegree = 1 := by
  have hd : (C (4 : ℂ) * X).natDegree = 1 := natDegree_C_mul_X _ (by norm_num)
  rw [natDegree_sub_eq_right_of_natDegree_lt (by rw [hd]; simp), hd]

theorem factor_ne_zero : factor ≠ 0 := by
  rw [polynomial_factor, ne_eq, map_eq_zero_iff _ (RatFunc.algebraMap_injective ℂ)]
  intro he
  have h := factor_degree
  rw [he,natDegree_zero] at h
  omega

theorem factor_derivative : factor′ = -4 := by
  rw [polynomial_factor, FifthComplex.parameter_polynomial, derivative_sub, derivative_one,
    derivative_mul, derivative_C, derivative_X, zero_mul, zero_add, mul_one, zero_sub,
    map_neg, RatFunc.algebraMap_C]
  rw [map_ofNat]

theorem no_square_constant (u : K) (hu : u ≠ 0) (c : ℂ) :
    factor * u^2 ≠ algebraMap ℂ K c := by
  intro he
  have hc : c ≠ 0 := by
    intro hz
    rw [hz, map_zero] at he
    exact mul_ne_zero factor_ne_zero (pow_ne_zero 2 hu) he
  let p : ℂ[X] := 1 - C 4 * X
  have hp : p.natDegree = 1 := factor_degree
  have hpn : p ≠ 0 := by intro h; rw [h,natDegree_zero] at hp; omega
  have hd := (map_ne_zero_iff (algebraMap ℂ[X] K)
    (RatFunc.algebraMap_injective ℂ)).mpr u.denom_ne_zero
  have heq : p * u.num^2 = C c * u.denom^2 := by
    apply RatFunc.algebraMap_injective ℂ
    rw [map_mul, map_mul, map_pow, map_pow, RatFunc.algebraMap_C, ← RatFunc.algebraMap_eq_C]
    rw [polynomial_factor, ← RatFunc.num_div_denom u, div_pow, ← mul_div_assoc,
      div_eq_iff (pow_ne_zero 2 hd)] at he
    exact he
  have hdeg := congrArg natDegree heq
  rw [natDegree_mul hpn (pow_ne_zero _ (RatFunc.num_ne_zero hu)),
    natDegree_mul (C_ne_zero.mpr hc) (pow_ne_zero _ u.denom_ne_zero), hp,
    natDegree_C, natDegree_pow, natDegree_pow] at hdeg
  omega

theorem central_row (u : ℕ → ℂ) (hu : ∀ n, u n = (n.centralBinom : ℂ)) :
    factor • jet u 1 = (2 : K) • jet u 0 := by
  have hs : PowerSeries.map (Rat.castHom ℂ) seed = PowerSeries.mk u := by
    ext n
    simp [seed, hu]
  have ht : PowerSeries.map (Rat.castHom ℂ) (PowerSeries.derivative ℚ seed) =
      PowerSeries.derivative ℂ (PowerSeries.mk u) := by
    rw [← hs]
    ext n
    simp [PowerSeries.coeff_derivative]
  have he := congrArg (PowerSeries.map (Rat.castHom ℂ)) seed_differential
  rw [map_mul, map_mul, ht, hs, map_sub, map_one, map_mul, map_ofNat,
    PowerSeries.map_X, map_ofNat] at he
  have hx : algebraMap K L RatFunc.X = PrimeJet.emb PowerSeries.X := by
    rw [← RatFunc.algebraMap_X]
    change (((X : ℂ[X]) : K) : L) = _
    rw [← RatFunc.coe_coe, Polynomial.coe_X]
    rfl
  rw [Algebra.smul_def, Algebra.smul_def, factor, map_sub, map_one, map_mul,
    map_ofNat, hx, map_ofNat]
  have hv := congrArg PrimeJet.emb he
  simp only [map_mul, map_sub, map_one, map_ofNat] at hv
  exact hv

/-- Coordinate vector of the cyclic generator. -/
def generator : Fin 1 → K := Pi.single 0 1

theorem generator_relation {u : ℕ → ℂ} (hm : Least u 1)
    (hu : ∀ n, u n = (n.centralBinom : ℂ)) :
    factor • (connection hm).deriv generator = (2 : K) • generator := by
  have he : (coordinates hm generator).val = jet u 0 := by
    rw [coords_value, Fin.sum_univ_one]
    simp [generator]
  apply (coordinates hm).injective
  rw [map_smul, map_smul, coords_derivative]
  apply Subtype.ext
  change factor • ambient.deriv (coordinates hm generator).val =
    (2 : K) • (coordinates hm generator).val
  rw [he, deriv_jet]
  exact central_row u hu

end
end BinomialPowerSums.SeedJordanQuadratic
