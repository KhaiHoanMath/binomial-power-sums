import BinomialPowerSums.FifthFrobeniusBlock

/-!
# Exact rational coefficients for the fifth-power alternating form

These identities use the ordinary coefficients of the certified AESZ 22
operator. The rational formulas are checked by field and ring identities.
-/

namespace BinomialPowerSums.FifthSymplectic

open RelativePeriodAlgebra
open scoped Differential
noncomputable section
set_option maxRecDepth 5000
set_option backward.isDefEq.respectTransparency false
attribute [local instance 2000] Ring.toIntAlgebra

variable {F : Type*} [Field F]

def denominator (z : F) : F := 4*z-7
def hNumerator (z : F) : F := z^3*(32*z-1)*(z^2-11*z-1)
def firstNumerator (z : F) : F :=
  z^2*(640*z^4-6992*z^3+12103*z^2+596*z-21)
def secondNumerator (z : F) : F :=
  2*z*(5120*z^5-55392*z^4+170772*z^3-168250*z^2-6258*z+147)
def kNumerator (z : F) : F :=
  z*(640*z^4-5152*z^3+12024*z^2+385*z-7)
def kFirstNumerator (z : F) : F :=
  7680*z^5-63616*z^4+192352*z^3-252504*z^2-5362*z+49

def h (z : F) : F := hNumerator z / denominator z
def first (z : F) : F := firstNumerator z / denominator z^2
def second (z : F) : F := secondNumerator z / denominator z^3
def k (z : F) : F := kNumerator z / denominator z^2
def kFirst (z : F) : F := kFirstNumerator z / denominator z^3

theorem leading_factor (z : F) : FifthLocal.ordinaryCoefficients z 4 =
    z*denominator z^2*hNumerator z := by
  simp [FifthLocal.ordinaryCoefficients,FifthLocal.ordinaryPolynomials,
    denominator,hNumerator]
  ring

theorem third_factor (z : F) : FifthLocal.ordinaryCoefficients z 3 =
    2*z*denominator z*firstNumerator z := by
  simp [FifthLocal.ordinaryCoefficients,FifthLocal.ordinaryPolynomials,
    denominator,firstNumerator]
  ring

theorem second_factor (z : F) : FifthLocal.ordinaryCoefficients z 2 =
    z*(secondNumerator z+kNumerator z*denominator z) := by
  simp [FifthLocal.ordinaryCoefficients,FifthLocal.ordinaryPolynomials,
    denominator,secondNumerator,kNumerator]
  ring

theorem first_factor (z : F) : FifthLocal.ordinaryCoefficients z 1 =
    z*kFirstNumerator z := by
  simp [FifthLocal.ordinaryCoefficients,FifthLocal.ordinaryPolynomials,kFirstNumerator]

theorem identity_three (z : F) (hd : denominator z ≠ 0) :
    2*first z*FifthLocal.ordinaryCoefficients z 4 =
      h z*FifthLocal.ordinaryCoefficients z 3 := by
  rw [leading_factor,third_factor]
  simp only [first,h]
  field_simp

theorem identity_two (z : F) (hd : denominator z ≠ 0) :
    (second z+k z)*FifthLocal.ordinaryCoefficients z 4 =
      h z*FifthLocal.ordinaryCoefficients z 2 := by
  rw [leading_factor,second_factor]
  simp only [second,k,h]
  field_simp

theorem identity_one (z : F) (hd : denominator z ≠ 0) :
    kFirst z*FifthLocal.ordinaryCoefficients z 4 =
      h z*FifthLocal.ordinaryCoefficients z 1 := by
  rw [leading_factor,first_factor]
  simp only [kFirst,h]
  field_simp

theorem denominator_ne_zero {z : F} (hp : FifthLocal.ordinaryCoefficients z 4 ≠ 0) :
    denominator z ≠ 0 := by
  intro hd
  apply hp
  rw [leading_factor,hd]
  ring

theorem h_ne_zero {z : F} (hp : FifthLocal.ordinaryCoefficients z 4 ≠ 0) : h z ≠ 0 := by
  have hn : hNumerator z ≠ 0 := by
    intro hn
    apply hp
    rw [leading_factor,hn,mul_zero]
  exact div_ne_zero hn (denominator_ne_zero hp)

variable [Differential F]

private theorem derivative_numeral (n : ℕ) [n.AtLeastTwo] :
    (ofNat(n) : F)′ = 0 := Derivation.map_natCast Differential.deriv n

theorem derivative_h {z : F} (hz : z′ = 1) (hd : denominator z ≠ 0) :
    (h z)′ = first z := by
  simp only [h,first,hNumerator,firstNumerator,denominator,
    Derivation.leibniz_div,Derivation.leibniz,Derivation.leibniz_pow,
    map_sub,derivative_numeral,Derivation.map_one_eq_zero,hz,smul_eq_mul,nsmul_eq_mul]
  change 4*z-7 ≠ 0 at hd
  field_simp
  ring

theorem derivative_first {z : F} (hz : z′ = 1) (hd : denominator z ≠ 0) :
    (first z)′ = second z := by
  simp only [first,second,firstNumerator,secondNumerator,denominator,
    Derivation.leibniz_div,Derivation.leibniz,Derivation.leibniz_pow,
    map_sub,map_add,derivative_numeral,hz,smul_eq_mul,nsmul_eq_mul]
  change 4*z-7 ≠ 0 at hd
  field_simp
  ring

theorem derivative_k {z : F} (hz : z′ = 1) (hd : denominator z ≠ 0) :
    (k z)′ = kFirst z := by
  simp only [k,kFirst,kNumerator,kFirstNumerator,denominator,
    Derivation.leibniz_div,Derivation.leibniz,Derivation.leibniz_pow,
    map_sub,map_add,derivative_numeral,hz,smul_eq_mul,nsmul_eq_mul]
  change 4*z-7 ≠ 0 at hd
  field_simp
  ring

end
end BinomialPowerSums.FifthSymplectic
