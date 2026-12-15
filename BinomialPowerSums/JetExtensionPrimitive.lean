import BinomialPowerSums.JetExtensionCubics
import Mathlib.RingTheory.Derivation.MapCoeffs

/-!
# Algebraic primitives descend

In characteristic zero a primitive algebraic over a differential field
with no new constants already belongs to that field. The coefficient of
degree one less than the degree of the minimal polynomial is the negative
of the trace. Differentiating the polynomial gives the required primitive
in the base field.
-/

namespace BinomialPowerSums.JetExtension

open Polynomial SeedGalois
open FifthComplex (K)
open scoped Differential RatFunc
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] FifthComplex.parameter
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 700000

section
variable {S E : Type} [Field S] [Field E] [CharZero S]
  [Differential S] [Differential E] [Algebra S E] [DifferentialAlgebra S E]

theorem primitive_trace {x : E} (hx : IsAlgebraic S x) (y : S)
    (hy : x′ = algebraMap S E y) : ∃ z : S, z′ = y := by
  let P := minpoly S x
  have hm : P.Monic := minpoly.monic hx.isIntegral
  have hn : 0 < P.natDegree := minpoly.natDegree_pos hx.isIntegral
  let Q := Differential.mapCoeffs P + C y * derivative P
  have hq : aeval x Q = 0 := by
    have he : aeval x P = 0 := minpoly.aeval S x
    have hd := Differential.deriv_aeval_eq x P
    rw [he,map_zero,hy] at hd
    unfold Q
    rw [map_add,map_mul,aeval_C,mul_comm (algebraMap S E y)]
    exact hd.symm
  have hz : Q = 0 := by
    by_contra hne
    have hle : P.natDegree ≤ Q.natDegree :=
      natDegree_le_of_dvd (minpoly.dvd S x hq) hne
    have hi : P.coeff Q.natDegree = 0 ∨ P.coeff Q.natDegree = 1 := by
      rcases hle.eq_or_lt with h|h
      · right; rw [← h,hm.coeff_natDegree]
      · left; exact coeff_eq_zero_of_natDegree_lt h
    have he : Q.coeff Q.natDegree = 0 := by
      unfold Q at *
      rw [coeff_add,Differential.coeff_mapCoeffs,coeff_C_mul,coeff_derivative,
        coeff_eq_zero_of_natDegree_lt (show P.natDegree < _ from Nat.lt_succ_of_le hle)]
      rcases hi with h|h <;> rw [h] <;> simp
    exact leadingCoeff_ne_zero.mpr hne he
  have he := congrArg (fun p : S[X] => p.coeff (P.natDegree-1)) hz
  change Q.coeff (P.natDegree-1) = _ at he
  unfold Q at he
  rw [coeff_add,Differential.coeff_mapCoeffs,coeff_C_mul,coeff_derivative,
    Nat.sub_add_cancel hn,hm.coeff_natDegree,one_mul,coeff_zero] at he
  have hne : (P.natDegree:S) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  refine ⟨-(P.coeff (P.natDegree-1)) / P.natDegree,?_⟩
  rw [Derivation.leibniz_div,map_neg,Derivation.map_natCast,smul_eq_mul,smul_eq_mul]
  field_simp
  rw [← Nat.cast_succ,show (P.natDegree-1).succ = P.natDegree by omega] at he
  rw [smul_zero,sub_zero]
  linear_combination -(P.natDegree:S) * he

end

end
end BinomialPowerSums.JetExtension
