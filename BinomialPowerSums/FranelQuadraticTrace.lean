import BinomialPowerSums.FranelTraceEquation
import BinomialPowerSums.FranelQuadraticSeries
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! # Quadratic transformations of the cubic Franel solutions

The primary generating series transforms by a rational factor on one branch.
For the normalized secondary series, an inhomogeneous term remains on each
branch. Adding the two equations to twice the pullback by the degree-two
substitution cancels this term and gives the weighted trace identity.
-/

namespace BinomialPowerSums.Franel.QuadraticPullback

open PowerSeries

noncomputable section

local notation "S" => PowerSeries ℚ
local notation "D" => derivative ℚ

/-- The self-adjoint second-order operator with leading coefficient `K`
and potential `R`. -/
def sturm (K R f : S) : S := D (K * D f) - R * f

/-- Pulling back the Franel operator multiplies its source by the derivative
of the substitution. The leading coefficient hypothesis does not divide by that
derivative and also accommodates substitutions of order two. -/
theorem pullback_operator (Z K f : S) (hZ : HasSubst Z)
    (hK : K * D Z = Z * (1 + Z) * (1 - 8 * Z)) :
    sturm K ((2 + 8*Z)*D Z) (subst Z f) =
      subst Z (sturm (X * (1+X) * (1-8*X)) (2+8*X) f) * D Z := by
  let e : S →ₐ[ℚ] S := substAlgHom hZ
  have he (w : S) : e w = subst Z w := congrFun (coe_substAlgHom hZ) w
  have heX : e X = Z := substAlgHom_X hZ
  have hk : K * D (subst Z f) = subst Z ((X * (1+X) * (1-8*X))* D f) := by
    rw [derivative_subst hZ]
    rw [← he ((X*(1+X)*(1-8*X))*D f)]
    simp only [map_mul, map_add, map_sub, map_one, map_ofNat, heX]
    rw [he (D f), ← hK]
    ring
  unfold sturm
  rw [hk, derivative_subst hZ, ← he (D ((X*(1+X)*(1-8*X))*D f) - (2+8*X)*f)]
  simp only [map_sub, map_mul, map_add, map_ofNat, heX]
  simp only [he]
  ring

/-- Multiplication by the gauge intertwines the two operators. Both hypotheses
are identities of power series, so no nonunit is inverted. -/
theorem gauge_operator (K R L Q h f : S)
    (hK : K*h^2 = 2*L) (hR : h * D (K * D h) = R*h^2-2*Q) :
    h * sturm K R (h*f) = 2*sturm L Q f := by
  have he : h * D (K * D (h*f)) =
      (h*D (K * D h))*f + D ((K*h^2) * D f) := by
    simp only [Derivation.leibniz, Derivation.leibniz_pow, map_add, smul_eq_mul, nsmul_eq_mul]
    ring
  unfold sturm
  rw [mul_sub, he, hK, hR]
  simp only [Derivation.leibniz, smul_eq_mul, show D (2 : S) = 0 from (D).map_natCast 2]
  ring

/-- The inhomogeneous equation on each branch of the quadratic correspondence. -/
theorem branch_equation (Z K L Q h g f : S) (hZ : HasSubst Z)
    (hK : K*D Z = Z*(1+Z)*(1-8*Z))
    (hgauge : K*h^2 = 2*L)
    (hpotential : h * D (K * D h) = (2+8*Z)*D Z*h^2-2*Q)
    (hinv : h*g = 1)
    (hf : sturm (X*(1+X)*(1-8*X)) (2+8*X) f = 1) :
    2*sturm L Q (g*subst Z f) = h*D Z := by
  rw [← gauge_operator K _ L Q h _ hgauge hpotential, ← mul_assoc h g, hinv, one_mul,
    pullback_operator Z K f hZ hK, hf, ← coe_substAlgHom hZ, map_one, one_mul]

/-- The sources of the two conjugate branches cancel twice the source of
the quadratic pullback. Their weighted sum solves the homogeneous equation. -/
theorem trace_homogeneous (K R f g k a b c : S)
    (hf : 2*sturm K R f = a) (hg : 2*sturm K R g = b)
    (hk : sturm K R k = c) (ht : a+b+4*c = 0) :
    sturm K R (f+g+2*k) = 0 := by
  have he : sturm K R (f+g+2*k) = sturm K R f + sturm K R g + 2*sturm K R k := by
    simp only [sturm, map_add, Derivation.leibniz, smul_eq_mul,
      show D (2 : S) = 0 from (D).map_natCast 2, map_zero]
    ring
  rw [he]
  have hz : (2 : S) * (sturm K R f + sturm K R g + 2*sturm K R k) = 0 := by
    linear_combination hf + hg + 4 * hk + ht
  exact (mul_eq_zero.mp hz).resolve_left (fun h ↦ by
    have h0 := congrArg (constantCoeff (R := ℚ)) h
    rw [map_ofNat, map_zero] at h0
    norm_num at h0)

end

end BinomialPowerSums.Franel.QuadraticPullback

namespace BinomialPowerSums.Franel

open PowerSeries QuadraticSeries QuadraticPullback
noncomputable section
local notation "D" => PowerSeries.derivative ℚ

private theorem constant_primary_subst (Z : Series) (hz : constantCoeff Z = 0) :
    constantCoeff (subst Z primarySeries) = 1 := by
  have hf : constantCoeff (primarySeries - 1) = 0 := by
    rw [map_sub, map_one, ← coeff_zero_eq_constantCoeff_apply, primarySeries, coeff_mk]
    simp
  have ha : HasSubst Z := HasSubst.of_constantCoeff_zero hz
  have he := constantCoeff_subst_eq_zero hz (primarySeries-1) hf
  have hone : subst Z (1 : Series) = 1 := by rw [← coe_substAlgHom ha, map_one]
  rw [subst_sub ha, hone, map_sub, map_one] at he
  exact sub_eq_zero.mp he

/-- The primary Franel generating series transforms on the quadratic
correspondence by the gauge (1+4X)/(1+2X). -/
theorem primary_quadratic_transformation :
    subst A primarySeries = h * subst B primarySeries := by
  let Q := (2+8*B)*D B
  let U := subst A primarySeries
  let V := subst B primarySeries
  have ha : constantCoeff A = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, A, QuadraticSeries.cast, coeff_map,
      coeff_zero_eq_constantCoeff_apply, Quadratic.constant_a, map_zero]
  have hb : constantCoeff B = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, B, QuadraticSeries.cast, coeff_map,
      coeff_zero_eq_constantCoeff_apply, Quadratic.constant_b, map_zero]
  have hg : constantCoeff g = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, g, QuadraticSeries.cast, coeff_map,
      coeff_zero_eq_constantCoeff_apply, Quadratic.constant_wa, map_one]
  have ha' : HasSubst A := HasSubst.of_constantCoeff_zero ha
  have hb' : HasSubst B := HasSubst.of_constantCoeff_zero hb
  have hraw : sturm (X*(1+X)*(1-8*X)) (2+8*X) primarySeries = 0 := by
    unfold sturm
    rw [mul_assoc (X : Series) (1+X), ← parameterPolynomial, primary_self_adjoint, sub_self]
  have hpullA : sturm KA ((2+8*A)*D A) U = 0 := by
    rw [show U = subst A primarySeries from rfl, pullback_operator A KA _ ha' A_branch.1, hraw,
      ← coe_substAlgHom ha', map_zero, zero_mul]
  have hpullB : sturm KB Q V = 0 := by
    change sturm KB ((2+8*B)*D B) (subst B primarySeries) = 0
    rw [pullback_operator B KB _ hb' B_leading, hraw, ← coe_substAlgHom hb', map_zero, zero_mul]
  have hscaled := gauge_operator KA _ KB Q h (g*U) A_branch.2.1 A_branch.2.2
  have hhg : h*g = 1 := by rw [mul_comm, gauges_inverse]
  rw [← mul_assoc h g, hhg, one_mul, hpullA, mul_zero] at hscaled
  have htwo : (2 : Series) ≠ 0 := by
    intro he
    have h0 := congrArg (constantCoeff (R := ℚ)) he
    rw [map_ofNat, map_zero] at h0
    norm_num at h0
  have hu := (mul_eq_zero.mp hscaled.symm).resolve_left htwo
  have hzero : constantCoeff (g*U - V) = 0 := by
    rw [map_sub, map_mul, hg, constant_primary_subst A ha, constant_primary_subst B hb]
    norm_num
  have he : D (KB*D (g*U-V)) = Q*(g*U-V) := by
    have e1 := sub_eq_zero.mp (show D (KB*D (g*U))-Q*(g*U)=0 from hu)
    have e2 := sub_eq_zero.mp (show D (KB*D V)-Q*V=0 from hpullB)
    rw [map_sub, mul_sub, map_sub, e1, e2, mul_sub]
  have ht := self_adjoint_zero_of_constant_zero KB Q (g*U-V) KB_constant KB_linear hzero he
  change U = h * V
  rw [← sub_eq_zero.mp ht, ← mul_assoc, hhg, one_mul]

/-- The inhomogeneous source of the normalized secondary Franel series. -/
private theorem secondary_sturm :
    sturm (X*(1+X)*(1-8*X)) (2+8*X) secondarySeries = 1 := by
  rw [sturm, mul_assoc (X:Series) (1+X) (1-8*X)]
  change D (X * parameterPolynomial * D secondarySeries) - (2+8*X)*secondarySeries = 1
  rw [secondary_self_adjoint]
  ring

/-- The normalized secondary Franel solution satisfies the quadratic
weighted trace identity with integral coordinate series. -/
theorem secondary_quadratic_trace :
    g * secondarySeries.subst A + h * secondarySeries.subst J +
      2 * secondarySeries.subst B = 0 := by
  have zA : constantCoeff A = 0 := by
    change ((constantCoeff Quadratic.a : ℤ) : ℚ) = 0
    simp
  have zJ : constantCoeff J = 0 := by
    change ((constantCoeff Quadratic.j : ℤ) : ℚ) = 0
    simp
  have zB : constantCoeff B = 0 := by
    change ((constantCoeff Quadratic.b : ℤ) : ℚ) = 0
    simp
  let R : Series := (2+8*B)*D B
  have hzA := HasSubst.of_constantCoeff_zero zA
  have hzJ := HasSubst.of_constantCoeff_zero zJ
  have hzB := HasSubst.of_constantCoeff_zero zB
  have eA := branch_equation A KA KB R h g secondarySeries hzA A_branch.1 A_branch.2.1
    A_branch.2.2 (by rw [mul_comm, gauges_inverse]) secondary_sturm
  have eJ := branch_equation J KJ KB R g h secondarySeries hzJ J_branch.1 J_branch.2.1
    J_branch.2.2 gauges_inverse secondary_sturm
  have eB : sturm KB R (secondarySeries.subst B) = D B := by
    rw [show R = (2+8*B)*D B from rfl, pullback_operator B KB secondarySeries hzB B_leading,
      secondary_sturm, ← coe_substAlgHom hzB, map_one, one_mul]
  have eW := trace_homogeneous _ _ _ _ _ _ _ _ eA eJ eB trace_derivative
  apply self_adjoint_zero_of_constant_zero KB R _ KB_constant KB_linear
  · have hv : constantCoeff secondarySeries = 0 := by
      rw [← coeff_zero_eq_constantCoeff]
      simp [secondarySeries]
    have hz (Z : Series) (hz : Z.constantCoeff = 0) :
        PowerSeries.constantCoeff (secondarySeries.subst Z) = 0 :=
      constantCoeff_subst_eq_zero hz _ hv
    simp only [map_add, map_mul, hz A zA, hz J zJ, hz B zB, mul_zero, add_zero]
  · exact sub_eq_zero.mp eW

end
end BinomialPowerSums.Franel
