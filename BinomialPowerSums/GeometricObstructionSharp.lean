import BinomialPowerSums.GeometricObstructionEuler
import BinomialPowerSums.GeometricObstructionSeeds

/-! # Exact normalized residue bounds for the ordinary quartic and fifth power

The Euler derivatives of the identity class provide lattices attaining
the lower bounds forced by the two Frobenius logarithms.
-/

namespace BinomialPowerSums.GeometricObstruction

open QuarticJet QuarticJet.Frobenius PrimeJet PeriodSubquotient RelativePeriodAlgebra
open DifferentialBound DifferentialEquation HarmonicPeriods FrobeniusVariations Polynomial
open scoped Differential PowerSeries LaurentSeries RatFunc Polynomial
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance 2000] Semiring.toNatAlgebra AddCommMonoid.nat_isScalarTower
attribute [local instance] rationalParameter baseAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000
local notation "QK" => RatFunc ℚ
local notation "z" => (RatFunc.X : QK)
local notation "incQ" => (algebraMap ℚ[X] QK)

variable {V : Type} [AddCommGroup V] [Module QK V] {D : Connection QK V} {v : V}

/-- Clear a polynomial unit in an Euler equation on a cyclic generator. -/
theorem residueBound_of_equation {d : ℕ} (hd : 0 < d) (hc : D.cyclic v = ⊤)
    (A : ℚ[X]) (hA : A.eval 0 ≠ 0) (B : Fin d → ℚ[X])
    (he : incQ A • (euler D)^[d] v =
      z • (∑ i, incQ (B i) • (euler D)^[i.val] v)) : ResidueBound D d := by
  let p : ℂ⟦X⟧ := A.map (Rat.castHom ℂ)
  have hp : PowerSeries.constantCoeff p ≠ 0 := by
    rw [← Polynomial.coeff_zero_eq_eval_zero] at hA
    simpa only [p,Polynomial.constantCoeff_coe,Polynomial.coeff_map,
      map_ne_zero_iff _ (Rat.castHom ℂ).injective] using hA
  have hA' : incQ A ≠ 0 := (map_ne_zero_iff _ (RatFunc.algebraMap_injective ℚ)).mpr
    (fun h => hA (by rw [h,eval_zero]))
  have hr : Regular (incQ A)⁻¹ := by
    refine ⟨p⁻¹,?_⟩
    rw [map_inv₀,baseMap_polynomial]
    apply inv_eq_of_mul_eq_one_right
    rw [← map_mul,PowerSeries.mul_inv_cancel p hp,map_one]
  apply residueBound_of_cyclic hd hc
  let w := ∑ i, incQ (B i) • frame D v d i
  have hw : w ∈ lattice (frame D v d) :=
    ⟨fun i => incQ (B i),fun i => ⟨_,baseMap_polynomial (B i)⟩,rfl⟩
  refine ⟨(incQ A)⁻¹ • w,lattice_smul hw hr,?_⟩
  rw [smul_comm z, show z • w = incQ A • (euler D)^[d] v from he.symm,smul_smul,
    inv_mul_cancel₀ hA',one_smul]

private theorem quartic_equation
    (he : ∑ i, QuarticJet.Frobenius.rationalOperator i • (D.deriv^[i.val]) v = 0) :
    incQ (1-12*X-64*X^2) • (euler D)^[3] v =
      z • (∑ i : Fin 3, incQ (![2+60*X,10+188*X,18+192*X] i) • (euler D)^[i.val] v) := by
  rw [← sub_eq_zero,← he]
  simp only [Fin.sum_univ_three,Fin.sum_univ_four,QuarticJet.Frobenius.rationalOperator,
    polynomialOperator,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    Matrix.cons_val_three,Fin.val_zero,Fin.val_one,show (2 : Fin 3).val = 2 by rfl,
    show (2 : Fin 4).val = 2 by rfl,show (3 : Fin 4).val = 3 by rfl,
    map_one,map_mul,map_pow,map_ofNat,map_add,map_sub,map_neg,RatFunc.algebraMap_X,
    Function.iterate_succ_apply',Function.iterate_zero_apply,euler,D.leibniz,
    show Differential.deriv z = 1 from rationalParameter_X,one_smul]
  trace_state
  module

/-- A lattice realizing the least normalized origin bound of the
ordinary quartic, together with its optimality. -/
theorem quartic_least_residue_bound :
    IsLeast {b | ResidueBound (scalarOperatorConnection
      (differentialCoefficients QuarticJet.Frobenius.rationalOperator)) b} 3 := by
  refine ⟨?_,fun _ hb => quartic_residue_lower_bound hb (.refl _)⟩
  exact residueBound_of_equation (by decide : 0 < 3) (generator_cyclic _)
    (1-12*X-64*X^2) (by norm_num) ![2+60*X,10+188*X,18+192*X]
    (quartic_equation (generator_equation QuarticJet.Frobenius.rationalOperator))

private def fifthLeading : ℚ[X] := (4*X-7)^2*(32*X-1)*(X^2-11*X-1)

private def fifthTail : Fin 4 → ℚ[X] :=
  ![98+15736*X-3808*X^2+2944*X^3-512*X^4,
    637+66094*X-30072*X^2+12896*X^3-2048*X^4,
    1638+102261*X-72568*X^2+23024*X^3-3072*X^4,
    2002+68044*X-68712*X^2+20256*X^3-2048*X^4]

private theorem fifth_equation
    (he : ∑ i, FifthFrobenius.rationalOperator i • (D.deriv^[i.val]) v = 0) :
    incQ fifthLeading • (euler D)^[4] v =
      z • (∑ i : Fin 4, incQ (fifthTail i) • (euler D)^[i.val] v) := by
  rw [← sub_eq_zero,← he]
  simp [Fin.sum_univ_succ,FifthFrobenius.rationalOperator,FifthLocal.ordinaryPolynomials,
    fifthLeading,fifthTail,Function.iterate_succ_apply',euler,D.leibniz,
    show Differential.deriv z = 1 from rationalParameter_X]
  trace_state
  module

/-- Exact least normalized origin bound of the ordinary fifth power. -/
theorem fifth_least_residue_bound :
    IsLeast {b | ResidueBound (scalarOperatorConnection
      (differentialCoefficients FifthFrobenius.rationalOperator)) b} 4 := by
  refine ⟨?_,fun _ hb => fifth_residue_lower_bound hb (.refl _)⟩
  exact residueBound_of_equation (by decide : 0 < 4) (generator_cyclic _)
    fifthLeading (by norm_num [fifthLeading]) fifthTail
    (fifth_equation (generator_equation FifthFrobenius.rationalOperator))

end
end BinomialPowerSums.GeometricObstruction
