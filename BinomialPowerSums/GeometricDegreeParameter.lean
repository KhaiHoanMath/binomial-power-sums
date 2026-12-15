import BinomialPowerSums.GeometricDegreeOne

/-! # Restricted Euler derivation on a positive-characteristic parameter field

For the Euler derivation on k(z) in characteristic p, the pth iterate
is the Euler derivation itself. Every formally smooth chart over this
field admits a lift, and the Cartan contraction on relative one-forms
is therefore available on every such chart.
-/

namespace BinomialPowerSums.GeometricObstruction.Ramified.Arithmetic

open QuarticJet QuarticJet.Frobenius PrimeJet CompanionJets PeriodSubquotient RelativePeriodAlgebra
open Filter
open scoped Differential PowerSeries LaurentSeries RatFunc Polynomial
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] rationalParameter baseAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000
local notation "QK" => RatFunc ℚ

open KaehlerLie KaehlerDifferential
open scoped KaehlerDifferential

namespace Parameter

variable {p : ℕ} (k : Type) [Field k]

local notation "F" => RatFunc k
local notation "t" => (RatFunc.X : F)
local notation "inc" => (algebraMap (Polynomial k) F)

private theorem frac_etale : Algebra.FormallyEtale (Polynomial k) F :=
  Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors (Polynomial k))

@[instance_reducible] def differential : Differential F := by
  let := frac_etale k
  exact ⟨(t • liftEtale F (Polynomial.derivative' (R := k))).restrictScalars ℤ⟩

attribute [local instance] differential

theorem polynomial (f : Polynomial k) : (inc f)′ = t * inc f.derivative := by
  let := frac_etale k
  change t * liftEtale F (Polynomial.derivative' (R := k)) (inc f) = _
  rw [liftEtale_algebraMap,Polynomial.derivative'_apply]

theorem restricted [CharP k p] (hp : p.Prime) : Restricted F p := by
  have hchar : (p : F) = 0 := by
    rw [← map_natCast (algebraMap k F),CharP.cast_eq_zero k p,map_zero]
  refine ⟨hp,hchar,?_⟩
  let T := (Differential.deriv : Derivation ℤ F F).toLinearMap.toAddMonoidHom
  have hT (a b : F) : T (a*b) = T a * b + a * T b := by
    change (a*b)′ = a′ * b + a * b′
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,mul_comm b,add_comm]
  have hh (a : F) : p • a = 0 := by rw [nsmul_eq_mul,hchar,zero_mul]
  let C := curvature T p
  have prod (a b : F) : C (a*b) = C a * b + a * C b := by
    unfold C
    rw [curvature_apply,curvature_apply,curvature_apply,hT,
      prime_action T T (· * ·) hT hp hh,sub_mul,mul_sub]
    abel
  have hx : C t = 0 := by
    have ht : T t = t := by
      change t′ = t
      rw [← RatFunc.algebraMap_X,polynomial,Polynomial.derivative_X,map_one,mul_one,
        RatFunc.algebraMap_X]
    have he (n : ℕ) : T^[n] t = t := by
      induction n with
      | zero => rfl
      | succ n ih => rw [Function.iterate_succ_apply',ih,ht]
    exact sub_eq_zero.mpr (ht.trans (he p).symm)
  have hpoly (f : Polynomial k) : C (inc f) = 0 := by
    induction f using Polynomial.induction_on with
    | C a =>
      have h : T (inc (Polynomial.C a)) = 0 := by
        change (inc (Polynomial.C a))′ = 0
        rw [polynomial,Polynomial.derivative_C,map_zero,mul_zero]
      obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne_zero
      have hz (n : ℕ) : T^[n] 0 = 0 := by
        induction n with
        | zero => rfl
        | succ n ih => rw [Function.iterate_succ_apply',ih,map_zero]
      unfold C
      rw [curvature_apply,hn,Function.iterate_succ_apply,h,hz,sub_self]
    | add f g hf hg => rw [map_add,map_add,hf,hg,add_zero]
    | monomial n a ih =>
      rw [pow_succ,← mul_assoc,map_mul,RatFunc.algebraMap_X,prod,ih,hx,mul_zero,zero_mul,zero_add]
  intro a
  suffices C a = 0 from (sub_eq_zero.mp this).symm
  induction a using RatFunc.induction_on with
  | f f g hg =>
    have hne := RatFunc.algebraMap_ne_zero hg
    have he := prod (inc f / inc g) (inc g)
    rw [div_mul_cancel₀ _ hne,hpoly,hpoly,mul_zero,add_zero] at he
    exact (mul_eq_zero.mp he.symm).resolve_right hne

/-- A lift on every smooth affine chart in characteristic p. -/
theorem chart [CharP k p] (hp : p.Prime)
    (A : Type) [CommRing A] [Algebra F A] [Algebra.FormallySmooth F A] :
    ∃ P : Lift F A, ∃ I : Ω[A⁄F] →ₗ[A] A,
      (∀ a, I (D F A a) = curvature P.functions.deriv p a) ∧
      ∀ u : Ω[A⁄F], Submodule.span A {u} = ⊤ →
        ∀ w, curvature P.lie p w = D F A (I w) := by
  obtain ⟨δ,hδ⟩ := SmoothParameterLift.exists_derivation F A
  let P : Lift F A := ⟨δ,hδ⟩
  have h := restricted k hp
  exact ⟨P,h.contract P,h.contract_D P,h.lie_exact P⟩

end Parameter

end
end BinomialPowerSums.GeometricObstruction.Ramified.Arithmetic
