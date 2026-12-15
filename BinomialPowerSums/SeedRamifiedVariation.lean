import BinomialPowerSums.MiddleConstituent

/-! # Rational functions with nilpotent translation variation

In characteristic zero, if the `b`th difference of a rational function
vanishes for a nonzero integral step, it is a polynomial of degree below
`b`. We first identify fixed functions from the infinitely many translates
of a point, then remove one leading monomial at a time.
-/

namespace BinomialPowerSums.GeometricObstruction.Ramified

open PeriodSubquotient Polynomial
open scoped Polynomial RatFunc
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
variable {K F : Type*} [Field K] [Field F] [CharZero F] [Algebra K (RatFunc F)]
  {σ : RatFunc F ≃ₐ[K] RatFunc F}

local notation "ι" => (algebraMap (Polynomial F) (RatFunc F))
local notation "cF" => (algebraMap F (RatFunc F))
local notation "T" => (RatFunc.X : RatFunc F)

theorem translate_pow (hx : σ T = T + 1) (k : ℕ) :
    (σ ^ k) T = T + k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,AlgEquiv.mul_apply,hx,map_add,map_one,ih,Nat.cast_succ,add_assoc]

private theorem translate_polynomial (hc : ∀ a : F, σ (cF a) = cF a)
    (p : F[X]) (k : ℕ) :
    (p.map cF).eval ((σ ^ k) T) = (σ ^ k) (ι p) := by
  have hc' (a : F) : (σ ^ k) (cF a) = cF a := by
    rw [AlgEquiv.coe_pow,Function.iterate_fixed (hc a)]
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [Polynomial.map_add,eval_add,hp,hq,map_add,map_add]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial,Polynomial.map_mul,Polynomial.map_pow,
      Polynomial.map_C,Polynomial.map_X,eval_mul,eval_C,eval_pow,eval_X,
      map_mul,map_pow,RatFunc.algebraMap_C,RatFunc.algebraMap_X,map_mul,map_pow]
    rw [show RatFunc.C a = cF a by rfl,hc']

theorem translate_fixed {m : ℕ} (hm : 0 < m)
    (hc : ∀ a : F, σ (cF a) = cF a) (hx : σ T = T + 1)
    (y : RatFunc F) (hy : (σ ^ m) y = y) : ∃ a : F, y = cF a := by
  obtain ⟨p,q,hq,he⟩ : ∃ p q : F[X], q ≠ 0 ∧ ι p = y * ι q := by
    clear hy
    induction y using RatFunc.induction_on with
    | f p q hq =>
      exact ⟨p,q,hq, (div_mul_cancel₀ _ ((map_ne_zero_iff _
        (RatFunc.algebraMap_injective F)).mpr hq)).symm⟩
  let orbit (k : ℕ) := (σ ^ (m*k)) T
  have hi : Function.Injective orbit := by
    intro k l h
    unfold orbit at h
    rw [translate_pow hx,translate_pow hx,add_right_inj] at h
    exact Nat.eq_of_mul_eq_mul_left hm (by exact_mod_cast h)
  have hz : p.map cF - C y * q.map cF = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    refine (Set.infinite_range_of_injective hi).mono ?_
    rintro _ ⟨k,rfl⟩
    have hk : (σ ^ (m*k)) y = y := by
      rw [pow_mul,AlgEquiv.coe_pow,Function.iterate_fixed hy]
    change (p.map cF - C y * q.map cF).eval ((σ ^ (m*k)) T) = 0
    rw [eval_sub,eval_mul,eval_C,translate_polynomial hc,translate_polynomial hc,
      he,map_mul,hk,sub_self]
  have heq := congrArg (fun u : (RatFunc F)[X] => u.coeff q.natDegree) (sub_eq_zero.mp hz)
  simp only [coeff_map,coeff_C_mul] at heq
  refine ⟨p.coeff q.natDegree/q.coeff q.natDegree,?_⟩
  rw [map_div₀,heq,mul_div_cancel_right₀ _ ((map_ne_zero_iff _ (cF).injective).mpr
    (show q.coeff q.natDegree ≠ 0 from leadingCoeff_ne_zero.mpr hq))]

omit [CharZero F] in
private theorem variation_sub (σ : RatFunc F ≃ₐ[K] RatFunc F) (p q : RatFunc F) (k : ℕ) :
    (variation σ)^[k] (p-q) = (variation σ)^[k] p - (variation σ)^[k] q := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [Function.iterate_succ_apply',ih,variation,map_sub]
    ring

omit [CharZero F] in
private theorem monomial_variation {m : ℕ}
    (hc : ∀ a : F, σ (cF a) = cF a) (hx : σ T = T + 1) (a : F) (k : ℕ) :
    (variation (σ ^ m))^[k] (cF a * T^k) = m^k * (cF a * (k.factorial : RatFunc F)) := by
  have ht : (variation σ)^[k] (cF a * T^k) = cF a * k.factorial := by
    simpa [ite_mul] using variation_log_series hx
      (fun i => if i = k then cF a else 0) k (fun i _ => by split <;> simp only [hc,map_zero])
  have hz : (variation σ)^[k+1] (cF a * T^k) = 0 := by
    rw [Function.iterate_succ_apply',ht,variation,map_mul,hc,map_natCast,sub_self]
  rw [variation_power_top hz,ht]

theorem polynomial_of_variation {m b : ℕ} (hm : 0 < m)
    (hc : ∀ a : F, σ (cF a) = cF a) (hx : σ T = T + 1)
    (y : RatFunc F) (hy : (variation (σ ^ m))^[b] y = 0) :
    ∃ p : F[X], y = ι p ∧ ∀ k, b ≤ k → p.coeff k = 0 := by
  induction b generalizing y with
  | zero => exact ⟨0,by simpa using hy,by simp⟩
  | succ b ih =>
    rw [Function.iterate_succ_apply',variation,sub_eq_zero] at hy
    obtain ⟨a,ha⟩ := translate_fixed hm hc hx _ hy
    let d := a/((m : F)^b*b.factorial)
    have h : (variation (σ ^ m))^[b] (y - cF d * T^b) = 0 := by
      rw [variation_sub,ha,monomial_variation hc hx]
      unfold d
      rw [map_div₀,map_mul,map_pow,map_natCast,map_natCast]
      have h1 : (m : RatFunc F) ≠ 0 := by exact_mod_cast hm.ne'
      have h2 : (b.factorial : RatFunc F) ≠ 0 := by exact_mod_cast (Nat.factorial_pos b).ne'
      field_simp
      ring
    obtain ⟨p,hp,hdeg⟩ := ih _ h
    refine ⟨p+C d*X^b,?_,fun k hk => ?_⟩
    · rw [map_add,map_mul,map_pow,RatFunc.algebraMap_C,RatFunc.algebraMap_X,← hp]
      exact (sub_add_cancel y (cF d * T^b)).symm
    · rw [coeff_add,hdeg _ (by omega),coeff_C_mul,coeff_X_pow,if_neg (by omega),mul_zero,add_zero]

end
end BinomialPowerSums.GeometricObstruction.Ramified
