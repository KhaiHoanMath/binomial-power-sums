import BinomialPowerSums.SeedRamifiedVariation
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! # Finite translation orbits of rational functions in a logarithm

A rational function whose translates have a common denominator must
be polynomial. A pole would give infinitely many distinct roots of
that denominator in an algebraic closure of the coefficient field.
-/

namespace BinomialPowerSums.GeometricObstruction.Ramified

open Polynomial
open scoped Polynomial RatFunc
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
variable {K F : Type*} [Field K] [Field F] [CharZero F] [Algebra K (RatFunc F)]
  {σ : RatFunc F ≃ₐ[K] RatFunc F}

local notation "ι" => (algebraMap (Polynomial F) (RatFunc F))
local notation "cF" => (algebraMap F (RatFunc F))
local notation "T" => (RatFunc.X : RatFunc F)

private theorem translate_comp (hc : ∀ a : F, σ (cF a) = cF a)
    (hx : σ T = T + 1) (k : ℕ) (p : F[X]) :
    (σ ^ k) (ι p) = ι (p.comp (X + C (k : F))) := by
  have hc' (a : F) : (σ ^ k) (cF a) = cF a := by
    rw [AlgEquiv.coe_pow,Function.iterate_fixed (hc a)]
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [add_comp,map_add,map_add,map_add,hp,hq]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial,mul_comp,C_comp,pow_comp,X_comp,
      map_mul,map_pow,RatFunc.algebraMap_C,RatFunc.algebraMap_X,map_mul,map_pow,
      translate_pow hx,map_mul,map_pow,map_add,RatFunc.algebraMap_C,RatFunc.algebraMap_X,
      RatFunc.algebraMap_C]
    change (σ ^ k) (cF a) * _ = cF a * (T + cF (k : F)) ^ n
    rw [hc',map_natCast]

private theorem unit_of_translates {p q : F[X]} (hp : p ≠ 0) (hq : q.Monic)
    (h : ∀ k : ℕ, q ∣ p.comp (X + C (k : F))) : q = 1 := by
  by_cases hd : q.degree = 0
  · have hn : q.natDegree = 0 :=
      WithBot.coe_eq_coe.mp ((degree_eq_natDegree hq.ne_zero).symm.trans hd)
    rw [q.eq_C_of_degree_eq_zero hd]
    rw [← hn,← Polynomial.leadingCoeff,hq.leadingCoeff,map_one]
  let ρ := algebraMap F (AlgebraicClosure F)
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_root (q.map ρ)
    (by rw [degree_map_eq_of_injective ρ.injective]; exact hd)
  have hz : aeval a q = 0 := by rw [aeval_def,eval₂_eq_eval_map]; exact ha
  have hor (k : ℕ) : aeval (a+k) p = 0 := by
    have hm := Polynomial.aeval_dvd (x := a) (h k)
    rw [hz,zero_dvd_iff,aeval_comp,map_add,aeval_X,aeval_C,map_natCast] at hm
    exact hm
  apply False.elim
  apply (Polynomial.map_ne_zero_iff ρ.injective).mpr hp
  apply Polynomial.eq_zero_of_infinite_isRoot
  have hi : Function.Injective (fun k : ℕ => a+k) :=
    fun _ _ h => Nat.cast_injective (add_left_cancel h)
  refine (Set.infinite_range_of_injective hi).mono ?_
  rintro _ ⟨k,rfl⟩
  change (p.map ρ).eval (a+k) = 0
  rw [eval_map]
  exact hor k

/-- Only polynomials can have a common denominator for all inverse translates. -/
theorem polynomial_of_denominator (hc : ∀ a : F, σ (cF a) = cF a)
    (hx : σ T = T + 1) {p : F[X]} (hp : p ≠ 0) (y : RatFunc F)
    (h : ∀ k : ℕ, ∃ q : F[X], ι p * (σ ^ k).symm y = ι q) :
    ∃ q : F[X], y = ι q := by
  have hd : y.denom = 1 := by
    apply unit_of_translates hp (RatFunc.monic_denom y)
    intro k
    obtain ⟨q,hq⟩ := h k
    have he := congrArg (σ ^ k) hq
    rw [map_mul,AlgEquiv.apply_symm_apply,translate_comp hc hx,translate_comp hc hx] at he
    have hn : ι (p.comp (X + C (k : F))) ≠ 0 := by
      rw [← translate_comp hc hx]
      exact (map_ne_zero_iff _ (σ ^ k).injective).mpr (RatFunc.algebraMap_ne_zero hp)
    have hy : y = ι (q.comp (X + C (k : F))) / ι (p.comp (X + C (k : F))) :=
      (eq_div_iff hn).mpr ((mul_comm _ _).trans he)
    rw [hy]
    exact RatFunc.denom_div_dvd _ _
  refine ⟨y.num,?_⟩
  simpa only [hd,map_one,div_one] using (RatFunc.num_div_denom y).symm

end
end BinomialPowerSums.GeometricObstruction.Ramified
