import BinomialPowerSums.OrdinaryCriticalLattice

/-!
# Polynomial descent for unramified elements

A rational function regular at every finite point has constant
denominator. In a differential extension with unchanged constants,
an element killed by an iterate of the derivative is a polynomial
over the constants.
-/

namespace BinomialPowerSums.SeedGalois

open Polynomial PrimeJet
open FifthComplex (K)
open scoped Differential RatFunc PowerSeries
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] FifthComplex.parameter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

theorem polynomial_of_regular (a : K)
    (h : ∀ c : ℂ, ∃ p : PowerSeries ℂ, PrimeJet.emb p = place c a) :
    ∃ p : Polynomial ℂ, algebraMap (Polynomial ℂ) K p = a := by
  have hd : a.denom.degree = 0 := by
    by_contra hne
    obtain ⟨c,hc⟩ := IsAlgClosed.exists_root a.denom hne
    exact Critical.regular_denominator (z:=c) a (h c) hc
  have hd' : a.denom = 1 := eq_one_of_monic_natDegree_zero a.monic_denom
    (natDegree_eq_of_degree_eq_some hd)
  refine ⟨a.num,?_⟩
  have he := a.num_div_denom
  rwa [hd',map_one,div_one] at he

private theorem integrate (p : Polynomial ℂ) : ∃ q : Polynomial ℂ, derivative q = p := by
  refine ⟨∑ n ∈ p.support, monomial (n+1) (p.coeff n / (n+1 : ℂ)),?_⟩
  rw [map_sum]
  calc
    _ = ∑ n ∈ p.support, C (p.coeff n) * X^n := by
      apply Finset.sum_congr rfl
      intro n _
      rw [derivative_monomial_succ,div_mul_cancel₀ _ (by exact_mod_cast Nat.succ_ne_zero n),
        C_mul_X_pow_eq_monomial]
    _ = p := p.as_sum_support_C_mul_X_pow.symm

variable {U : Type} [Field U] [Algebra K U] [Differential U] [DifferentialAlgebra K U]
    (hc : ∀ x : U, x′ = 0 → ∃ c : ℂ, x = algebraMap K U (algebraMap ℂ K c))
include hc

theorem polynomial_of_nilpotent_deriv (x : U) (k : ℕ) (h : Differential.deriv^[k] x = 0) :
    ∃ p : Polynomial ℂ, algebraMap K U (algebraMap (Polynomial ℂ) K p) = x := by
  induction k generalizing x with
  | zero =>
    rw [Function.iterate_zero_apply] at h
    exact ⟨0,by rw [map_zero,map_zero,h]⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply] at h
    obtain ⟨p,hp⟩ := ih x′ h
    obtain ⟨q,hq⟩ := integrate p
    have he : (x - algebraMap K U (algebraMap (Polynomial ℂ) K q))′ = 0 := by
      rw [map_sub,deriv_algebraMap,FifthComplex.parameter_polynomial,hq,hp,sub_self]
    obtain ⟨c,hc⟩ := hc _ he
    refine ⟨C c + q,?_⟩
    rw [map_add,map_add,RatFunc.algebraMap_C,← RatFunc.algebraMap_eq_C,← hc,sub_add_cancel]

theorem base_of_nilpotent_deriv (x : U) (k : ℕ) (h : Differential.deriv^[k] x = 0) :
    ∃ a : K, algebraMap K U a = x := by
  obtain ⟨p,hp⟩ := polynomial_of_nilpotent_deriv hc x k h
  exact ⟨_,hp⟩

end
end BinomialPowerSums.SeedGalois
