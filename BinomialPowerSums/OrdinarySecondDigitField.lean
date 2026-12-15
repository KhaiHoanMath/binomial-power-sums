import BinomialPowerSums.OrdinarySecondDigitDirections
import BinomialPowerSums.OrdinarySecondDigitScalars
import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# Constant-field reduction for ordinary companion quotients

For any set of normalized ordinary companions, algebraic independence
of their rational formal series over `ℚ` suffices for independence over
the differential field of all ordinary and alternating seeds. The proof
transfers linear independence of the monomials. No uniform bound on
the degrees of the polynomials is needed.
-/

namespace BinomialPowerSums.Coincident.DigitTangent

open Finset MvPolynomial PrimeJet
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section

local notation "L" => LaurentSeries ℂ

variable {σ : Type*}

private theorem evaluated_monomials {x : σ → ℚ⟦X⟧} (hx : AlgebraicIndependent ℚ x) :
    LinearIndependent ℚ (fun m : σ →₀ ℕ ↦ aeval x (monomial m (1:ℚ))) := by
  have h := (basisMonomials σ ℚ).linearIndependent.map' (aeval x).toLinearMap
    (LinearMap.ker_eq_bot.mpr (algebraicIndependent_iff_injective_aeval.mp hx))
  rw [coe_basisMonomials] at h
  exact h

private theorem of_monomials {K A : Type*} [Field K] [CommRing A] [Algebra K A]
    {x : σ → A} (h : LinearIndependent K
      (fun m : σ →₀ ℕ ↦ aeval x (monomial m (1:K)))) : AlgebraicIndependent K x := by
  classical
  rw [algebraicIndependent_iff]
  intro P hp
  have he : ∑ m ∈ P.support, P.coeff m • aeval x (monomial m (1:K)) = 0 := by
    have hsum := congrArg (aeval x) P.as_sum
    rw [hp,map_sum] at hsum
    rw [hsum]
    apply sum_congr rfl
    intro m _
    rw [aeval_monomial,aeval_monomial,map_one,one_mul,Algebra.smul_def]
  ext1 m
  rw [coeff_zero]
  by_cases hm : m ∈ P.support
  · exact linearIndependent_iff'.mp h P.support (fun j ↦ P.coeff j) he m hm
  · simpa using hm

/-- Transfer a family once its values on all monomials satisfy the
leading two-digit law. -/
theorem monomial_transfer {x : σ → ℚ⟦X⟧} (hx : AlgebraicIndependent ℚ x)
    (w : (σ →₀ ℕ) → ℕ)
    (h : ∀ m : σ →₀ ℕ, Leading (w m) (aeval x (monomial m (1:ℚ)))) :
    AlgebraicIndependent (field seeds) (fun j ↦ (liftQ (x j) : L)) := by
  apply of_monomials
  have ht := linear_transfer w _ h (evaluated_monomials hx)
  have heq : (fun m : σ →₀ ℕ ↦ aeval (fun j ↦ (liftQ (x j) : L)) (monomial m (1:field seeds))) =
      (fun i ↦ (liftQ (aeval x (monomial i (1:ℚ))) : L)) := by
    funext m
    simp only [aeval_monomial,map_one,one_mul,Finsupp.prod,map_prod,map_pow]
  rw [heq]
  exact ht

theorem finite_transfer {ι : Type*} [Fintype ι] [Fintype σ]
    {e : ι → ℕ} {w : σ → ℕ} {x : σ → ℚ⟦X⟧} {t : σ → ι → ℚ⟦X⟧}
    (hx : AlgebraicIndependent ℚ x)
    (h : ∀ j, Law e (w j) (x j) (t j)) :
    AlgebraicIndependent (field seeds) (fun j ↦ (liftQ (x j) : L)) :=
  monomial_transfer hx (Finsupp.weight w) fun m ↦ (monomial_law h m 1).leading

/-- One can assign a separate label to every variable for this
implication, even if the exponents repeat. -/
theorem ratio_transfer (r j : σ → ℕ) (hr : ∀ i, 2 ≤ r i)
    (hx : AlgebraicIndependent ℚ (fun i ↦ ratio (r i) (j i))) :
    AlgebraicIndependent (field seeds) (fun i ↦ (liftQ (ratio (r i) (j i)) : L)) := by
  classical
  apply algebraicIndependent_of_finite_type
  intro s hs
  let : Fintype s := hs.fintype
  exact finite_transfer (hx.comp Subtype.val Subtype.val_injective)
    (fun i : s ↦ Law.quotient (e:=fun k : s ↦ r k.val) i (hr _) (2*j i.val))

end
end BinomialPowerSums.Coincident.DigitTangent
