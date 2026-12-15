import BinomialPowerSums.ComparisonPositiveRational

/-! # Moving poles on an affine scheme

A parameter lift is suited to localization if elements of the algebra
are fractions of polynomials in functions killed by that lift with
coefficients in the base field. The denominators are units in the
algebra but need not themselves be killed by the lift. Every principal
open in relative affine space has this property, including moving
polar complements.
-/

namespace BinomialPowerSums.AffineComparison
open PeriodSubquotient RelativePeriodAlgebra GeometricObstruction.Ramified.Arithmetic
open scoped Differential Classical
noncomputable section
local notation "K" => RatFunc ℚ
local notation "z" => (RatFunc.X : K)
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] rationalParameter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

variable {A : Type} [CommRing A] [Algebra K A] (P : Derivation ℤ A A)
  (hP : ∀ r : K, P (algebraMap K A r) = algebraMap K A r′)

open KaehlerDifferential

/-- The lift fixes the coordinates. A denominator may still depend on z. -/
def LocalizationLift : Prop :=
  ∀ x : A, ∃ b ∈ Algebra.adjoin K {x : A | P x = 0}, IsUnit b ∧
    b*x ∈ Algebra.adjoin K {x : A | P x = 0}

namespace LocalizationLift

variable {P} (h : LocalizationLift P)
include hP in
private theorem moderate_poly {x : A}
    (hx : x ∈ Algebra.adjoin K {x : A | P x = 0}) : Moderate P hP x := by
  induction hx using Algebra.adjoin_induction with
  | mem a ha => exact Moderate.fixed hP ha
  | algebraMap c => exact Moderate.scalar P hP c
  | add _ _ _ _ h g => exact h.add g
  | mul _ _ _ _ h g => exact h.mul g

include h hP in
theorem moderate (x : A) : Moderate P hP x := by
  obtain ⟨b,hb,⟨u,rfl⟩,hc⟩ := h x
  have ht := moderate_poly hP hb
  have hw := (ht.inverse (show (u : A) * (↑u⁻¹ : A) = 1 from u.mul_inv)).mul (moderate_poly hP hc)
  simpa only [Units.inv_mul_cancel_left] using hw

private theorem d_poly {x : A}
    (hx : x ∈ Algebra.adjoin K {x : A | P x = 0}) :
    D K A x ∈ Submodule.span A (D K A '' {x : A | P x = 0}) := by
  let S := Submodule.span A (D K A '' {x : A | P x = 0})
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact Submodule.subset_span ⟨x,hx,rfl⟩
  | algebraMap c => rw [Derivation.map_algebraMap]; exact S.zero_mem
  | add _ _ _ _ h g => rw [map_add]; exact S.add_mem h g
  | mul x y _ _ h g => rw [Derivation.leibniz]; exact S.add_mem (S.smul_mem x g) (S.smul_mem y h)

include h in
/-- The differentials of the fixed functions generate all relative
one-forms, with no freeness assumption. -/
theorem cotangent :
    Submodule.span A (D K A '' {x : A | P x = 0}) = ⊤ := by
  let S := Submodule.span A (D K A '' {x : A | P x = 0})
  apply top_unique
  rw [← span_range_derivation K A]
  apply Submodule.span_le.mpr
  rintro _ ⟨x,rfl⟩
  obtain ⟨b,hb,⟨u,rfl⟩,hc⟩ := h x
  have h₁ := d_poly hc
  rw [Derivation.leibniz] at h₁
  have h₂ := S.sub_mem h₁ (S.smul_mem x (d_poly hb))
  rw [add_sub_cancel_right] at h₂
  have he : (↑u⁻¹ : A) • (u : A) • D K A x = D K A x := by rw [smul_smul,u.inv_mul,one_smul]
  exact he ▸ S.smul_mem (↑u⁻¹ : A) h₂

end LocalizationLift

theorem parameter_localization {σ : Type} (f : MvPolynomial σ K) :
    LocalizationLift (parameterDerivative f) := by
  let R := MvPolynomial σ K
  let B := CoordinateRing f
  let S := Algebra.adjoin K {x : B | parameterDerivative f x = 0}
  have hm (g : R) : algebraMap R B g ∈ S := by
    induction g using MvPolynomial.induction_on with
    | C a =>
      rw [← MvPolynomial.algebraMap_eq,← IsScalarTower.algebraMap_apply]
      exact S.algebraMap_mem a
    | add a b ha hb => rw [map_add]; exact S.add_mem ha hb
    | mul_X a i ha =>
      rw [map_mul]
      exact S.mul_mem ha (Algebra.subset_adjoin (parameter_coordinate f i))
  intro x
  obtain ⟨n,a,ha⟩ := IsLocalization.Away.surj f x
  refine ⟨algebraMap R B f ^ n,S.pow_mem (hm f) _,(IsLocalization.Away.algebraMap_isUnit f).pow n,?_⟩
  rw [mul_comm,ha]
  exact hm a

end
end BinomialPowerSums.AffineComparison
