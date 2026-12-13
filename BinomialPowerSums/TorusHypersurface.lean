import BinomialPowerSums.GenericHypersurfacePresentation
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-! # The original torus hypersurfaces in every exponent

The torus is obtained by inverting the product of its coordinates.  Both
Laurent symbols are defined in this ring, and `1-z S` is imposed as an exact
principal ideal.  Explicit points over an algebraic closure show that these
hypersurfaces are nonempty in every positive torus dimension.
-/

namespace BinomialPowerSums.TorusHypersurface

open scoped TensorProduct
open Finset
noncomputable section

local notation "K" => RatFunc ℚ

def monomial (d : ℕ) : MvPolynomial (Fin d) ℚ := ∏ i, MvPolynomial.X i

/-- The coordinate algebra of the rational split torus of dimension `d`. -/
abbrev Torus (d : ℕ) := Localization.Away (monomial d)

instance torus_domain (d : ℕ) : IsDomain (Torus d) := by
  have h : monomial d ≠ 0 := Finset.prod_ne_zero_iff.mpr
    (fun i _ => MvPolynomial.X_ne_zero i)
  exact IsLocalization.isDomain_of_le_nonZeroDivisors _
    (powers_le_nonZeroDivisors_of_noZeroDivisors h)

def coordinate (d : ℕ) (i : Fin d) : Torus d :=
  algebraMap (MvPolynomial (Fin d) ℚ) (Torus d) (MvPolynomial.X i)

def inverseProduct (d : ℕ) : Torus d := IsLocalization.Away.invSelf (monomial d)

theorem coordinate_isUnit (d : ℕ) (i : Fin d) : IsUnit (coordinate d i) :=
  IsLocalization.Away.isUnit_of_dvd (monomial d)
    (Finset.dvd_prod_of_mem (fun j : Fin d => MvPolynomial.X j) (Finset.mem_univ i))

theorem product_inverse (d : ℕ) : (∏ i, coordinate d i) * inverseProduct d = 1 := by
  simp only [coordinate, ← map_prod]
  exact IsLocalization.Away.mul_invSelf (monomial d)

/-- `P_+ = ∏(1+uᵢ)(1+1/∏uᵢ)`. -/
def ordinarySymbol (d : ℕ) : Torus d :=
  (∏ i, (1 + coordinate d i)) * (1 + inverseProduct d)

/-- `-P_-² = -(∏(1+uᵢ)(1-1/∏uᵢ))²`, in the normalized signed parameter. -/
def alternatingSymbol (d : ℕ) : Torus d :=
  -((∏ i, (1 + coordinate d i)) * (1 - inverseProduct d)) ^ 2

abbrev OrdinaryRing (d : ℕ) :=
  GenericHypersurface.CoordinateRing (Torus d) (ordinarySymbol d)

abbrev AlternatingRing (d : ℕ) :=
  GenericHypersurface.CoordinateRing (Torus d) (alternatingSymbol d)

section Points

variable {d : ℕ} {L : Type} [Field L] [Algebra ℚ L]

/-- Evaluation of Laurent coordinates at an arbitrary point of the torus. -/
def point (v : Fin d → L) (hv : ∀ i, v i ≠ 0) : Torus d →ₐ[ℚ] L :=
  IsLocalization.Away.liftAlgHom (monomial d) (f := MvPolynomial.aeval v)
    (by
      apply isUnit_iff_ne_zero.mpr
      simpa [monomial] using (Finset.prod_ne_zero_iff.mpr fun i _ => hv i))

@[simp] theorem point_coordinate (v : Fin d → L) (hv : ∀ i, v i ≠ 0) (i : Fin d) :
    point v hv (coordinate d i) = v i := by
  simp [point, coordinate, IsLocalization.Away.liftAlgHom]

@[simp] theorem point_inverseProduct (v : Fin d → L) (hv : ∀ i, v i ≠ 0) :
    point v hv (inverseProduct d) = (∏ i, v i)⁻¹ := by
  have h := congrArg (point v hv) (product_inverse d)
  simp only [map_mul, map_prod, point_coordinate, map_one] at h
  exact (inv_eq_of_mul_eq_one_right h).symm

@[simp] theorem point_ordinary (v : Fin d → L) (hv : ∀ i, v i ≠ 0) :
    point v hv (ordinarySymbol d) = (∏ i, (1 + v i)) * (1 + (∏ i, v i)⁻¹) := by
  simp [ordinarySymbol]

@[simp] theorem point_alternating (v : Fin d → L) (hv : ∀ i, v i ≠ 0) :
    point v hv (alternatingSymbol d) = -((∏ i, (1 + v i)) * (1 - (∏ i, v i)⁻¹)) ^ 2 := by
  simp [alternatingSymbol]

end Points

section Roots

variable {L : Type} [Field L] [CharZero L] [IsAlgClosed L]

private theorem quadratic_root (a b : L) : ∃ u : L, u ^ 2 + a * u + b = 0 := by
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (a ^ 2 - 4 * b) (by decide : 0 < 2)
  refine ⟨(w - a) / 2, ?_⟩
  linear_combination hw / 4

private theorem ordinary_root (t : L) (ht : t ≠ 0) :
    ∃ u : L, u ≠ 0 ∧ t * (1 + u) * (1 + u⁻¹) = 1 := by
  obtain ⟨u, hu⟩ := quadratic_root (2 - t⁻¹) (1 : L)
  have hn : u ≠ 0 := by intro h; simp [h] at hu
  refine ⟨u, hn, ?_⟩
  apply mul_right_cancel₀ hn
  field_simp [hn, ht] at hu ⊢
  linear_combination hu

private theorem alternating_root (t : L) (ht : t ≠ 0) :
    ∃ u : L, u ≠ 0 ∧ t * (-(u - u⁻¹) ^ 2) = 1 := by
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (-t⁻¹) (by decide : 0 < 2)
  obtain ⟨u, hu⟩ := quadratic_root (-w) (-1 : L)
  have hn : u ≠ 0 := by intro h; simp [h] at hu
  have he : u - u⁻¹ = w := by
    apply mul_right_cancel₀ hn
    field_simp [hn]
    linear_combination hu
  refine ⟨u, hn, ?_⟩
  rw [he, hw, neg_neg, mul_inv_cancel₀ ht]

end Roots

local notation "Ω" => AlgebraicClosure K

/-- A torus point on the ordinary hypersurface, over an algebraic closure
of the original parameter field. -/
theorem ordinary_point (n : ℕ) :
    ∃ g : Torus (n+1) →ₐ[ℚ] Ω,
      algebraMap K Ω RatFunc.X * g (ordinarySymbol (n+1)) = 1 := by
  let z : Ω := algebraMap K Ω RatFunc.X
  have hz : z ≠ 0 := by
    simpa only [z, map_zero] using (algebraMap K Ω).injective.ne RatFunc.X_ne_zero
  have hc : (2 : Ω) ^ n ≠ 0 := pow_ne_zero _ (by norm_num)
  obtain ⟨u, hu, h⟩ := ordinary_root (z * 2 ^ n) (mul_ne_zero hz hc)
  let v : Fin (n+1) → Ω := Fin.cons u (fun _ => 1)
  have hv : ∀ i, v i ≠ 0 := by
    intro i
    refine Fin.cases hu (fun _ => one_ne_zero) i
  refine ⟨point v hv, ?_⟩
  rw [point_ordinary]
  simp only [v, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
    one_add_one_eq_two, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    one_pow, mul_one]
  linear_combination h

/-- A point on the normalized alternating hypersurface.  No geometric
irreducibility is asserted: the signed hypersurface splits after adjoining
a square root of the negative parameter. -/
theorem alternating_point (n : ℕ) :
    ∃ g : Torus (n+1) →ₐ[ℚ] Ω,
      algebraMap K Ω RatFunc.X * g (alternatingSymbol (n+1)) = 1 := by
  let z : Ω := algebraMap K Ω RatFunc.X
  have hz : z ≠ 0 := by
    simpa only [z, map_zero] using (algebraMap K Ω).injective.ne RatFunc.X_ne_zero
  have hc : (2 : Ω) ^ n ≠ 0 := pow_ne_zero _ (by norm_num)
  obtain ⟨u, hu, h⟩ := alternating_root (z * (2 ^ n) ^ 2)
    (mul_ne_zero hz (pow_ne_zero _ hc))
  let v : Fin (n+1) → Ω := Fin.cons u (fun _ => 1)
  have hv : ∀ i, v i ≠ 0 := by
    intro i
    refine Fin.cases hu (fun _ => one_ne_zero) i
  refine ⟨point v hv, ?_⟩
  rw [point_alternating]
  simp only [v, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
    one_add_one_eq_two, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    one_pow, mul_one]
  have hi : (1 + u) * (1 - u⁻¹) = u - u⁻¹ := by
    field_simp [hu]
    ring
  rw [mul_right_comm (1 + u), hi]
  linear_combination h

instance ordinary_nontrivial (n : ℕ) : Nontrivial (OrdinaryRing (n+1)) := by
  obtain ⟨g, hg⟩ := ordinary_point n
  exact ((GenericHypersurface.lift _ g hg).comp
    (GenericHypersurface.presentation _ _).toAlgHom).toRingHom.domain_nontrivial

instance alternating_nontrivial (n : ℕ) : Nontrivial (AlternatingRing (n+1)) := by
  obtain ⟨g, hg⟩ := alternating_point n
  exact ((GenericHypersurface.lift _ g hg).comp
    (GenericHypersurface.presentation _ _).toAlgHom).toRingHom.domain_nontrivial

/-- The ordinary hypersurface is integral over the original parameter field. -/
instance ordinary_domain (n : ℕ) : IsDomain (OrdinaryRing (n+1)) :=
  GenericHypersurface.coordinateRing_domain _ _

/-- The signed hypersurface is integral over `ℚ(z)`, before extending that field. -/
instance alternating_domain (n : ℕ) : IsDomain (AlternatingRing (n+1)) :=
  GenericHypersurface.coordinateRing_domain _ _

end
end BinomialPowerSums.TorusHypersurface
