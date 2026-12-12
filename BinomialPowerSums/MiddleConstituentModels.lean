import BinomialPowerSums.MiddleConstituentTorus
import BinomialPowerSums.MiddleConstituentTwo
import Mathlib.Algebra.Polynomial.Laurent

/-! # The middle-degree theorem on both one-variable tori

For each of the two Laurent symbols at r = 2, evaluation identifies
the coordinate ring of the zero scheme of 1 - z S with a finite field
extension of ℚ(z). Thus the hypersurface itself is smooth projective.
The common simple minimal differential module occurs in the Katz–Oda
degree-zero cohomology of each spectrum.
-/

namespace BinomialPowerSums.CentralBinomialGeometry.Torus

open LaurentPolynomial ParameterCotangent RelativePeriodAlgebra
open PeriodSubquotient DifferentialBound

noncomputable section
attribute [local instance 2500] algBaseCover algBaseExpansion algRatCover modRatCover
attribute [local instance] rationalParameter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

local notation "z" => (RatFunc.X : Base)
local notation "A" => (LaurentPolynomial Base)

def ordinarySymbol : A := (1 + T 1) * (1 + T (-1))
def signedSymbol : A := -(T 1 - T (-1)) ^ 2

/-- The equation defines the affine spectrum of L in the torus.
The kernel records the whole defining ideal, not only its radical. -/
def Presents (L : Type) [Field L] [Algebra Base L] (S : A) : Prop :=
  ∃ φ : A →ₐ[Base] L, Function.Surjective φ ∧ RingHom.ker φ = Ideal.span {1 - C z * S}

section General
variable {L : Type} [Field L] [Algebra Base L] {x : L}

private def evaluate (hx : x ≠ 0) : A →ₐ[Base] L where
  toRingHom := eval₂ (algebraMap Base L) (Units.mk0 x hx)
  commutes' r := eval₂_C (algebraMap Base L) (Units.mk0 x hx) r

private theorem evaluate_toLaurent (hx : x ≠ 0) (p : Polynomial Base) :
    evaluate hx (Polynomial.toLaurent p) = Polynomial.aeval x p :=
  eval₂_toLaurent (algebraMap Base L) (Units.mk0 x hx) p

private theorem presents_of_polynomial (hx : x ≠ 0) (p : Polynomial Base) (S : A)
    (hp : Function.Surjective (Polynomial.aeval x : Polynomial Base →ₐ[Base] L) ∧
      RingHom.ker (Polynomial.aeval x : Polynomial Base →ₐ[Base] L) = Ideal.span {p})
    (hS : algebraMap Base L z * evaluate hx S = 1)
    (hd : 1 - C z * S ∣ Polynomial.toLaurent p) : Presents L S := by
  refine ⟨evaluate hx, ?_, ?_⟩
  · intro y
    obtain ⟨q,hq⟩ := hp.1 y
    exact ⟨Polynomial.toLaurent q, (evaluate_toLaurent hx q).trans hq⟩
  ext f
  rw [RingHom.mem_ker, Ideal.mem_span_singleton]
  constructor
  · intro hf
    obtain ⟨n,q,hq⟩ := exists_T_pow f
    have hmem : q ∈ RingHom.ker (Polynomial.aeval x : Polynomial Base →ₐ[Base] L) := by
      rw [RingHom.mem_ker, ← evaluate_toLaurent hx, hq, map_mul, hf, zero_mul]
    rw [hp.2, Ideal.mem_span_singleton] at hmem
    apply (isUnit_T (R := Base) n).dvd_mul_right.mp
    rw [← hq]
    exact hd.trans (map_dvd Polynomial.toLaurent hmem)
  · rintro ⟨q,rfl⟩
    rw [map_mul, map_sub, map_one, map_mul, C_eq_algebraMap, AlgHom.commutes, hS,
      sub_self, zero_mul]

end General

private theorem parameter_unit : C z * C (z⁻¹) = 1 := by
  rw [← map_mul, mul_inv_cancel₀ RatFunc.X_ne_zero, map_one]

private theorem coordinate_unit : (T 1 : A) * T (-1) = 1 := by
  rw [← T_add, add_neg_cancel, T_zero]

theorem ordinary_hypersurface : Presents cover ordinarySymbol := by
  refine presents_of_polynomial u_ne _ _ ordinaryPresentation ?_ ?_
  · change algebraMap Base cover z *
      eval₂ (algebraMap Base cover) (Units.mk0 u u_ne) ((1 + T 1) * (1 + T (-1))) = 1
    simpa using u_torus
  · refine ⟨-C (z⁻¹) * T 1, ?_⟩
    simp only [ordinaryPolynomial, ordinarySymbol, map_add, map_pow, Polynomial.toLaurent_X,
      map_mul, Polynomial.toLaurent_C, map_sub, map_ofNat, map_one]
    linear_combination -(1 + T 1)*coordinate_unit -
      T 1 * (1 + T 1) * (1 + T (-1)) * parameter_unit

theorem signed_hypersurface : Presents Signed signedSymbol := by
  refine presents_of_polynomial v_ne _ _ signedPresentation ?_ ?_
  · change algebraMap Base Signed z *
      eval₂ (algebraMap Base Signed) (Units.mk0 v v_ne) (-(T 1 - T (-1)) ^ 2) = 1
    simpa using v_torus
  · refine ⟨C (z⁻¹) * T 1 ^ 2, ?_⟩
    simp only [signedPolynomial, signedSymbol, map_add, map_pow, Polynomial.toLaurent_X,
      map_mul, Polynomial.toLaurent_C, map_sub, map_ofNat, map_one]
    linear_combination (2 * T 1 ^ 2 - 1 - T 1 * T (-1)) * coordinate_unit -
      T 1 ^ 2 * (T 1 - T (-1)) ^ 2 * parameter_unit

/-- Proposition 11.3 at exponent two, on the two actual projective
hypersurfaces. The same monic minimal operator works for both seeds. -/
theorem middle_two :
    Presents cover ordinarySymbol ∧ Presents Signed signedSymbol ∧
    ProjectiveDegree 0 (fieldH0 cover) ∧ ProjectiveDegree 0 (fieldH0 Signed) ∧
    ∃ M : Fin (1+1) → Base, M (Fin.last 1) = 1 ∧
      (∀ f ∈ ({PowerSeries.mk (fun i => (ordinary 2 i : ℚ)),
          PowerSeries.mk (fun i => (alternating 2 i : ℚ))} : Set (PowerSeries ℚ)),
        IsLeast {n | HasRationalOrderAtMost n f} 1 ∧ RationalOperatorAnnihilates M f) ∧
      let D := scalarOperatorConnection (differentialCoefficients M)
      D.Simple ∧ D.IsSubquotientOf (fieldH0 cover) ∧ D.IsSubquotientOf (fieldH0 Signed) ∧
        ProjectiveDegree 0 D ∧ IsLeast {j | SmoothDegree j D} 0 := by
  obtain ⟨M,hl,hM,hs,h⟩ := two_minimal_operator_realization
  have hc := h.trans kernel_subquotient
  have hd := cover_degree.subquotient hc
  exact ⟨ordinary_hypersurface, signed_hypersurface, fieldH0_projective cover,
    fieldH0_projective Signed, M, hl, hM, hs, hc.trans cover_subquotient,
    hc.trans (cover_subquotient_extension Signed), hd, hd.zero_minimal⟩

end
end BinomialPowerSums.CentralBinomialGeometry.Torus
