import BinomialPowerSums.LogBoundaryGraded
import Mathlib.Algebra.Polynomial.Div

/-! # The first intrinsic residue on the affine line

For the divisor T=0 on the affine line the associated graded term
W₁Ω¹/W₀Ω¹ is its residue field. The map takes the constant Laurent
coefficient of the actual logarithmic Kähler form. Its kernel consists
precisely of those forms which are regular on the whole line.
-/

namespace BinomialPowerSums.LogBoundary
noncomputable section
open KaehlerDifferential ProductLogResidue
open scoped ExteriorAlgebra LaurentPolynomial Polynomial
variable {K A S I : Type*} [Field K] [CommRing A] [CommRing S] [Algebra K A] [Algebra A S]
  [Algebra K S] [IsScalarTower K A S]

/-- In degree one, weight zero consists of the chart-regular Kähler forms. -/
theorem weight_zero_one_iff (v : I → Sˣ) (x : ⋀[S]^1 Ω[S⁄K]) :
    x ∈ weight (K:=K) (A:=A) v 1 0 ↔ exteriorPower.oneEquiv S _ x ∈ regularOne (A:=A) := by
  constructor
  · intro hx
    let N := (regularOne (A:=A) (K:=K) (S:=S)).comap ((exteriorPower.oneEquiv S Ω[S⁄K]).toLinearMap.restrictScalars A)
    have h : weight (K:=K) (A:=A) v 1 0 ≤ N := by
      apply Submodule.span_le.mpr
      rintro x ⟨a,J,hJ,_,hr,rfl⟩
      have he : J = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hJ)
      subst J
      change exteriorPower.oneEquiv S _ (exteriorPower.ιMulti S 1 a) ∈ regularOne (K:=K) (A:=A) (S:=S)
      rw [exteriorPower.oneEquiv_ιMulti]
      exact hr 0 (Finset.notMem_empty _)
    exact h hx
  · intro hx
    apply Submodule.subset_span
    refine ⟨fun _ => exteriorPower.oneEquiv S _ x,∅,by simp,by simp,fun _ _ => hx,?_⟩
    apply (exteriorPower.oneEquiv S Ω[S⁄K]).injective
    rw [exteriorPower.oneEquiv_ιMulti]

/-- In degree one, weight one consists of all Kähler logarithmic forms. -/
theorem weight_one_one_iff (v : I → Sˣ) (x : ⋀[S]^1 Ω[S⁄K]) :
    x ∈ weight (K:=K) (A:=A) v 1 1 ↔ exteriorPower.oneEquiv S _ x ∈ logOne (A:=A) v := by
  constructor
  · intro hx
    let N := (logOne (A:=A) (K:=K) v).comap ((exteriorPower.oneEquiv S Ω[S⁄K]).toLinearMap.restrictScalars A)
    have h : weight (K:=K) (A:=A) v 1 1 ≤ N := by
      apply Submodule.span_le.mpr
      rintro x ⟨a,J,_,hl,hr,rfl⟩
      change exteriorPower.oneEquiv S _ (exteriorPower.ιMulti S 1 a) ∈ logOne (K:=K) (A:=A) v
      rw [exteriorPower.oneEquiv_ιMulti]
      by_cases he : 0 ∈ J
      · exact hl 0 he
      · exact (le_sup_left : regularOne (A:=A) (K:=K) (S:=S) ≤ logOne v) (hr 0 he)
    exact h hx
  · intro hx
    apply Submodule.subset_span
    refine ⟨fun _ => exteriorPower.oneEquiv S _ x,Finset.univ,by simp,fun _ _ => hx,by simp,?_⟩
    apply (exteriorPower.oneEquiv S Ω[S⁄K]).injective
    rw [exteriorPower.oneEquiv_ιMulti]

section Line

variable (F : Type*) [Field F]
local notation "A₀" => Polynomial F
local notation "S₀" => F[T;T⁻¹]
local instance : IsScalarTower F A₀ S₀ := IsScalarTower.of_algebraMap_eq (fun x => (Polynomial.toLaurent_C x).symm)

/-- The equation T=0 on the line is a unit on the punctured complement. -/
def lineEquation : Unit → S₀ˣ := fun _ =>
  ⟨LaurentPolynomial.T 1, LaurentPolynomial.T (-1),
    by rw [← LaurentPolynomial.T_add]; rfl, by rw [← LaurentPolynomial.T_add]; rfl⟩

private abbrev logForm := dlogT (A:=F) F

private theorem regular_line : regularOne (A:=A₀) (K:=F) (S:=S₀) =
    Submodule.span A₀ {D F S₀ (LaurentPolynomial.T 1)} := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨p,rfl⟩
    refine Submodule.mem_span_singleton.mpr ⟨p.derivative,?_⟩
    have h : p.derivative • D F A₀ Polynomial.X = D F A₀ p := by
      apply (polynomialEquiv F).injective
      simp
    have e := congrArg (map F F A₀ S₀) h
    simpa only [map_smul, map_D, show algebraMap A₀ S₀ Polynomial.X = LaurentPolynomial.T 1 from Polynomial.toLaurent_X] using e
  · apply Submodule.span_le.mpr
    rintro x ⟨⟩
    exact Submodule.subset_span ⟨Polynomial.X, congrArg (D F S₀) Polynomial.toLaurent_X⟩

private theorem line_D : D F S₀ (LaurentPolynomial.T 1) = (Polynomial.X : A₀) • logForm F := by
  rw [D_T, one_zsmul, ← IsScalarTower.algebraMap_smul S₀ (Polynomial.X : A₀)]
  rw [show algebraMap A₀ S₀ Polynomial.X = LaurentPolynomial.T 1 from Polynomial.toLaurent_X]

private theorem logarithmic_line : logOne (A:=A₀) (K:=F) (lineEquation F) = Submodule.span A₀ {logForm F} := by
  apply le_antisymm
  · apply sup_le
    · rw [regular_line, Submodule.span_singleton_le_iff_mem, line_D]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
    · apply Submodule.span_le.mpr
      rintro _ ⟨_,rfl⟩
      exact Submodule.mem_span_singleton_self _
  · apply Submodule.span_le.mpr
    rintro x ⟨⟩
    exact (le_sup_right : _ ≤ logOne (A:=A₀) (K:=F) (lineEquation F)) (Submodule.subset_span ⟨(),rfl⟩)

private theorem residue_polynomial (p : A₀) : normalResidue F (p • logForm F) = p.coeff 0 := by
  change (normalLogCoefficient (p • logForm F)).coeff 0 = _
  rw [← IsScalarTower.algebraMap_smul S₀ p, map_smul, normalLogCoefficient_dlog, smul_eq_mul, mul_one]
  change p.toLaurent.coeff (0 : ℤ) = _
  rw [LaurentPolynomial.coeff_toLaurent]
  exact Finsupp.mapDomain_apply (Nat.castEmbedding (R:=ℤ)).injective _ 0

private def lineResidueMap : weightSpace (A:=A₀) (K:=F) (lineEquation F) 1 1 →ₗ[F] F :=
  (normalResidue F).comp <| ((exteriorPower.oneEquiv S₀ Ω[S₀⁄F]).toLinearMap.restrictScalars F).comp
    (weightSpace (A:=A₀) (K:=F) (lineEquation F) 1 1).subtype

private theorem lineResidue_kernel : (lineResidueMap F).ker = lowerWeight (A:=A₀) (K:=F) (lineEquation F) 1 0 := by
  ext x
  have hl := (weight_one_one_iff (A:=A₀) (lineEquation F) x.val).mp x.property
  rw [logarithmic_line, Submodule.mem_span_singleton] at hl
  obtain ⟨p,hp⟩ := hl
  change normalResidue F (exteriorPower.oneEquiv S₀ Ω[S₀⁄F] x.val) = 0 ↔ x.val ∈ weight (A:=A₀) (lineEquation F) 1 0
  rw [weight_zero_one_iff, regular_line, Submodule.mem_span_singleton, ← hp, residue_polynomial, ← Polynomial.X_dvd_iff, line_D]
  constructor
  · rintro ⟨q,rfl⟩
    exact ⟨q,by rw [smul_smul, mul_comm]⟩
  · rintro ⟨q,hq⟩
    have h := congrArg (normalResidue F) hq
    rw [smul_smul, residue_polynomial, residue_polynomial] at h
    exact Polynomial.X_dvd_iff.mpr (by simpa using h.symm)

/-- Taking the constant dlog coefficient identifies W₁Ω¹/W₀Ω¹ of the
punctured affine line with the functions on its origin. -/
def lineGradedResidueEquiv : weightGraded (A:=A₀) (K:=F) (lineEquation F) 1 0 ≃ₗ[F] F := by
  refine gradedQuotientEquiv (lineResidueMap F) (lineResidue_kernel F) ?_
  intro a
  let x := (exteriorPower.oneEquiv S₀ Ω[S₀⁄F]).symm ((Polynomial.C a) • logForm F)
  have hx : x ∈ weight (A:=A₀) (K:=F) (lineEquation F) 1 1 := by
    rw [weight_one_one_iff, logarithmic_line, Submodule.mem_span_singleton]
    exact ⟨_, (LinearEquiv.apply_symm_apply _ _).symm⟩
  refine ⟨⟨x,hx⟩,?_⟩
  change normalResidue F (exteriorPower.oneEquiv S₀ Ω[S₀⁄F] x) = a
  rw [show exteriorPower.oneEquiv S₀ Ω[S₀⁄F] x = _ from LinearEquiv.apply_symm_apply _ _, residue_polynomial]
  simp

end Line
end
end BinomialPowerSums.LogBoundary
