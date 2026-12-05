import BinomialPowerSums.ProductLaurentCoefficients

/-! # Tangential and logarithmic components of the cotangent module -/

namespace BinomialPowerSums.ProductLogResidue
noncomputable section
open scoped TensorProduct LaurentPolynomial Polynomial
open LaurentPolynomial KaehlerDifferential

variable (K A : Type*) [CommRing K] [CommRing A] [Algebra K A]
local notation "L" => A[T;T⁻¹]

/-- The logarithmic normal component of a Kähler one-form on the product torus. -/
def normalProjection : Ω[L⁄K] →ₗ[L] L :=
  normalLogCoefficient.toLinearMap.comp (KaehlerDifferential.map K A L L)

private theorem normalProjection_tangent (w : L ⊗[A] Ω[A⁄K]) :
    normalProjection K A (mapBaseChange K A L w) = 0 := by
  change normalLogCoefficient (KaehlerDifferential.map K A L L (mapBaseChange K A L w)) = 0
  rw [(exact_mapBaseChange_map K A L _).mpr ⟨w,rfl⟩, map_zero]

@[simp] theorem normalProjection_dlog : normalProjection K A (dlogT (A:=A) K) = 1 := by
  change normalLogCoefficient (KaehlerDifferential.map K A L L (dlogT (A:=A) K)) = 1
  rw [show KaehlerDifferential.map K A L L (dlogT (A:=A) K) = dlogT (A:=A) A by
    simp [dlogT, KaehlerDifferential.map_D]]
  exact normalLogCoefficient_dlog

private theorem tangent_injective : Function.Injective (mapBaseChange K A L) := by
  let : IsScalarTower A A[X] L :=
    IsScalarTower.of_algebraMap_eq (fun x => (Polynomial.toLaurent_C x).symm)
  let : Algebra.FormallyEtale A[X] L :=
    Algebra.FormallyEtale.of_isLocalization (Submonoid.powers (Polynomial.X : A[X]))
  let : Algebra.FormallySmooth A L := Algebra.FormallySmooth.comp A A[X] L
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨u,rfl⟩ := (Algebra.H1Cotangent.exact_δ_mapBaseChange K A L x).mp hx
  rw [Subsingleton.elim u 0, map_zero]

set_option maxHeartbeats 800000 in
/-- Every Kähler one-form on the punctured product is uniquely a tangential form plus a multiple of dlog T.
The coefficient algebra need not be smooth. -/
def laurentCotangentSplit : ((L ⊗[A] Ω[A⁄K]) × L) ≃ₗ[L] Ω[L⁄K] := by
  let T := mapBaseChange K A L
  let F := T.coprod (LinearMap.toSpanSingleton L Ω[L⁄K] (dlogT (A:=A) K))
  let π := normalProjection K A
  have hπ (p : (L ⊗[A] Ω[A⁄K]) × L) : π (F p) = p.2 := by
    change normalProjection K A (mapBaseChange K A L p.1 + p.2 • dlogT (A:=A) K) = p.2
    rw [map_add, normalProjection_tangent, map_smul, normalProjection_dlog, smul_eq_mul, mul_one, zero_add]
  refine LinearEquiv.ofBijective F ⟨?_,?_⟩
  · rw [injective_iff_map_eq_zero]
    rintro ⟨u,r⟩ h
    have hr := hπ (u,r)
    rw [h, map_zero] at hr
    change 0 = r at hr
    subst r
    have hu : T u = 0 := by
      change T u + (0 : L) • dlogT (A:=A) K = 0 at h
      simpa using h
    exact Prod.ext (tangent_injective K A (hu.trans T.map_zero.symm)) rfl
  · intro w
    have hz : KaehlerDifferential.map K A L L (w - π w • dlogT (A:=A) K) = 0 := by
      apply normalLogCoefficient.injective
      change π (w - π w • dlogT (A:=A) K) = normalLogCoefficient 0
      rw [map_sub, map_smul, map_zero, normalProjection_dlog, smul_eq_mul, mul_one, sub_self]
    obtain ⟨u,hu⟩ := (exact_mapBaseChange_map K A L _).mp hz
    refine ⟨(u,π w),?_⟩
    change mapBaseChange K A L u + π w • dlogT (A:=A) K = w
    rw [hu, sub_add_cancel]

@[simp] theorem laurentCotangentSplit_apply (u : L ⊗[A] Ω[A⁄K]) (r : L) :
    laurentCotangentSplit K A (u,r) = mapBaseChange K A L u + r • dlogT (A:=A) K := rfl

/-- In the split cotangent module the differential of a Laurent monomial has
tangential coefficient `da` and logarithmic coefficient equal to its exponent
times the monomial. -/
theorem laurentCotangentSplit_D_C_mul_T (a : A) (n : ℤ) :
    laurentCotangentSplit K A
      ((T n : L) ⊗ₜ[A] D K A a, n • (C a * (T n : L))) = D K L (C a * T n) := by
  rw [laurentCotangentSplit_apply, mapBaseChange_tmul, KaehlerDifferential.map_D, D_C_mul_T]
  rw [smul_assoc]
  rfl

/-- A genuine Kähler one-form on the punctured product has two finite
coefficient arrays, with values in tangential one-forms and in functions. -/
def laurentOneFormCoefficients :
    Ω[L⁄K] ≃ₗ[A] ((ℤ →₀ Ω[A⁄K]) × (ℤ →₀ A)) :=
  ((laurentCotangentSplit K A).symm.restrictScalars A).trans
    (laurentTensorCoeffs.prodCongr (AddMonoidAlgebra.coeffLinearEquiv A))

end
end BinomialPowerSums.ProductLogResidue
