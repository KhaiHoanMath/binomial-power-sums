import BinomialPowerSums.LogBoundaryLineResidue

/-! # The residue of the zero section over a general base

For A[T] inside A[T,T⁻¹], the positive pole-weight quotient of Kähler
one-forms is A. The residue can have arbitrary variation along Spec A.
The construction uses the universal relative normal projection and works
for any coefficient algebra, without a smoothness or freeness hypothesis. -/

namespace BinomialPowerSums.LogBoundary
noncomputable section
open KaehlerDifferential ProductLogResidue LaurentPolynomial
open scoped ExteriorAlgebra LaurentPolynomial Polynomial
variable (K A : Type*) [Field K] [CommRing A] [Algebra K A]
local notation "P" => Polynomial A
local notation "L" => A[T;T⁻¹]

local instance : IsScalarTower A P L := IsScalarTower.of_algebraMap_eq (fun x => (Polynomial.toLaurent_C x).symm)
local instance : IsScalarTower K P L :=
  IsScalarTower.of_algebraMap_eq fun x => by
    rw [IsScalarTower.algebraMap_apply K A P, ← IsScalarTower.algebraMap_apply A P L,
      ← IsScalarTower.algebraMap_apply K A L]

/-- The universal normal equation for the zero section of the line over A. -/
def divisorEquation : Unit → Lˣ := fun _ =>
  ⟨T 1,T (-1),by rw [← T_add]; rfl, by rw [← T_add]; rfl⟩

private abbrev logForm := dlogT (A:=A) K

private theorem dT_eq : D K L (T 1) = (Polynomial.X : P) • logForm K A := by
  rw [D_T, one_zsmul, ← IsScalarTower.algebraMap_smul L (Polynomial.X : P)]
  rw [show algebraMap P L Polynomial.X = T 1 from Polynomial.toLaurent_X]

private theorem normal_deval (p : P) :
    normalProjection K A (D K L (algebraMap P L p)) = p.derivative • (T 1 : L) := by
  change normalLogCoefficient (map K A L L (D K L _)) = _
  rw [map_D,Algebra.algebraMap_self_apply]
  have h : p.derivative • D A P Polynomial.X = D A P p := by
    apply (polynomialEquiv A).injective
    simp
  have he := congrArg (map A A P L) h
  simp only [map_smul,map_D, show algebraMap P L Polynomial.X = T 1 from Polynomial.toLaurent_X] at he
  rw [← he, ← IsScalarTower.algebraMap_smul L p.derivative, map_smul, D_T,
    one_zsmul,map_smul,normalLogCoefficient_dlog,smul_eq_mul,smul_eq_mul,mul_one,Algebra.smul_def]

private theorem regular_normal {x : Ω[L⁄K]} (hx : x ∈ regularOne (A:=P)) :
    normalProjection K A x ∈ Submodule.span P {(T 1 : L)} := by
  let F := (normalProjection K A).restrictScalars P
  have h : regularOne (A:=P) (K:=K) (S:=L) ≤ (Submodule.span P {(T 1 : L)}).comap F := by
    apply Submodule.span_le.mpr
    rintro _ ⟨p,rfl⟩
    exact Submodule.mem_span_singleton.mpr ⟨p.derivative, (normal_deval K A p).symm⟩
  exact h hx

private theorem coeff_zero_polynomial (p : P) : (algebraMap P L p).coeff (0 : ℤ) = p.coeff 0 := by
  change p.toLaurent.coeff (0:ℤ) = _
  rw [coeff_toLaurent]
  exact Finsupp.mapDomain_apply (Nat.castEmbedding (R:=ℤ)).injective _ 0

private theorem regular_residue_zero {x : Ω[L⁄K]} (hx : x ∈ regularOne (A:=P)) :
    (normalProjection K A x).coeff (0:ℤ) = 0 := by
  obtain ⟨p,hp⟩ := Submodule.mem_span_singleton.mp (regular_normal K A hx)
  have h : p • (T 1 : L) = algebraMap P L (p*Polynomial.X) := by
    rw [Algebra.smul_def,map_mul,show algebraMap P L Polynomial.X = T 1 from Polynomial.toLaurent_X]
  rw [← hp,h,coeff_zero_polynomial]
  simp

private theorem log_residue (p : P) :
    (normalProjection K A (p • logForm K A)).coeff (0:ℤ) = p.coeff 0 := by
  rw [← IsScalarTower.algebraMap_smul L p,map_smul,normalProjection_dlog,smul_eq_mul,mul_one,coeff_zero_polynomial]

private def divisorResidueOnForms : Ω[L⁄K] →ₗ[K] A :=
  (((Finsupp.lapply (0:ℤ) : (ℤ →₀ A) →ₗ[A] A).comp (AddMonoidAlgebra.coeffLinearEquiv A).toLinearMap).restrictScalars K).comp
    ((normalProjection K A).restrictScalars K)

private def divisorResidueMap : weightSpace (A:=P) (K:=K) (divisorEquation A) 1 1 →ₗ[K] A :=
  (divisorResidueOnForms K A).comp <| ((exteriorPower.oneEquiv L Ω[L⁄K]).toLinearMap.restrictScalars K).comp
    (weightSpace (A:=P) (K:=K) (divisorEquation A) 1 1).subtype

private theorem log_submodule : logOne (A:=P) (K:=K) (divisorEquation A) =
    regularOne (A:=P) ⊔ Submodule.span P {logForm K A} := by
  have he : Set.range (fun i => dlog (K:=K) (divisorEquation A i)) = {logForm K A} := by
    ext w
    constructor
    · rintro ⟨_,rfl⟩
      rfl
    · rintro rfl
      exact ⟨(),rfl⟩
  unfold logOne
  rw [he]

private theorem divisorResidueKernel :
    (divisorResidueMap K A).ker = lowerWeight (A:=P) (K:=K) (divisorEquation A) 1 0 := by
  ext x
  let z := exteriorPower.oneEquiv L Ω[L⁄K] x.val
  have hx := (weight_one_one_iff (A:=P) (divisorEquation A) x.val).mp x.2
  change z ∈ logOne _ at hx
  rw [log_submodule] at hx
  obtain ⟨r,hr,s,hs,he⟩ := Submodule.mem_sup.mp hx
  obtain ⟨p,hp⟩ := Submodule.mem_span_singleton.mp hs
  change (normalProjection K A z).coeff 0 = 0 ↔ x.val ∈ weight (A:=P) (divisorEquation A) 1 0
  rw [weight_zero_one_iff]
  change (normalProjection K A z).coeff 0 = 0 ↔ z ∈ regularOne (A:=P)
  refine ⟨fun hz => ?_,regular_residue_zero K A⟩
  rw [← he,← hp,map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, regular_residue_zero K A hr,zero_add,log_residue] at hz
  obtain ⟨q,hq⟩ := Polynomial.X_dvd_iff.mpr hz
  rw [← he,← hp,hq,mul_comm,← smul_smul,← dT_eq K A]
  apply (regularOne (A:=P)).add_mem hr
  apply Submodule.smul_mem
  exact Submodule.subset_span ⟨Polynomial.X,congrArg (D K L) Polynomial.toLaurent_X⟩

/-- The intrinsic residue of the zero section of the affine line over A.
Its target is the ring of functions on that divisor, with coefficients
relative to K, including when A has nontrivial differentials. -/
def divisorGradedResidueEquiv :
    weightGraded (A:=P) (K:=K) (divisorEquation A) 1 0 ≃ₗ[K] A := by
  apply gradedQuotientEquiv (divisorResidueMap K A) (divisorResidueKernel K A)
  intro a
  let z := (Polynomial.C a) • logForm K A
  let x := (exteriorPower.oneEquiv L Ω[L⁄K]).symm z
  have hx : x ∈ weight (A:=P) (divisorEquation A) 1 1 := by
    rw [weight_one_one_iff,log_submodule]
    apply (le_sup_right : _ ≤ regularOne (A:=P) (K:=K) ⊔ Submodule.span P {logForm K A})
    exact Submodule.mem_span_singleton.mpr ⟨_, (LinearEquiv.apply_symm_apply _ _).symm⟩
  refine ⟨⟨x,hx⟩,?_⟩
  change (normalProjection K A (exteriorPower.oneEquiv L Ω[L⁄K] x)).coeff (0:ℤ) = a
  rw [show exteriorPower.oneEquiv L Ω[L⁄K] x = z from LinearEquiv.apply_symm_apply _ _]
  exact (log_residue K A (Polynomial.C a)).trans (by simp)

end
end BinomialPowerSums.LogBoundary
