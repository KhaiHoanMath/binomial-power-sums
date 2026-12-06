import BinomialPowerSums.CartierLogLocalization
import BinomialPowerSums.CartierFrameResidue

/-! # Realizing the nonsplit Cartier residue on the punctured chart

The adapted-frame residue sequence identifies with the intrinsic logarithmic
lattice inside the genuine Kähler complex of A[1/t]. The realizing map simply
extends each log coefficient to the localization. -/

namespace BinomialPowerSums.CartierFrameResidue
noncomputable section
open KaehlerDifferential ProductLogResidue.SplitLaurent RelativeTopDeRham LogBoundary CartierLogLocalization
open scoped ExteriorAlgebra Classical
universe u
variable {K A S : Type u} [Field K] [CommRing A] [CommRing S] [Algebra K A] [Algebra K S]
variable [Algebra A S] [IsScalarTower K A S] {d n : ℕ} {t : A} [IsLocalization.Away t S]
variable (F : Frame K A t d)
local notation "bL" => (logBasis (S:=S) (t:=t) F.ambient)
local notation "vL" => (fun _ : Unit => equation (S:=S) t)

private def coefficients (n : ℕ) : LogForms A d n →ₗ[K] LogForms S d n :=
  LinearMap.pi (fun s => (IsScalarTower.toAlgHom K A S).toLinearMap.comp (LinearMap.proj s))

/-- Include logarithmic coefficient arrays into genuine localized exterior forms. -/
def onComplement (n : ℕ) : LogForms A d n →ₗ[K] ⋀[S]^n Ω[S⁄K] :=
  (formCoordinates bL n).symm.toLinearMap.restrictScalars K ∘ₗ coefficients n

@[simp] theorem onComplement_coords (n : ℕ) (z : LogForms A d n) (s : Fin n ↪o Fin (d+1)) :
    formCoordinates bL n (onComplement F n z) s = algebraMap A S (z s) := by
  change formCoordinates _ n ((formCoordinates _ n).symm _) s = _
  rw [LinearEquiv.apply_symm_apply]
  rfl

include F in
omit [Algebra K S] [IsScalarTower K A S] in
private theorem localization_injective : Function.Injective (algebraMap A S) := by
  apply IsLocalization.injective S (M:=Submonoid.powers t)
  apply Submonoid.powers_le.mpr
  apply isRegular_iff_mem_nonZeroDivisors.mp
  exact ⟨F.regular,fun x y h => F.regular (by simpa only [mul_comm] using h)⟩

theorem onComplement_injective (n : ℕ) : Function.Injective (onComplement (S:=S) F n) := by
  intro z y h
  funext s
  apply localization_injective (S:=S) F
  simpa only [onComplement_coords] using congrArg (fun a => formCoordinates bL n a s) h

theorem onComplement_range (n : ℕ) :
    LinearMap.range (onComplement (S:=S) F n) = weightSpace (K:=K) (A:=A) vL n 1 := by
  ext x
  change (∃ z, onComplement F n z = x) ↔ x ∈ weight (A:=A) vL n 1
  rw [weight_iff_regular_coefficients F.ambient F.normal 1 (by decide)]
  constructor
  · rintro ⟨z,rfl⟩ s
    exact ⟨z s,(onComplement_coords F n z s).symm⟩
  · intro h
    choose z hz using h
    refine ⟨z,(formCoordinates bL n).injective ?_⟩
    funext s
    rw [onComplement_coords,hz]

private theorem logField_map (i : Fin (d+1)) (a : A) :
    algebraMap A S (logField F i a) = frameDerivative bL i (algebraMap A S a) := by
  induction i using Fin.cases with
  | zero =>
    rw [logField_zero,normal_field,equation_val]
    exact map_mul _ _ _
  | succ i => rw [logField_succ,tangent_field]

theorem onComplement_d (n : ℕ) (z : LogForms A d n) :
    onComplement F (n+1) (logD F n z) = frameExteriorD bL n (onComplement F n z) := by
  apply (formCoordinates bL (n+1)).injective
  funext s
  rw [onComplement_coords,frameExteriorD_coords]
  change algebraMap A S (∑ i : Fin (n+1), (-1:ℤ)^i.val • logField F (s i) _) =
    ∑ i : Fin (n+1), (-1:ℤ)^i.val • frameDerivative bL (s i) (formCoordinates _ _ _ _)
  simp only [map_sum,map_zsmul,logField_map,onComplement_coords]

/-- Isomorphism from the residue-sequence model to W₁ in every degree. -/
def intrinsicLogEquiv (n : ℕ) : LogForms A d n ≃ₗ[K] weightSpace (K:=K) (A:=A) vL n 1 :=
  (LinearEquiv.ofInjective _ (onComplement_injective (S:=S) F n)).trans
    (LinearEquiv.ofEq _ _ (onComplement_range F n))

@[simp] theorem intrinsicLogEquiv_val (n : ℕ) (z : LogForms A d n) :
    (intrinsicLogEquiv (S:=S) F n z).val = onComplement F n z := rfl

theorem intrinsicLogEquiv_d (n : ℕ) (z : LogForms A d n) :
    intrinsicLogEquiv F (n+1) (logD F n z) =
      weightD bL (logBasis_closed F.ambient F.normal F.closed) vL n 1 (intrinsicLogEquiv F n z) := by
  apply Subtype.ext
  exact onComplement_d F n z

/-- Poincaré residue on W₁ as a submodule of genuine punctured forms. -/
def intrinsicResidue (n : ℕ) : weightSpace (K:=K) (A:=A) vL (n+1) 1 →ₗ[K] ⋀[DivisorRing t]^n Ω[DivisorRing t⁄K] :=
  (residue F n).comp (intrinsicLogEquiv F (n+1)).symm.toLinearMap

theorem intrinsicResidue_surjective (n : ℕ) : Function.Surjective (intrinsicResidue (S:=S) F n) :=
  (residue_surjective F n).comp (intrinsicLogEquiv F (n+1)).symm.surjective

theorem intrinsicResidue_d (n : ℕ) (x : weightSpace (K:=K) (A:=A) vL (n+1) 1) :
    intrinsicResidue F (n+1) (weightD bL (logBasis_closed F.ambient F.normal F.closed) vL (n+1) 1 x) =
      -frameExteriorD F.divisor n (intrinsicResidue F n x) := by
  obtain ⟨z,rfl⟩ := (intrinsicLogEquiv F (n+1)).surjective x
  rw [← intrinsicLogEquiv_d]
  simp only [intrinsicResidue,LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply,residue_d]

end
end BinomialPowerSums.CartierFrameResidue
