import BinomialPowerSums.CartierIntrinsicResidue

/-! # The regular inclusion in the intrinsic residue sequence

Under logarithmic coefficient realization, the first arrow is precisely
pullback to A[1/t]. This identifies the kernel of Poincaré residue inside
the actual punctured exterior forms. -/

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

private def normalFactor (t : A) {m : ℕ} (s : Fin m ↪o Fin (d+1)) : A :=
  if ∃ i, s i=0 then t else 1

private theorem factor_prod (s : Fin n ↪o Fin (d+1)) :
    (∏ j : Fin n, if s j=0 then t else 1) = normalFactor t s := by
  have e := Fintype.prod_ite_eq_ite_exists (fun j => s j=0) (fun _ _ hi hj => s.injective (hi.trans hj.symm)) t
  by_cases h : ∃ j, s j = 0 <;> simpa [normalFactor,h] using e

private theorem localized_coord (i : Fin (d+1)) (z : Ω[A⁄K]) :
    (bL).coord i (KaehlerDifferential.map K K A S z) =
      algebraMap A S ((if i=0 then t else 1) * F.ambient.coord i z) := by
  rw [Module.Basis.coord_apply,logBasis,Module.Basis.repr_unitsSMul,Module.Basis.ofIsLocalizedModule_repr_apply]
  change (if i=0 then (equation (S:=S) t)⁻¹ else 1)⁻¹ • _ = _
  by_cases h : i=0
  · simp [h,Units.smul_def,smul_eq_mul,Module.Basis.coord_apply]
  · simp [h,Module.Basis.coord_apply]

/-- Restriction of a regular form to the complement multiplies precisely the
normal wedge coefficients by t in the logarithmic coframe. -/
private theorem localized_coords (x : ⋀[A]^n Ω[A⁄K]) (s : Fin n ↪o Fin (d+1)) :
    formCoordinates bL n (exteriorPullback K A S n x) s =
      algebraMap A S (normalFactor t s * formCoordinates F.ambient n x s) := by
  let p := algebraMap A S
  have hx : x ∈ Submodule.span A (Set.range (exteriorPower.ιMulti A n (M:=Ω[A⁄K]))) := by
    rw [exteriorPower.ιMulti_span]; trivial
  induction hx using Submodule.span_induction with
  | mem x h =>
    obtain ⟨w,rfl⟩ := h
    let M := Matrix.of (fun (i j : Fin n) => F.ambient.coord (s j) (w i))
    let v := fun j => if s j=0 then t else 1
    rw [exteriorPullback_wedge,formCoordinates_wedge,formCoordinates_wedge]
    change (Matrix.of (fun i j => (bL).coord (s j) (KaehlerDifferential.map K K A S (w i)))).det = p (normalFactor t s * M.det)
    have hm : Matrix.of (fun i j => (bL).coord (s j) (KaehlerDifferential.map K K A S (w i))) =
        Matrix.of (fun i j => p (v j) * p.mapMatrix M i j) := by
      ext i j
      exact (localized_coord F _ _).trans (map_mul p _ _)
    rw [hm,Matrix.det_mul_row,← map_prod,← RingHom.map_det,← map_mul]
    exact congrArg (fun a => p (a * M.det)) (factor_prod s)
  | zero => simp
  | add x y _ _ hx hy => simp only [map_add,Pi.add_apply,hx,hy,mul_add]
  | smul a x _ hx =>
    simp only [map_smul,Pi.smul_apply]
    rw [← IsScalarTower.algebraMap_smul S a,map_smul,Pi.smul_apply,hx]
    change (algebraMap A S) a * algebraMap A S (normalFactor t s * _) =
      algebraMap A S (normalFactor t s * (a * _))
    rw [← map_mul,mul_left_comm]

theorem onComplement_incl (n : ℕ) (x : ⋀[A]^n Ω[A⁄K]) :
    onComplement (S:=S) F n (incl F n x) = exteriorPullback K A S n x := by
  apply (formCoordinates bL n).injective
  funext s
  rw [onComplement_coords,localized_coords]
  apply congrArg (algebraMap A S)
  apply congrArg (· * formCoordinates F.ambient n x s)
  change @ite A (∃ i, s i=0) _ t 1 = normalFactor t s
  by_cases h : ∃ i, s i=0 <;> simp [normalFactor,h]

/-- A logarithmic form has zero residue exactly when it extends over the chart.
The extension on the right is literal Kähler pullback along A → A[1/t]. -/
theorem intrinsicResidue_exact (n : ℕ) (x : weightSpace (K:=K) (A:=A) vL (n+1) 1) :
    intrinsicResidue F n x = 0 ↔ ∃ w : ⋀[A]^(n+1) Ω[A⁄K], exteriorPullback K A S (n+1) w = x.val := by
  obtain ⟨z,rfl⟩ := (intrinsicLogEquiv F (n+1)).surjective x
  simp only [intrinsicResidue,LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply,
    intrinsicLogEquiv_val]
  change z ∈ (residue F n).ker ↔ _
  rw [residue_ker]
  constructor
  · rintro ⟨w,rfl⟩
    exact ⟨w,(onComplement_incl F _ w).symm⟩
  · rintro ⟨w,hw⟩
    exact ⟨w,onComplement_injective F _ ((onComplement_incl F _ w).trans hw)⟩

end
end BinomialPowerSums.CartierFrameResidue
