import BinomialPowerSums.DixonProjectiveModel
import BinomialPowerSums.DixonDifferentialOverlap
import BinomialPowerSums.DixonEllipticResidue

/-! # The Dixon period on the full affine charts of a smooth proper cubic

The invariant differential generates the relative cotangent module throughout
each of the two full charts. It restricts to the de Rham class paired with
Dixon's formal period on the principal étale open.
-/
namespace BinomialPowerSums.DixonElliptic
open AlgebraicGeometry CategoryTheory MvPolynomial
open scoped KaehlerDifferential
noncomputable section
namespace FullAffine

variable {k : Type} [Field k] (t : k) (hΔ : t^3*(1-27*t)≠0)

/-- The regular invariant differential generates the whole cotangent module. -/
theorem span_invariant :
    Submodule.span (Ring t) {invariantForm t hΔ} = ⊤ := by
  let M := Submodule.span (Ring t) {invariantForm t hΔ}
  let D := KaehlerDifferential.D k (Ring t)
  have hw : invariantForm t hΔ ∈ M := Submodule.subset_span (Set.mem_singleton _)
  obtain ⟨hx,hy⟩ := invariantForm_coordinates t hΔ
  have hx' : D (x t) ∈ M := hx ▸ M.smul_mem _ hw
  have hy' : D (y t) ∈ M := by
    have h : -D (y t) ∈ M := hy ▸ M.smul_mem _ hw
    exact M.neg_mem_iff.mp h
  have ht : t≠0 := by rintro rfl; simp at hΔ
  let φ := ProjectiveModel.toRing t true
  apply top_unique
  rw [← KaehlerDifferential.span_range_derivation k (Ring t),Submodule.span_le]
  rintro _ ⟨z,rfl⟩
  obtain ⟨p,rfl⟩ := ProjectiveModel.surj_toRing t true ht z
  change D (φ p) ∈ M
  induction p using MvPolynomial.induction_on with
  | C a =>
    change D (φ (algebraMap k _ a)) ∈ M
    rw [φ.commutes,D.map_algebraMap]
    exact M.zero_mem
  | add p q hp hq => simpa only [map_add] using M.add_mem hp hq
  | mul_X p j hp =>
    rw [map_mul,Derivation.leibniz]
    refine M.add_mem (M.smul_mem _ ?_) (M.smul_mem _ hp)
    change D (ProjectiveModel.toRing t true (X j)) ∈ M
    have hj : j.val=none ∨ j.val=some false := by
      obtain ⟨i,hi⟩ := j
      cases i with
      | none => exact Or.inl rfl
      | some s =>
        cases s with
        | false => exact Or.inr rfl
        | true => exact (hi rfl).elim
    rcases hj with hj | hj
    · have he : j=⟨none,by simp⟩ := Subtype.ext hj
      subst j
      change D (ProjectiveModel.toRing t true (ProjectiveModel.u true)) ∈ M
      rw [ProjectiveModel.toRing_u,Derivation.leibniz,D.map_algebraMap,smul_zero,add_zero]
      exact M.smul_mem _ hx'
    · have he : j=⟨some false,by simp⟩ := Subtype.ext hj
      subst j
      change D (ProjectiveModel.toRing t true (ProjectiveModel.v true)) ∈ M
      rw [ProjectiveModel.toRing_v,Derivation.leibniz,D.map_algebraMap,smul_zero,add_zero]
      exact M.smul_mem _ hy'

include hΔ in
/-- On either full affine chart all relative forms in degrees at least two vanish. -/
theorem higherForm_eq_zero (n : ℕ) (hn : 2 ≤ n) (z : ⋀[Ring t]^n Ω[Ring t⁄k]) : z=0 := by
  have h := exteriorPower.ιMulti_span_of_span (Ring t) n Ω[Ring t⁄k] (span_invariant t hΔ)
  have hz : z ∈ (⊥ : Submodule (Ring t) _) := by
    apply (show (⊤ : Submodule (Ring t) (⋀[Ring t]^n Ω[Ring t⁄k])) ≤ ⊥ from ?_) Submodule.mem_top
    rw [← h,Submodule.span_le]
    rintro _ ⟨w,hw,rfl⟩
    have he (i : Fin n) : w i = invariantForm t hΔ := hw (Set.mem_range_self i)
    have h₀ : 0 < n := by omega
    have h₁ : 1 < n := by omega
    exact (exteriorPower.ιMulti (Ring t) n).map_eq_zero_of_eq w
      ((he ⟨0,h₀⟩).trans (he ⟨1,h₁⟩).symm) (by intro he; have := congrArg Fin.val he; simp at this)
  exact hz

end FullAffine
namespace Affine
open FullAffine EtaleCurveDeRham
open scoped PowerSeries
attribute [local instance] RelativePeriodAlgebra.rationalParameter

theorem generic_discriminant : (RatFunc.X : K)^3*(1-27*RatFunc.X)≠0 := by
  rw [← discriminant]
  exact (curve (RatFunc.X : K)).isUnit_Δ.ne_zero

theorem coordinates_satisfy : FullAffine.equation (algebraMap K A RatFunc.X) Affine.x Affine.y=0 := by
  have e := chart.hasMap_X.1
  change Polynomial.aeval y W.polynomial = 0 at e
  simp only [WeierstrassCurve.Affine.polynomial, curve, W, map_sub, map_add, map_mul,
    map_pow, Polynomial.aeval_X, Polynomial.aeval_C, map_one, map_zero, one_mul, zero_mul, add_zero] at e
  exact e

/-- The full-chart differential evaluated on the principal étale open. -/
def restrictedForm : Ω[A⁄K] :=
  value RatFunc.X generic_discriminant Affine.x Affine.y coordinates_satisfy

theorem restrictedForm_eq : restrictedForm = Affine.inverseY • KaehlerDifferential.D K A Affine.x := by
  have h := (value_coordinates RatFunc.X generic_discriminant Affine.x Affine.y coordinates_satisfy).1
  change Affine.Y • restrictedForm = _ at h
  rw [← h,smul_smul,mul_comm,Y_mul_inverse,one_smul]

theorem restricted_class : (KaehlerDifferential.D K A).toLinearMap.range.mkQ restrictedForm =
    invariantClass := by
  rw [restrictedForm_eq]
  unfold invariantClass classOf
  congr 1

/-- The affine de Rham restriction of the regular chart form has Dixon's entire
alternating cubic power series as its residue period. -/
theorem pairing_restrictedForm :
    FormalResidue.pairing ((KaehlerDifferential.D K A).toLinearMap.range.mkQ restrictedForm) =
      HahnSeries.ofPowerSeries ℤ ℚ (PowerSeries.mk fun n ↦ (alternating 3 n : ℚ)) := by
  rw [restricted_class,FormalResidue.pairing_invariantClass]

/-- The restriction detects a nonzero de Rham class by its constant term. -/
theorem restricted_class_ne_zero :
    (KaehlerDifferential.D K A).toLinearMap.range.mkQ restrictedForm ≠ 0 := by
  intro hz
  have h := pairing_restrictedForm
  rw [hz,map_zero] at h
  have hc := congrArg (fun f : FormalResidue.L => f.coeff ((0 : ℕ) : ℤ)) h
  rw [HahnSeries.ofPowerSeries_apply_coeff,PowerSeries.coeff_mk] at hc
  exact (show (alternating 3 0 : ℚ) ≠ 0 by exact_mod_cast (alternating_three_pos 0).ne') hc.symm

/-- The ring map to the étale de Rham chart is the principal localization
followed by the presentation isomorphism. -/
theorem pointMap_is_localization :
    (pointMap RatFunc.X Affine.x Affine.y coordinates_satisfy).toRingHom =
      chartEquiv.symm.toRingHom.comp (algebraMap W.CoordinateRing
        (Localization.Away (WeierstrassCurve.Affine.CoordinateRing.mk W W.polynomial.derivative))) := by
  let R := W.CoordinateRing
  let L := Localization.Away (WeierstrassCurve.Affine.CoordinateRing.mk W W.polynomial.derivative)
  let ψ := chartEquiv.symm.toAlgHom.comp (IsScalarTower.toAlgHom (Polynomial K) R L)
  have h : pointMap RatFunc.X Affine.x Affine.y coordinates_satisfy = ψ.restrictScalars K := by
    apply point_ext
    · rw [pointMap_x]
      exact (ψ.commutes Polynomial.X).symm
    · rw [pointMap_y]
      change Affine.y = chartEquiv.symm (algebraMap R L (AdjoinRoot.root W.polynomial))
      apply chartEquiv.injective
      rw [AlgEquiv.apply_symm_apply]
      change chart.equivAwayAdjoinRoot chart.X =
        algebraMap (AdjoinRoot chart.f) (Localization.Away (AdjoinRoot.mk chart.f chart.g)) (AdjoinRoot.root chart.f)
      exact chart.lift_X (S := Localization.Away (AdjoinRoot.mk chart.f chart.g)) _ ⟨by
        rw [Polynomial.aeval_algebraMap_apply,AdjoinRoot.aeval_eq,AdjoinRoot.mk_self,map_zero], by
        rw [Polynomial.aeval_algebraMap_apply,AdjoinRoot.aeval_eq]
        exact IsLocalization.Away.algebraMap_isUnit ..⟩
  exact congrArg AlgHom.toRingHom h

/-- The period chart is an actual open subscheme of the smooth proper curve. -/
def chartInSmoothProper :
    Spec (.of A) ⟶ ProjectiveModel.model (RatFunc.X : K) :=
  Spec.map (CommRingCat.ofHom (pointMap RatFunc.X Affine.x Affine.y coordinates_satisfy).toRingHom) ≫
    ProjectiveModel.chartMap RatFunc.X true RatFunc.X_ne_zero

instance : IsOpenImmersion chartInSmoothProper := by
  have := ProjectiveModel.chart_open (RatFunc.X : K) true RatFunc.X_ne_zero
  unfold chartInSmoothProper
  rw [pointMap_is_localization,CommRingCat.ofHom_comp,Spec.map_comp]
  have : IsIso (CommRingCat.ofHom chartEquiv.symm.toRingHom) :=
    inferInstanceAs (IsIso chartEquiv.toRingEquiv.toCommRingCatIso.inv)
  infer_instance

end Affine
end
end BinomialPowerSums.DixonElliptic
