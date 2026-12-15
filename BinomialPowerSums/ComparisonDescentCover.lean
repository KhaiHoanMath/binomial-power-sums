import BinomialPowerSums.ComparisonIntegralEtale
import BinomialPowerSums.MiddleDescentSeeds
import BinomialPowerSums.SimpleConstituentSerre

/-! # A finite cover by standard smooth charts

First separate the component through a point in a standard étale
presentation. Then refine the integral open to a standard smooth one.
The actual maps to the
scheme are retained in order to restrict cohomology horizontally.
-/

namespace BinomialPowerSums.AffineComparison
open CategoryTheory AlgebraicGeometry UniversalExterior ParameterCotangent
open RelativePeriodAlgebra PeriodSubquotient MiddleDescent TopologicalSpace
noncomputable section
local notation "K" => RatFunc ℚ
attribute [local instance] HasDerivedCategory.standard rationalParameter
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 750000
set_option maxRecDepth 5000

variable {X : Scheme.{0}} (p : X ⟶ Spec (.of K))

/-- An actual standard smooth affine open over the parameter. -/
structure Chart where
  A : CommRingCat.{0}
  j : Spec A ⟶ X
  immersion : IsOpenImmersion j
  domain : IsDomain A
  standard : (Spec.preimage (j ≫ p)).hom.IsStandardSmooth

attribute [instance] Chart.immersion

variable [Smooth p]

private theorem refine_chart (A : CommRingCat.{0}) [IsDomain A] (j : Spec A ⟶ X)
    [IsOpenImmersion j] (y : Spec A) : ∃ C : Chart p, j y ∈ C.j.opensRange := by
  let φ := Spec.preimage (j ≫ p)
  have hφ : φ.hom.Smooth := by
    apply (HasRingHomProperty.Spec_iff (P := @Smooth)).mp
    rw [show Spec.map φ = j ≫ p from Spec.map_preimage _]
    infer_instance
  obtain ⟨s,hs,h⟩ := hφ.locally_isStandardSmooth
  let z : PrimeSpectrum A := y
  have hn : ¬ s ⊆ z.asIdeal := by
    intro he
    apply z.isPrime.ne_top
    exact top_unique (hs ▸ Ideal.span_le.mpr he)
  obtain ⟨a,ha,hn⟩ := Set.not_subset.mp hn
  let g := CommRingCat.ofHom (algebraMap A (Localization.Away a))
  let u := Spec.map g
  have hstd : (Spec.preimage ((u ≫ j) ≫ p)).hom.IsStandardSmooth := by
    rw [Category.assoc, ← show Spec.map φ = j ≫ p from Spec.map_preimage _,
      ← Spec.map_comp,Spec.preimage_map]
    exact h a ha
  have hy : y ∈ u.opensRange := by
    rw [show u.opensRange = PrimeSpectrum.basicOpen a from
      Scheme.Hom.opensRange_localizationAway (R := A) a]
    exact hn
  obtain ⟨w,hw⟩ := hy
  have ha0 : a ≠ 0 := fun h => hn (h.symm ▸ z.asIdeal.zero_mem)
  exact ⟨⟨_,u ≫ j,by unfold u g; infer_instance,Localization.Away.isDomain ha0,hstd⟩,w,congrArg j hw⟩

private theorem integral_chart (A : CommRingCat.{0}) (j : Spec A ⟶ X)
    [IsOpenImmersion j] (y : Spec A) : ∃ C : Chart p, j y ∈ C.j.opensRange := by
  let φ := Spec.preimage (j ≫ p)
  let _ : Algebra K A := φ.hom.toAlgebra
  have : Algebra.Smooth K A := by
    apply RingHom.smooth_algebraMap.mp
    change φ.hom.Smooth
    apply (HasRingHomProperty.Spec_iff (P := @Smooth)).mp
    rw [show Spec.map φ = j ≫ p from Spec.map_preimage _]
    infer_instance
  let z : PrimeSpectrum A := y
  obtain ⟨f,hf,n,_,_,_⟩ := Algebra.IsSmoothAt.exists_isStandardEtale_mvPolynomial
    (R:=K) (p:=z.asIdeal)
  let u := Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away f)))
  have hy : y ∈ u.opensRange := by
    rw [show u.opensRange = PrimeSpectrum.basicOpen f from
      Scheme.Hom.opensRange_localizationAway (R:=A) f]
    exact hf
  obtain ⟨w,hw⟩ := hy
  let m : PrimeSpectrum (Localization.Away f) := w
  obtain ⟨b,hb,hdom⟩ := etale_integral_neighbourhood (MvPolynomial (Fin n) K)
    (Localization.Away f) m.asIdeal
  let v := Spec.map (CommRingCat.ofHom (algebraMap (Localization.Away f) (Localization.Away b)))
  have hw' : w ∈ v.opensRange := by
    rw [show v.opensRange = PrimeSpectrum.basicOpen b from
      Scheme.Hom.opensRange_localizationAway (R:=.of (Localization.Away f)) b]
    exact hb
  obtain ⟨w',hw'⟩ := hw'
  have : IsOpenImmersion (v ≫ u ≫ j) := by unfold v u; infer_instance
  rw [← hw,← hw']
  exact refine_chart p (.of (Localization.Away b)) (v ≫ u ≫ j) w'

theorem chart_at (x : X) : ∃ C : Chart p, x ∈ C.j.opensRange := by
  obtain ⟨i,y,rfl⟩ := X.affineCover.exists_eq x
  let A := Γ(X.affineCover.X i, ⊤)
  let j : Spec A ⟶ X := (X.affineCover.X i).isoSpec.inv ≫ X.affineCover.f i
  have : IsOpenImmersion j := by unfold j; infer_instance
  have h := integral_chart p A j ((X.affineCover.X i).isoSpec.hom y)
  have he : j ((X.affineCover.X i).isoSpec.hom y) = X.affineCover.f i y := by
    change ((X.affineCover.X i).isoSpec.hom ≫ j) y = _
    rw [show (X.affineCover.X i).isoSpec.hom ≫ j = X.affineCover.f i by
      unfold j
      rw [← Category.assoc, Iso.hom_inv_id, Category.id_comp]]
  rw [he] at h
  exact h

theorem finite_charts [QuasiCompact p] :
    ∃ (I : Type) (_ : Fintype I) (C : I → Chart p), ⨆ i, (C i).j.opensRange = ⊤ := by
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace p
  choose C hC using chart_at p
  have hc : Set.univ ⊆ ⋃ x : X, ((C x).j.opensRange : Set X) :=
    fun x _ => Set.mem_iUnion.mpr ⟨x,hC x⟩
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover
    (fun x => ((C x).j.opensRange : Set X)) (fun x => (C x).j.opensRange.isOpen) hc
  refine ⟨s,inferInstance,fun i => C i.val,top_unique ?_⟩
  intro x _
  obtain ⟨y,hy,hxy⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ x))
  exact (le_iSup (fun i : s => (C i.val).j.opensRange) ⟨y,hy⟩) hxy

end
end BinomialPowerSums.AffineComparison
