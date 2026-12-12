import BinomialPowerSums.OrdinaryMiddleTorus
import BinomialPowerSums.MiddleProjectiveDense
import BinomialPowerSums.MiddleDescentDegrees

/-!
# The ordinary cubic torus as a dense open in its period curve

The full torus hypersurface `1 = z(1+u)(1+v)(1+1/(uv))` embeds as
an open subscheme of the smooth projective Dixon pullback. The coordinate
inverse proves the required lifting property over all test algebras.
A geometric point proves nonemptiness, hence density in the integral curve.
-/

namespace BinomialPowerSums.Franel.DixonPullback.Torus
open AlgebraicGeometry CategoryTheory DixonElliptic FullAffine ProjectiveModel
open ProjectivePolynomialChart PeriodSubquotient DifferentialBound ParameterCotangent
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

section Criterion

variable {k R S : Type} [Field k] [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
  (φ : R →ₐ[k] S)

private theorem torus_spec_mono
    (hm : ∀ {A : Type} [CommRing A] [Algebra k A] (g h : S →ₐ[k] A),
      g.comp φ = h.comp φ → g = h) :
    Mono (Spec.map (CommRingCat.ofHom φ.toRingHom)) := by
  have he : Epi (CommRingCat.ofHom φ.toRingHom) := by
    constructor
    intro A g h e
    let : Algebra k A := (h.hom.comp (algebraMap k S)).toAlgebra
    let g' : S →ₐ[k] A := ⟨g.hom, fun x ↦ by
      change g.hom (algebraMap k S x) = h.hom (algebraMap k S x)
      rw [← φ.commutes x]
      exact RingHom.congr_fun (congrArg CommRingCat.Hom.hom e) (algebraMap k R x)⟩
    let h' : S →ₐ[k] A := ⟨h.hom, fun _ ↦ rfl⟩
    have hh : g'.comp φ = h'.comp φ := by
      apply AlgHom.ext
      exact RingHom.congr_fun (congrArg CommRingCat.Hom.hom e)
    exact CommRingCat.hom_ext (congrArg AlgHom.toRingHom (hm g' h' hh))
  have hx : Mono ((CommRingCat.ofHom φ.toRingHom).op) := by infer_instance
  exact (Functor.mono_map_iff_mono Scheme.Spec _).mpr hx

private theorem torus_open_of_lifts [Algebra.FiniteType k R] [Algebra.FiniteType k S]
    (hm : ∀ {A : Type} [CommRing A] [Algebra k A] (g h : S →ₐ[k] A),
      g.comp φ = h.comp φ → g = h)
    (hl : ∀ {A B : Type} [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
      (π : A →ₐ[k] B), Function.Surjective π → (∀ a, IsUnit (π a) → IsUnit a) →
      ∀ (f : R →ₐ[k] A) (p : S →ₐ[k] B), π.comp f = p.comp φ →
      ∃ g : S →ₐ[k] A, g.comp φ = f) :
    IsOpenImmersion (Spec.map (CommRingCat.ofHom φ.toRingHom)) := by
  let : Algebra R S := φ.toAlgebra
  let : IsScalarTower k R S := IsScalarTower.of_algebraMap_eq fun a ↦ (φ.commutes a).symm
  have hs : Algebra.FormallySmooth R S := by
    apply Algebra.FormallySmooth.iff_comp_surjective.mpr
    intro A _ _ I hI p
    let : Algebra k A := ((algebraMap R A).comp (algebraMap k R)).toAlgebra
    let : IsScalarTower k R A := IsScalarTower.of_algebraMap_eq' rfl
    let π := Ideal.Quotient.mkₐ k I
    let f := IsScalarTower.toAlgHom k R A
    have href : ∀ a, IsUnit (π a) → IsUnit a :=
      fun _ ↦ (IsNilpotent.isUnit_quotient_mk_iff (I:=I) ⟨2,hI⟩).mp
    have hp : π.comp f = (p.restrictScalars k).comp φ := by
      apply AlgHom.ext
      intro a
      exact (p.commutes a).symm
    obtain ⟨g,hg⟩ := hl π Ideal.Quotient.mk_surjective href f (p.restrictScalars k) hp
    let g' : S →ₐ[R] A := ⟨g.toRingHom, fun a ↦ DFunLike.congr_fun hg a⟩
    have hπ := hm (π.comp g) (p.restrictScalars k) (by rw [AlgHom.comp_assoc, hg, hp])
    exact ⟨g', AlgHom.ext (fun a ↦ DFunLike.congr_fun hπ a)⟩
  have hfp : Algebra.FinitePresentation k S := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  have hsm : Algebra.Smooth R S :=
    ⟨hs, Algebra.FinitePresentation.of_restrict_scalars_finitePresentation k R S⟩
  have hmono := torus_spec_mono φ hm
  have h : Smooth (Spec.map (CommRingCat.ofHom φ.toRingHom)) := by
    rw [HasRingHomProperty.Spec_iff (P := @Smooth)]
    exact RingHom.smooth_algebraMap.mpr hsm
  exact IsOpenImmersion.of_flat_of_mono _

end Criterion

/-- The ordinary torus projects openly into the full Weierstrass chart. -/
theorem projection_open :
    IsOpenImmersion (Spec.map (CommRingCat.ofHom projection.toRingHom)) := by
  apply torus_open_of_lifts
  · exact fun g h => projection_cancel g h
  · exact fun π => lift_projection π

/-- The torus is nonempty after passing to an algebraic closure. -/
theorem hypersurface_nontrivial : Nontrivial Hypersurface := by
  let L := AlgebraicClosure Base
  let Z := algebraMap Base L (RatFunc.X : Base)
  have hZ : Z ≠ 0 :=
    (map_ne_zero_iff (algebraMap Base L) (algebraMap Base L).injective).mpr RatFunc.X_ne_zero
  have h2Z : 2*Z ≠ 0 := mul_ne_zero (by norm_num) hZ
  let A := (4*Z-1)*(2*Z)⁻¹
  let P : Polynomial L := Polynomial.X^2+Polynomial.C A*Polynomial.X+1
  have hd : P.degree ≠ 0 := by
    intro h
    have hc : P.coeff 2 = 0 := Polynomial.coeff_eq_zero_of_degree_lt (by rw [h]; norm_num)
    simp [P,Polynomial.coeff_one] at hc
  obtain ⟨v,hv⟩ := IsAlgClosed.exists_root P hd
  change P.eval v = 0 at hv
  simp only [P,Polynomial.eval_add,Polynomial.eval_pow,Polynomial.eval_X,
    Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_one] at hv
  have hn : v ≠ 0 := by
    intro h
    simp [h] at hv
  have hA : (2*Z)*A = 4*Z-1 := by
    calc (2*Z)*A = (4*Z-1)*((2*Z)*(2*Z)⁻¹) := by unfold A; ring
         _ = 4*Z-1 := by rw [mul_inv_cancel₀ h2Z,mul_one]
  have he : 2*Z*(v+1)^2 = v := by
    linear_combination (2*Z)*hv-v*hA
  let point : Point (algebraMap Base L (RatFunc.X : Base)) :=
    { u := 1, v := v, ui := 1, vi := v⁻¹,
      hu := by simp, hv := mul_inv_cancel₀ hn,
      hz := by
        change Z*(1+1)*(1+v)*(1+1*v⁻¹)=1
        apply mul_right_cancel₀ hn
        linear_combination he+2*Z*(1+v)*(mul_inv_cancel₀ hn) }
  exact (ofTorus (RatFunc.X : Base) point).toRingHom.domain_nontrivial

abbrev originalTorus := Spec (.of Hypersurface)

/-- Inclusion of the entire ordinary cubic torus in the smooth proper curve. -/
def inclusion : originalTorus ⟶ ordinaryCurve :=
  Spec.map (CommRingCat.ofHom projection.toRingHom) ≫
    chartMap rationalParameter false parameter_ne_zero

def torusStructureMap : originalTorus ⟶ Spec (.of Base) :=
  Spec.map (CommRingCat.ofHom (algebraMap Base Hypersurface))

theorem inclusion_open : IsOpenImmersion inclusion := by
  have := projection_open
  have := chart_open rationalParameter false parameter_ne_zero
  exact IsOpenImmersion.comp _ _

theorem inclusion_over : inclusion ≫ ordinaryStructure = torusStructureMap := by
  rw [inclusion,Category.assoc,chart_over,torusStructureMap,← Spec.map_comp]
  congr 1
  exact CommRingCat.hom_ext (RingHom.ext projection.commutes)

theorem inclusion_dense : IsDominant inclusion := by
  have hdom : IsDomain AffineRing :=
    inferInstanceAs (IsDomain (curve rationalParameter).toAffine.CoordinateRing)
  have hn := hypersurface_nontrivial
  let φ := Spec.map (CommRingCat.ofHom projection.toRingHom)
  have ho : IsOpenImmersion φ := projection_open
  have hd : IsDominant φ := ⟨φ.opensRange.isOpen.dense (Set.range_nonempty _)⟩
  have hc := SignedTorus.chart_dense rationalParameter parameter_ne_zero
  unfold inclusion
  infer_instance

/-- An actual smooth projective compactification of the ordinary torus,
with its closed immersion in projective two-space over ℚ(z). -/
theorem ordinary_cubic_compactification :
    IsOpenImmersion inclusion ∧ IsDominant inclusion ∧
    inclusion ≫ ordinaryStructure = torusStructureMap ∧
    Smooth ordinaryStructure ∧ IsProper ordinaryStructure ∧
    IsClosedImmersion ordinaryPlaneImmersion ∧
    ordinaryPlaneImmersion ≫ structureMap (Option (Fin 2)) Base = ordinaryStructure :=
  ⟨inclusion_open,inclusion_dense,inclusion_over,ordinary_smooth,ordinary_proper,
    ordinaryPlaneImmersion_closed,ordinaryPlaneImmersion_over⟩

attribute [local instance] RelativePeriodAlgebra.rationalParameter
  HasDerivedCategory.standard ordinary_smooth

/-- Proposition 11.3 for the ordinary cubic: the original torus is a dense
open of the smooth projective period curve, and every order-two annihilator
realizes the least module in its actual degree-one de Rham cohomology.
The realization has sharp minimal degree among all smooth realizations. -/
theorem ordinary_cubic_middle {M : Fin (2+1) → Base}
    (hm : RationalOperatorAnnihilates M primarySeries) (hl : M (Fin.last 2) ≠ 0) :
    let D := scalarOperatorConnection (differentialCoefficients M)
    IsOpenImmersion inclusion ∧ IsDominant inclusion ∧
    inclusion ≫ ordinaryStructure = torusStructureMap ∧
    Smooth ordinaryStructure ∧ IsProper ordinaryStructure ∧
    IsClosedImmersion ordinaryPlaneImmersion ∧
    ordinaryPlaneImmersion ≫ structureMap (Option (Fin 2)) Base = ordinaryStructure ∧
    D.IsSubquotientOf (gaussManinConnection ordinaryStructure 1) ∧
    ProjectiveDegree 1 D ∧ IsLeast {n | SmoothDegree n D} 1 := by
  exact ⟨inclusion_open,inclusion_dense,inclusion_over,ordinary_smooth,ordinary_proper,
    ordinaryPlaneImmersion_closed,ordinaryPlaneImmersion_over,
    ordinary_cubic_in_proper_H1 hm hl,ordinary_cubic_projective_least hm hl⟩

/-- Even if arbitrary integer cohomological degrees are allowed, every
smooth quasi-compact realization of the ordinary cubic module has degree
at least one. -/
theorem ordinary_cubic_integer_bound {M : Fin (2+1) → Base}
    (hm : RationalOperatorAnnihilates M primarySeries) (hl : M (Fin.last 2) ≠ 0)
    {X : Scheme.{0}} (p : X ⟶ Spec (.of Base)) [Smooth p] [QuasiCompact p]
    {q : ℤ}
    (h : (scalarOperatorConnection (differentialCoefficients M)).IsSubquotientOf
      (gaussManinConnection p q)) : 1 ≤ q :=
  MiddleDescent.positive_integer_degree p (r := 3) le_rfl (by simp)
    cubic_seed_least_differential_order hm hl h

end
end BinomialPowerSums.Franel.DixonPullback.Torus
