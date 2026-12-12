import BinomialPowerSums.MiddleProjectiveRing
import BinomialPowerSums.DixonProjectiveModel
import Mathlib.AlgebraicGeometry.Morphisms.FlatMono

/-! # The signed cubic as an open of the proper Dixon model

The projection to the affine Weierstrass curve is a monomorphism by
uniqueness of the inverse coordinates over every test algebra. The lifting
property proves smoothness of this morphism and hence it is an open
immersion. Composing with a Weierstrass chart gives the projective map.
-/

namespace BinomialPowerSums.DixonElliptic.SignedTorus

open AlgebraicGeometry CategoryTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false

section Criterion

variable {k R S : Type} [Field k] [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
  (φ : R →ₐ[k] S)

private theorem spec_mono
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

private theorem projection_open_of_lifts [Algebra.FiniteType k R] [Algebra.FiniteType k S]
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
  have hmono := spec_mono φ hm
  have h : Smooth (Spec.map (CommRingCat.ofHom φ.toRingHom)) := by
    rw [HasRingHomProperty.Spec_iff (P := @Smooth)]
    exact RingHom.smooth_algebraMap.mpr hsm
  exact IsOpenImmersion.of_flat_of_mono _

end Criterion

variable {k : Type} [Field k] (d t : k) (ht : d^2*t = -1)

theorem projection_open (h₂ : (2:k) ≠ 0) :
    IsOpenImmersion (Spec.map (CommRingCat.ofHom (projection d t ht).toRingHom)) := by
  apply projection_open_of_lifts
  · exact fun g h ↦ projection_cancel d t ht h₂ g h
  · exact fun π ↦ lift_projection d t ht h₂ π

theorem parameter_ne_zero (ht : d^2*t = -1) : t ≠ 0 := by
  intro h
  rw [h, mul_zero] at ht
  exact neg_ne_zero.mpr one_ne_zero ht.symm

/-- The full signed torus on the chosen quadratic branch maps to the
proper projective model. -/
def inclusion := Spec.map (CommRingCat.ofHom (projection d t ht).toRingHom) ≫
  ProjectiveModel.chartMap t false (parameter_ne_zero d t ht)

theorem inclusion_open (h₂ : (2:k) ≠ 0) :
    IsOpenImmersion (inclusion d t ht) := by
  have := projection_open d t ht h₂
  have := ProjectiveModel.chart_open t false (parameter_ne_zero d t ht)
  exact IsOpenImmersion.comp _ _

theorem inclusion_over : inclusion d t ht ≫ ProjectiveModel.toBase t =
    Spec.map (CommRingCat.ofHom (algebraMap k (Coord d))) := by
  rw [inclusion,Category.assoc, ProjectiveModel.chart_over, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  exact RingHom.ext (projection d t ht).commutes

end
end BinomialPowerSums.DixonElliptic.SignedTorus
