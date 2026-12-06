import BinomialPowerSums.ProjectiveCoordinateEvaluation
import BinomialPowerSums.DixonDifferentialOverlap
import BinomialPowerSums.DixonProjectiveModel

/-! # The intersection of the two affine charts of the Dixon cubic

Inverting the affine coordinate y gives the full scheme-theoretic fiber
product. Its second projection takes (x,y) to (tx/y,t²/y).
-/
namespace BinomialPowerSums.DixonElliptic.ProjectiveModel
open MvPolynomial AlgebraicGeometry CategoryTheory ProjectivePolynomialChart FullAffine
noncomputable section
attribute [local instance] MvPolynomial.gradedAlgebra chart_open
set_option backward.isDefEq.respectTransparency false
variable {k R : Type} [Field k] [CommRing R] [Algebra k R] (t : k)

/-- Homogeneous coordinates for a map into the projective cubic. -/
private theorem represented (s : Bool) (c : Idx → R) (w : R) (hw : c (some s)*w=1)
    (φ : FullAffine.Ring t →ₐ[k] R)
    (hu : algebraMap k R t⁻¹ * φ (x t) = c none*w)
    (hv : algebraMap k R t⁻¹ * φ (y t) = c (some (!s))*w) :
    Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ planeMap t s =
      atPivot (k:=k) c (some s) w hw := by
  rw [atPivot_normalized,planeMap,← Category.assoc,← Spec.map_comp]
  congr 2
  apply CommRingCat.hom_ext
  apply MvPolynomial.ringHom_ext
  · intro a
    change φ ((toRing t s) (C a)) = (eval₂Hom (algebraMap k R) (fun j : V s => c j.val*w)) (C a)
    rw [show toRing t s (C a)=algebraMap k (FullAffine.Ring t) a from (toRing t s).commutes a,
      φ.commutes,eval₂Hom_C]
  · rintro ⟨j,hj⟩
    cases j with
    | none =>
      change φ ((toRing t s) (u s)) = (eval₂Hom (algebraMap k R) (fun j : V s => c j.val*w)) (X ⟨none,hj⟩)
      rw [toRing_u,map_mul,φ.commutes,eval₂Hom_X']
      exact hu
    | some j =>
      have he : j = !s := by cases s <;> cases j <;> simp_all
      subst j
      change φ ((toRing t s) (v s)) = (eval₂Hom (algebraMap k R) (fun j : V s => c j.val*w)) (X ⟨some (!s),hj⟩)
      rw [toRing_v,map_mul,φ.commutes,eval₂Hom_X']
      exact hv

/-- The two evaluated chart morphisms agree as maps to the projective scheme. -/
theorem point_transition (ht : t≠0) (a b v : R) (hb : b*v=1)
    (h : equation (algebraMap k R t) a b=0) :
    Spec.map (CommRingCat.ofHom (pointMap t a b h).toRingHom) ≫ chartMap t true ht =
      Spec.map (CommRingCat.ofHom (pointMap t (algebraMap k R t*a*v) ((algebraMap k R t)^2*v)
        (transition_equation _ a b v h hb)).toRingHom) ≫ chartMap t false ht := by
  let τ := algebraMap k R t
  let u := algebraMap k R t⁻¹
  let c : Idx → R := fun j => match j with
    | none => a
    | some false => b
    | some true => τ
  have hτ : τ*u=1 := by dsimp [τ,u]; rw [← map_mul,mul_inv_cancel₀ ht,map_one]
  have ht' : u*τ=1 := by rw [mul_comm,hτ]
  have h₁ := represented t true c u hτ (pointMap t a b h)
    (by rw [pointMap_x]; exact mul_comm ..) (by rw [pointMap_y]; exact mul_comm ..)
  have h₂ := represented t false c v hb (pointMap t (τ*a*v) (τ^2*v) (transition_equation _ a b v h hb))
    (by rw [pointMap_x]; change u*(τ*a*v)=a*v; linear_combination a*v*ht')
    (by rw [pointMap_y]; change u*(τ^2*v)=τ*v; linear_combination τ*v*ht')
  apply (cancel_mono (ReducedCharts.inclusion (closedLocus t))).mp
  rw [Category.assoc,Category.assoc,chartMap,chartMap,ReducedCharts.lift_fac,ReducedCharts.lift_fac]
  exact h₁.trans ((atPivot_eq c (some true) (some false) u v hτ hb).trans h₂.symm)

abbrev OverlapRing := Localization.Away (y t)
private abbrev loc := algebraMap (FullAffine.Ring t) (OverlapRing t)
private abbrev A₀ := loc t (x t)
private abbrev B₀ := loc t (y t)
private abbrev V₀ : OverlapRing t := IsLocalization.Away.invSelf (y t)

theorem overlap_inverse : B₀ t * V₀ t=1 := IsLocalization.Away.mul_invSelf ..
theorem overlap_equation : equation (algebraMap k (OverlapRing t) t) (A₀ t) (B₀ t)=0 := by
  have h := congrArg (loc t) (satisfies t)
  simpa only [equation,map_sub,map_add,map_pow,map_mul,map_zero,
    ← IsScalarTower.algebraMap_apply] using h

/-- The second chart map of the intersection, in the first chart's localized coordinates. -/
def second : FullAffine.Ring t →ₐ[k] OverlapRing t :=
  let τ := algebraMap k (OverlapRing t) t
  pointMap t (τ*A₀ t*V₀ t) (τ^2*V₀ t) (transition_equation _ _ _ _ (overlap_equation t) (overlap_inverse t))

abbrev firstMap := Spec.map (CommRingCat.ofHom (loc t))
abbrev secondMap := Spec.map (CommRingCat.ofHom (second t).toRingHom)

theorem overlap_square (ht : t≠0) :
    firstMap t ≫ chartMap t true ht = secondMap t ≫ chartMap t false ht := by
  have h := point_transition t ht _ _ _ (overlap_inverse t) (overlap_equation t)
  have he : pointMap t (A₀ t) (B₀ t) (overlap_equation t) =
      IsScalarTower.toAlgHom k (FullAffine.Ring t) (OverlapRing t) :=
    point_ext t _ _ (pointMap_x ..) (pointMap_y ..)
  rw [he] at h
  exact h

/-- The regular forms from the actual two projections to the full charts
have opposite signs in the relative cotangent module of their intersection. -/
theorem overlap_forms (hΔ : t^3*(1-27*t)≠0) :
    pullForm t (second t) (invariantForm t hΔ) =
      -pullForm t (IsScalarTower.toAlgHom k (FullAffine.Ring t) (OverlapRing t)) (invariantForm t hΔ) := by
  have he : pointMap t (A₀ t) (B₀ t) (overlap_equation t) =
      IsScalarTower.toAlgHom k (FullAffine.Ring t) (OverlapRing t) :=
    point_ext t _ _ (pointMap_x ..) (pointMap_y ..)
  rw [← he]
  exact value_transition t hΔ _ _ _ (overlap_equation t) (overlap_inverse t)

/-- The affine intersection maps onto the intersection of the two chart images. -/
theorem overlap_opensRange (ht : t≠0) :
    (firstMap t ≫ chartMap t true ht).opensRange =
      (chartMap t true ht).opensRange ⊓ (chartMap t false ht).opensRange := by
  let := chart_open t true ht
  have hr : (firstMap t).opensRange = PrimeSpectrum.basicOpen (y t) :=
    Scheme.Hom.opensRange_localizationAway (R := .of (FullAffine.Ring t)) (y t)
  rw [Scheme.Hom.opensRange_comp,hr,
    ← chart_intersection t true ht,Scheme.Hom.image_preimage_eq_opensRange_inf]
  rfl

/-- The localized coordinate ring represents the actual fiber product of the affine charts. -/
theorem overlap_isPullback (ht : t≠0) :
    IsPullback (secondMap t) (firstMap t) (chartMap t false ht) (chartMap t true ht) := by
  let := chart_open t false ht
  refine IsOpenImmersion.isPullback _ _ _ _ (overlap_square t ht) ?_
  exact (chart_intersection t true ht).trans
    (Scheme.Hom.opensRange_localizationAway (R := .of (FullAffine.Ring t)) (y t)).symm

end
end BinomialPowerSums.DixonElliptic.ProjectiveModel
