import BinomialPowerSums.DixonInvariantForm

/-! # Change of charts for the invariant form of the Dixon cubic

In the two coordinate charts of the homogeneous cubic
`YZ(X + Y + Z) = tX³`, the coordinates change by
`(a,b) ↦ (t a/b, t²/b)`. The regular invariant forms are negatives of
each other. All identities hold over arbitrary coefficient algebras on the
overlap, including rings with nilpotents.
-/
namespace BinomialPowerSums.DixonElliptic.FullAffine
open scoped KaehlerDifferential
open KaehlerDifferential
noncomputable section
variable {k : Type} [Field k] (t : k) (hΔ : t^3*(1-27*t)≠0)
variable {R : Type} [CommRing R] [Algebra k R]

/-- Pull the universal relative one-form back along a point of the affine cubic. -/
def pullForm (φ : Ring t →ₐ[k] R) (w : Ω[Ring t⁄k]) : Ω[R⁄k] :=
  letI := φ.toAlgebra
  letI := IsScalarTower.of_algebraMap_eq' (R:=k) (S:=Ring t) (A:=R) φ.comp_algebraMap.symm
  map k k (Ring t) R w

private theorem pull_smul (φ : Ring t →ₐ[k] R) (a : Ring t) (w : Ω[Ring t⁄k]) :
    pullForm t φ (a • w) = φ a • pullForm t φ w := by
  let := φ.toAlgebra
  let := IsScalarTower.of_algebraMap_eq' (R:=k) (S:=Ring t) (A:=R) φ.comp_algebraMap.symm
  change map k k (Ring t) R (a • w)=_
  rw [map_smul]
  exact (IsScalarTower.algebraMap_smul R a _).symm

private theorem pull_D (φ : Ring t →ₐ[k] R) (a : Ring t) :
    pullForm t φ (D k _ a)=D k R (φ a) := by
  let := φ.toAlgebra
  let := IsScalarTower.of_algebraMap_eq' (R:=k) (S:=Ring t) (A:=R) φ.comp_algebraMap.symm
  exact map_D k k (Ring t) R a

private theorem pull_neg (φ : Ring t →ₐ[k] R) (w : Ω[Ring t⁄k]) :
    pullForm t φ (-w) = -pullForm t φ w := by
  let := φ.toAlgebra
  let := IsScalarTower.of_algebraMap_eq' (R:=k) (S:=Ring t) (A:=R) φ.comp_algebraMap.symm
  exact map_neg (map k k (Ring t) R) w

/-- Evaluation of the invariant form at an algebra-valued point. -/
def value (a b : R) (h : equation (algebraMap k R t) a b=0) : Ω[R⁄k] :=
  pullForm t (pointMap t a b h) (invariantForm t hΔ)

theorem value_coordinates (a b : R) (h : equation (algebraMap k R t) a b=0) :
    dy (algebraMap k R t) a b • value t hΔ a b h = D k R a ∧
      dx a b • value t hΔ a b h = -(D k R b) := by
  let φ := pointMap t a b h
  have h₁ := congrArg (pullForm t φ) (invariantForm_coordinates t hΔ).1
  have h₂ := congrArg (pullForm t φ) (invariantForm_coordinates t hΔ).2
  simp only [pull_smul,pull_D,pull_neg,dy,dx,map_add,map_sub,map_mul,map_ofNat,
    map_pow,AlgHom.commutes,φ,pointMap_x,pointMap_y] at h₁ h₂
  exact ⟨h₁,h₂⟩

theorem value_unique (a b : R) (h : equation (algebraMap k R t) a b=0) (w : Ω[R⁄k])
    (ha : dy (algebraMap k R t) a b • w = D k R a)
    (hb : dx a b • w = -(D k R b)) : w = value t hΔ a b h := by
  obtain ⟨u,v,hp⟩ := partials t hΔ
  let φ := pointMap t a b h
  have e := congrArg φ hp
  simp only [map_add,map_mul,map_one,dx,dy,map_sub,map_pow,map_ofNat,AlgHom.commutes,
    φ,pointMap_x,pointMap_y] at e
  change φ u * dx a b + φ v * dy (algebraMap k R t) a b = 1 at e
  calc
    w = (φ u * dx a b + φ v * dy (algebraMap k R t) a b) • w := by rw [e,one_smul]
    _ = φ u • (-(D k R b)) + φ v • D k R a := by rw [add_smul,mul_smul,mul_smul,ha,hb]
    _ = _ := by rw [← (value_coordinates t hΔ a b h).1, ← (value_coordinates t hΔ a b h).2,
          ← mul_smul,← mul_smul,← add_smul,e,one_smul]

theorem transition_equation (τ a b v : R) (h : equation τ a b=0) (hv : b*v=1) :
    equation τ (τ*a*v) (τ^2*v)=0 := by
  dsimp [equation] at h ⊢
  linear_combination τ^3*v^3*h - τ^3*v*(a*v+b*v+τ*v+1)*hv

/-- The two regular chart forms agree after choosing opposite signs on the two
charts, as elements of the actual relative Kähler module of the overlap. -/
theorem value_transition (a b v : R) (h : equation (algebraMap k R t) a b=0)
    (hv : b*v=1) :
    value t hΔ (algebraMap k R t*a*v) ((algebraMap k R t)^2*v)
      (transition_equation _ a b v h hv) = -value t hΔ a b h := by
  let τ := algebraMap k R t
  let w := value t hΔ a b h
  obtain ⟨ha,hb⟩ := value_coordinates t hΔ a b h
  change dy τ a b • w = D k R a at ha
  change dx a b • w = -(D k R b) at hb
  have hdv : D k R v = (v^2*dx a b) • w := by
    have e := congrArg (D k R) hv
    simp only [Derivation.leibniz,Derivation.map_one_eq_zero] at e
    have e' := congrArg (v • ·) e
    simp only [smul_add,smul_smul,smul_zero,mul_comm v b,hv,one_smul] at e'
    linear_combination (norm := module) e' - v^2 • hb
  have hda : D k R (τ*a*v) = (τ*(v*dy τ a b + a*v^2*dx a b)) • w := by
    dsimp only [τ]
    simp only [Derivation.leibniz,Derivation.map_algebraMap,smul_zero,add_zero,hdv,← ha]
    dsimp only [τ] at *
    module
  have hdb : D k R (τ^2*v) = (τ^2*v^2*dx a b) • w := by
    simp only [Derivation.leibniz,Derivation.leibniz_pow,τ,Derivation.map_algebraMap,smul_zero,
      add_zero,hdv,smul_smul]
    congr 1
    ring
  have e₁ : τ*(v*dy τ a b+a*v^2*dx a b) = -dy τ (τ*a*v) (τ^2*v) := by
    change equation τ a b = 0 at h
    dsimp [equation] at h
    dsimp [dy,dx]
    linear_combination 3*τ*v^2*h + τ*(-3*b*v-1-2*a*v-3*τ*v)*hv
  have e₂ : τ^2*v^2*dx a b = dx (τ*a*v) (τ^2*v) := by
    dsimp [dx]
    linear_combination τ^2*v*hv
  symm
  apply value_unique
  · rw [hda,e₁,neg_smul,smul_neg]
  · rw [hdb,e₂,smul_neg]

end
end BinomialPowerSums.DixonElliptic.FullAffine
