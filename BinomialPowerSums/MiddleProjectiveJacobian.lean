import BinomialPowerSums.DixonDifferentialOverlap
import BinomialPowerSums.MiddleProjectiveTorus
import BinomialPowerSums.MiddleProjectiveDifferential
import Mathlib.Algebra.TrivSqZeroExt.Basic

/-! # Logarithmic Jacobian of the signed torus equation

The two logarithmic partials of H = 1 - t S are defined by varying a
unit and its inverse over the dual numbers. For the convention
dlog(u) ∧ dlog(v) / H = ρ ∧ dH / H the residue is characterized by
dlog(u) = (v ∂H/∂v) ρ and dlog(v) = -(u ∂H/∂u) ρ.
-/

namespace BinomialPowerSums.DixonElliptic.SignedTorus
noncomputable section
variable {R : Type} [CommRing R] {d t : R}

namespace TorusPoint

variable (P : TorusPoint t)

def jacU : R :=
  TrivSqZeroExt.snd (1 - (TrivSqZeroExt.inl t : TrivSqZeroExt R R) *
    signedSymbol (R:=TrivSqZeroExt R R) (P.u,P.u) (P.v,0) (P.ui,-P.ui) (P.vi,0))

def jacV : R :=
  TrivSqZeroExt.snd (1 - (TrivSqZeroExt.inl t : TrivSqZeroExt R R) *
    signedSymbol (R:=TrivSqZeroExt R R) (P.u,0) (P.v,P.v) (P.ui,0) (P.vi,-P.vi))

private theorem derivative (u v i j a b c e τ : R) :
    TrivSqZeroExt.snd (1 - (TrivSqZeroExt.inl τ : TrivSqZeroExt R R) *
      signedSymbol (R:=TrivSqZeroExt R R) (u,a) (v,b) (i,c) (j,e)) =
      2*τ*((1+u)*(1+v)*(1-i*j)) *
        (((1+u)*b+a*(1+v))*(1-i*j)-(1+u)*(1+v)*(i*e+c*j)) := by
  let g := (1+u)*(1+v)*(1-i*j)
  let h := (1+u)*(1+v)*(0-(i*e+c*j)) + ((1+u)*(0+b)+(0+a)*(1+v))*(1-i*j)
  simp only [signedSymbol,sq]
  change 0-(τ*(-(g*h+h*g))+0*(-(g*g))) = _
  unfold g h
  ring

theorem jacU_eq : P.jacU = -2*t*P.branch*((P.u+P.ui*P.vi)*(1+P.v)) := by
  rw [jacU,derivative,branch]
  ring

theorem jacV_eq : P.jacV = -2*t*P.branch*((P.v+P.ui*P.vi)*(1+P.u)) := by
  rw [jacV,derivative,branch]
  ring

end TorusPoint

namespace Point

variable (P : Point d) (h : d^2*t = -1)

include h

theorem jacU : (P.onTorus h).jacU = 2*t*d*(P.j*P.V) := by
  rw [TorusPoint.jacU_eq]
  have hb : (P.onTorus h).branch = d := by
    change -((1+P.u)*(1+P.v)*(1-P.ui*P.vi)) = _
    rw [P.symbol,neg_neg]
  rw [hb]
  have h₁ : P.ui*P.vi = P.x := by
    unfold ui vi
    linear_combination P.x * P.hy
  change -2*t*d*((P.u+P.ui*P.vi)*(1+P.v)) = _
  rw [h₁]
  have he : (P.u+P.x)*(1+P.v) = -(P.j*P.V) := by
    unfold u v V r
    linear_combination (P.i+(P.y-1)*P.i-P.x)*P.hy
  rw [he]
  ring

theorem jacV : (P.onTorus h).jacV = 2*t*d*(P.j*P.V-P.i*P.U) := by
  rw [TorusPoint.jacV_eq]
  have hb : (P.onTorus h).branch = d := by
    change -((1+P.u)*(1+P.v)*(1-P.ui*P.vi)) = _
    rw [P.symbol,neg_neg]
  rw [hb]
  have h₁ : P.ui*P.vi = P.x := by
    unfold ui vi
    linear_combination P.x * P.hy
  change -2*t*d*((P.v+P.ui*P.vi)*(1+P.u)) = _
  rw [h₁]
  have he : (P.v+P.x)*(1+P.u) = P.i*P.U-P.j*P.V := by
    unfold u v V U r s
    linear_combination (P.i+(P.y-1)*P.i-P.x)*P.hy + (1-P.x)*P.j * P.hx
  rw [he]
  ring

end Point

end
end BinomialPowerSums.DixonElliptic.SignedTorus

/-! # The signed cubic residue and the regular differential of the Dixon cubic

The formula is an equality in relative Kähler differentials. The factor
two comes from differentiating the square of the signed Laurent symbol.
It holds on both components after any extension of the base field.
-/

namespace BinomialPowerSums.DixonElliptic.SignedTorus
open scoped KaehlerDifferential
noncomputable section
variable {R : Type} [CommRing R] {d t : R}
variable {M : Type} [AddCommGroup M] [Module R M]

private theorem cancel_scale {a b : R} (he : a*b=1) {m n : M}
    (h : b • m = b • n) : m = n := by
  simpa only [← mul_smul,he,one_smul] using congrArg (a • ·) h

private theorem scale_tangent (h : d^2*t = -1) (a : R) (m w : M) :
    m = (2*t*d*a) • w ↔ d • m + a • ((2:R) • w) = 0 := by
  have hx : d * (2*t*d*a) = -(a*2) := by linear_combination 2*a*h
  constructor
  · rintro rfl
    rw [← mul_smul,hx,neg_smul,mul_smul,neg_add_cancel]
  · intro he
    apply cancel_scale (show -d*t*d=1 by linear_combination -h)
    rw [← mul_smul d _ w,hx,neg_smul,mul_smul]
    exact eq_neg_of_add_eq_zero_left he

private theorem compare_forms (h : d^2*t = -1) (a b : R) (m n w : M) :
    (d • m + (-d*a) • w = 0 ∧ d • n + (d*b) • w = 0) ↔
      (a • w = m ∧ b • w = -n) := by
  have hc := show -d*t*d=1 by linear_combination -h
  constructor
  · rintro ⟨ha,hb⟩
    constructor
    · apply cancel_scale hc
      linear_combination (norm := module) -ha
    · apply cancel_scale hc
      linear_combination (norm := module) hb
  · rintro ⟨ha,hb⟩
    constructor
    · rw [mul_smul,ha,neg_smul,add_neg_cancel]
    · rw [mul_smul,hb,smul_neg,add_neg_cancel]

section Derivation

variable {k : Type} [CommRing k] [Algebra k R] [Module k M]
  (D : Derivation k R M)

namespace Point

variable (P : Point d)

theorem log_u : P.ui • D P.u = P.j • D P.y - P.i • D P.x := by
  have hi := congrArg D P.hx
  rw [D.leibniz,D.map_one_eq_zero] at hi
  unfold ui u
  rw [D.leibniz,map_neg]
  calc
    _ = (P.y*P.j) • (P.x • D P.i) + (P.x*P.i) • (P.j • D P.y) := by module
    _ = _ := by rw [P.hy,P.hx,one_smul,one_smul,eq_neg_of_add_eq_zero_left hi]; module

theorem log_v : P.vi • D P.v = -(P.j • D P.y) := by
  have hj := congrArg D P.hy
  rw [D.leibniz,D.map_one_eq_zero] at hj
  unfold vi v
  rw [map_neg,neg_smul,smul_neg,neg_neg]
  exact eq_neg_of_add_eq_zero_left hj

end Point

/-- The Poincaré residue equations in the original two torus coordinates. -/
def TorusPoint.IsResidue (Q : TorusPoint t) (ρ : M) : Prop :=
  Q.ui • D Q.u = Q.jacV • ρ ∧ Q.vi • D Q.v = -(Q.jacU • ρ)

theorem Point.residue_iff (P : Point d) (h : d^2*t = -1) (ρ : M) :
    (P.onTorus h).IsResidue D ρ ↔
      D P.x = (2*t*d*P.U) • ρ ∧ D P.y = (2*t*d*P.V) • ρ := by
  rw [TorusPoint.IsResidue,P.jacU h,P.jacV h]
  change (P.ui • D P.u = _ ∧ P.vi • D P.v = _) ↔ _
  rw [P.log_u D,P.log_v D]
  constructor
  · rintro ⟨ha,hb⟩
    constructor
    · apply cancel_scale P.hx
      linear_combination (norm := module) -ha - hb
    · apply cancel_scale P.hy
      linear_combination (norm := module) -hb
  · rintro ⟨ha,hb⟩
    rw [ha,hb]
    constructor <;> module

private theorem constant_root (h : d^2*t = -1) (h₂ : IsUnit (2:R))
    (ht : D t = 0) : D d = 0 := by
  have he := congrArg D h
  rw [D.leibniz,ht,smul_zero,zero_add,sq,D.leibniz,map_neg,D.map_one_eq_zero,neg_zero] at he
  obtain ⟨b,hb⟩ := isUnit_iff_exists_inv'.mp h₂
  apply cancel_scale hb
  apply cancel_scale (show -d*(t*d)=1 by linear_combination -h)
  rw [smul_zero]
  linear_combination (norm := module) he

theorem TorusPoint.residue_iff (Q : TorusPoint t) (h₂ : IsUnit (2:R))
    (ht : D t = 0) (ρ : M) :
    Q.IsResidue D ρ ↔
      FullAffine.dy t (Q.onBranch.X t) (Q.onBranch.Y t) • ((2:R) • ρ) = D (Q.onBranch.X t) ∧
      FullAffine.dx (Q.onBranch.X t) (Q.onBranch.Y t) • ((2:R) • ρ) = -D (Q.onBranch.Y t) := by
  have h := Q.branch_equation
  have hr := Q.onBranch.residue_iff D h ρ
  rw [Q.onBranch_onTorus] at hr
  rw [hr,scale_tangent h,scale_tangent h,
    compare_tangent D _ Q.onBranch h₂ h (constant_root D h h₂ ht) ht,compare_forms h]
  rfl

end Derivation

open KaehlerDifferential

variable {k : Type} [Field k] [CharZero k] [Algebra k R] (z : k)
variable (hΔ : z^3 * (1-27*z) ≠ 0)
variable (Q : TorusPoint (algebraMap k R z))

/-- Twice the residue is exactly the pullback of the regular Dixon differential. -/
theorem residue_iff (ρ : Ω[R⁄k]) :
    Q.IsResidue (D k R) ρ ↔ (2:R) • ρ =
      FullAffine.value z hΔ (Q.onBranch.X _) (Q.onBranch.Y _)
        (Q.onBranch.weierstrass Q.branch_equation) := by
  have h₂ : IsUnit (2:R) := by
    simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr (by norm_num : (2:k) ≠ 0)).map
      (algebraMap k R)
  rw [Q.residue_iff (D k R) h₂ ((D k R).map_algebraMap _)]
  constructor
  · rintro ⟨ha,hb⟩
    exact FullAffine.value_unique z hΔ _ _ _ _ ha hb
  · intro he
    rw [he]
    exact FullAffine.value_coordinates _ _ _ _ _

/-- Version in the quadratic coordinates used by the open immersion. -/
theorem Point.residue_value_iff (P : Point d) (h : d^2 * algebraMap k R z = -1)
    (ρ : Ω[R⁄k]) :
    (P.onTorus h).IsResidue (D k R) ρ ↔ (2:R) • ρ =
      FullAffine.value z hΔ (P.X _) (P.Y _) (P.weierstrass h) := by
  have h₂ : IsUnit (2:R) := by
    simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr (by norm_num : (2:k) ≠ 0)).map
      (algebraMap k R)
  have hz := (D k R).map_algebraMap z
  rw [Point.residue_iff,scale_tangent h,scale_tangent h,
    compare_tangent (D k R) _ P h₂ h (constant_root _ h h₂ hz) hz,compare_forms h]
  constructor
  · rintro ⟨ha,hb⟩
    exact FullAffine.value_unique z hΔ _ _ _ _ ha hb
  · intro he
    rw [he]
    exact FullAffine.value_coordinates _ _ _ _ _

include hΔ in
theorem unique_residue : ∃! ρ : Ω[R⁄k], Q.IsResidue (D k R) ρ := by
  have h₂ : IsUnit (2:R) := by
    simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr (by norm_num : (2:k) ≠ 0)).map
      (algebraMap k R)
  obtain ⟨b,hb⟩ := isUnit_iff_exists_inv'.mp h₂
  let w := FullAffine.value z hΔ (Q.onBranch.X _) (Q.onBranch.Y _)
    (Q.onBranch.weierstrass Q.branch_equation)
  have he : (2:R) • b • w = w := by rw [← mul_smul,mul_comm,hb,one_smul]
  refine ⟨b • w,(residue_iff z hΔ Q _).mpr he,fun ρ hρ ↦ ?_⟩
  exact cancel_scale hb (((residue_iff z hΔ Q _).mp hρ).trans he.symm)

end
end BinomialPowerSums.DixonElliptic.SignedTorus
