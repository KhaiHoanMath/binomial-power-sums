import BinomialPowerSums.DixonEllipticDeRham
import Mathlib.RingTheory.Smooth.Basic
/-! # Smoothness of the full affine Dixon cubic
The two partial derivatives generate the unit ideal. A simultaneous Newton
correction of the two affine coordinates lifts points through square-zero
ideals, including the ramification points of the projection onto the x-line.
-/
namespace BinomialPowerSums.DixonElliptic.FullAffine
open Polynomial AlgebraicGeometry
noncomputable section
variable {k : Type} [Field k] (t : k)
abbrev F := (curve t).toAffine.polynomial
abbrev Ring := AdjoinRoot (F t)
def x : Ring t := AdjoinRoot.of (F t) X
def y : Ring t := AdjoinRoot.root (F t)
def equation {C : Type*} [CommRing C] (τ a b : C) : C := b^2+(a+τ)*b-a^3
def dx {C : Type*} [CommRing C] (a b : C) : C := b-3*a^2
def dy {C : Type*} [CommRing C] (τ a b : C) : C := 2*b+a+τ

theorem satisfies : equation (algebraMap k (Ring t) t) (x t) (y t) = 0 := by
  let φ := AdjoinRoot.mk (F t)
  have h : φ (F t) = 0 := AdjoinRoot.mk_self
  have hp : F t = X^2 + C (X+C t)*X - C (X^3) := by
    simp [F,curve,WeierstrassCurve.Affine.polynomial]
  have hh := (congrArg φ hp).symm.trans h
  simp only [map_sub,map_add,map_pow,map_mul] at hh
  change y t^2+(x t+algebraMap k (Ring t) t)*(y t)-(x t)^3=0
  have hx : φ (C X) = x t := rfl
  have hy : φ X = y t := rfl
  have hc : φ (C (C t)) = algebraMap k (Ring t) t := rfl
  rw [hx,hy,hc] at hh
  exact hh

theorem partials (hΔ : t^3*(1-27*t)≠0) :
    ∃ u v : Ring t, u*dx (x t) (y t)+v*dy (algebraMap k (Ring t) t) (x t) (y t)=1 := by
  let : (curve t).IsElliptic := ⟨isUnit_iff_ne_zero.mpr ((discriminant t).symm ▸ hΔ)⟩
  obtain ⟨u,v,h⟩ := Ideal.mem_span_pair.mp ((Ideal.eq_top_iff_one _).mp
    (WeierstrassProjectiveClosure.affine_jacobian_span (curve t)))
  refine ⟨u,v,?_⟩
  change u*(y t-3*(x t)^2)+v*(2*y t+x t+algebraMap k (Ring t) t)=1
  have hx : AdjoinRoot.mk (F t) (curve t).toAffine.polynomialX = y t-3*(x t)^2 := by
    simp only [WeierstrassCurve.Affine.polynomialX,curve,map_sub,map_mul,map_pow,
      map_one,map_zero,one_mul,mul_zero,zero_mul,add_zero,map_ofNat]
    rfl
  have hy : AdjoinRoot.mk (F t) (curve t).toAffine.polynomialY = 2*y t+x t+algebraMap k (Ring t) t := by
    simp only [WeierstrassCurve.Affine.polynomialY,curve,map_add,map_mul,map_one,one_mul,map_ofNat]
    change 2*y t + (x t+_) = _
    abel
  exact (hx ▸ hy ▸ h)

variable {C : Type*} [CommRing C] [Algebra k C]
/-- The morphism of coordinate rings defined by a point satisfying the affine equation. -/
def pointMap (a b : C) (h : equation (algebraMap k C t) a b = 0) : Ring t →ₐ[k] C :=
  AdjoinRoot.liftAlgHom (F t) (aeval a) b <| by
    simpa [F, WeierstrassCurve.Affine.polynomial,curve,equation,Polynomial.eval₂_pow] using h

@[simp] theorem pointMap_x (a b : C) (h) : pointMap t a b h (x t) = a := by
  simp [pointMap,x,AdjoinRoot.liftAlgHom_of]
@[simp] theorem pointMap_y (a b : C) (h) : pointMap t a b h (y t) = b := by
  simp [pointMap,y,AdjoinRoot.liftAlgHom_root]

theorem point_ext (f g : Ring t →ₐ[k] C) (hx : f (x t)=g (x t)) (hy : f (y t)=g (y t)) : f=g :=
  AdjoinRoot.algHom_ext' (Polynomial.algHom_ext hx) hy

private theorem correction {T : Type*} [CommRing T] (τ a b u v h : T)
    (he : equation τ a b = h) (hsq : h*h=0) (hj : h*(1-u*dx a b-v*dy τ a b)=0) :
    equation τ (a-u*h) (b-v*h) = 0 := by
  dsimp [equation,dx,dy] at *
  linear_combination he + hj + (v*v+u*v-3*a*u^2+u^3*h)*hsq

theorem smooth (hΔ : t^3*(1-27*t)≠0) : Algebra.Smooth k (Ring t) := by
  refine ⟨Algebra.FormallySmooth.iff_comp_surjective.mpr ?_, inferInstance⟩
  intro C _ _ I hI f
  let π := Ideal.Quotient.mkₐ k I
  obtain ⟨u,v,hbez⟩ := partials t hΔ
  obtain ⟨a,ha⟩ := Ideal.Quotient.mk_surjective (f (x t))
  obtain ⟨b,hb⟩ := Ideal.Quotient.mk_surjective (f (y t))
  obtain ⟨U,hU⟩ := Ideal.Quotient.mk_surjective (f u)
  obtain ⟨V,hV⟩ := Ideal.Quotient.mk_surjective (f v)
  change π a = _ at ha
  change π b = _ at hb
  change π U = _ at hU
  change π V = _ at hV
  let τ := algebraMap k C t
  have hτ : π τ=f (algebraMap k (Ring t) t) := (π.commutes t).trans (f.commutes t).symm
  let e := equation τ a b
  have he : π e = 0 := by
    change π (b^2+(a+τ)*b-a^3)=0
    rw [map_sub,map_add,map_pow,map_mul,map_add,map_pow,hτ]
    rw [ha,hb]
    simpa only [equation,map_zero,map_sub,map_pow,map_add,map_mul] using
      congrArg f (satisfies t)
  have hJ : π (1-U*dx a b-V*dy τ a b)=0 := by
    simp only [dx,dy,map_sub,map_one,map_mul,map_add,map_pow,map_ofNat,hτ]
    rw [ha,hb,hU,hV]
    have h := congrArg f hbez
    simp only [dx,dy,map_one,map_mul,map_add,map_sub,map_pow,map_ofNat] at h
    linear_combination -h
  have hmul {z : C} (hz : π z=0) : e*z=0 := by
    have h := Ideal.mul_mem_mul (Ideal.Quotient.eq_zero_iff_mem.mp he) (Ideal.Quotient.eq_zero_iff_mem.mp hz)
    rwa [← sq, hI, Ideal.mem_bot] at h
  have hcorr := correction τ a b U V e rfl (hmul he) (hmul hJ)
  refine ⟨pointMap t _ _ hcorr, point_ext t _ _ ?_ ?_⟩
  · change π (pointMap t _ _ hcorr (x t))=_
    rw [pointMap_x,map_sub,map_mul,he,mul_zero,sub_zero]
    exact ha
  · change π (pointMap t _ _ hcorr (y t))=_
    rw [pointMap_y,map_sub,map_mul,he,mul_zero,sub_zero]
    exact hb
end
end BinomialPowerSums.DixonElliptic.FullAffine
