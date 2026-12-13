import BinomialPowerSums.OrdinaryMiddleRealization
import BinomialPowerSums.MiddleProjectiveTorus

/-! # Explicit coordinates on the ordinary cubic torus

The homogeneous cubic XYZ-z(X+Y)(Y+Z)(Z+X) is transformed into
Tate's equation by a linear coordinate change of nonzero determinant.
The formulas retain the original two torus coordinates and their inverses.
-/
namespace BinomialPowerSums.Franel.DixonPullback.Torus
open DixonElliptic
noncomputable section
set_option maxHeartbeats 1000000

section Coordinates
variable {R : Type*} [CommRing R]

def cubic (z a b c : R) := a*b*c-z*(a+b)*(b+c)*(c+a)
def tateX (z a b c : R) := -z^2*(a+b+c)
def tateY (z a b c : R) := z^2*(a-z*b-z*c)
def tangent (z a b c : R) := c-z*a-z*b

theorem projective_identity (z a b c : R) :
    tateY z a b c^2*tangent z a b c+
      (1-2*z)*tateX z a b c*tateY z a b c*tangent z a b c+
      z^2*tateY z a b c*tangent z a b c^2-tateX z a b c^3=
      -z^4*(1+z)^2*cubic z a b c := by
  unfold tateX tateY tangent cubic
  ring

def first (z q x y : R) := q^3*y-z*q^2*x
def second (z q x y : R) := (z-1)*q^2*x-q^3*y-z^2
def third (z q x _y : R) := z^2-z*q^2*x

theorem inverse_equation (z q t x y : R) (hq : q=1-2*z) (ht : q^3*t=z^2) :
    cubic z (first z q x y) (second z q x y) (third z q x y)=
      -z^2*(1+z)*q^6*(y^2+(x+t)*y-x^3) := by
  unfold cubic first second third
  subst q
  linear_combination z^2*(1+z)*(1-2*z)^3*y*ht

theorem inverse_tangent (z q x y : R) :
    tangent z (first z q x y) (second z q x y) (third z q x y)=z^2*(1+z) := by
  unfold tangent first second third
  ring

theorem affine_equation (z q g X Y W I : R) (hg : q*g=1) (hI : W*I=1)
    (he : Y^2*W+q*X*Y*W+z^2*Y*W^2-X^3=0) :
    (Y*g^3*I)^2+(X*g^2*I+z^2*g^3)*(Y*g^3*I)-(X*g^2*I)^3=0 := by
  grobner

theorem recover_coordinates (z q g a b c I : R) (hg : q*g=1)
    (hI : tangent z a b c*I=1) :
    first z q (tateX z a b c*g^2*I) (tateY z a b c*g^3*I)=z^2*(1+z)*a*I ∧
    second z q (tateX z a b c*g^2*I) (tateY z a b c*g^3*I)=z^2*(1+z)*b*I ∧
    third z q (tateX z a b c*g^2*I) (tateY z a b c*g^3*I)=z^2*(1+z)*c*I := by
  unfold first second third tateX tateY tangent at *
  constructor
  · grobner
  constructor <;> grobner

def unitInverse {a : R} (h : IsUnit a) : R := ↑(h.unit⁻¹)

theorem mul_unitInverse {a : R} (h : IsUnit a) : a*unitInverse h=1 := by
  change a*↑(h.unit⁻¹)=1
  simpa only [h.unit_spec] using (Units.mul_inv h.unit)

@[ext] structure Point (z : R) where
  u : R
  v : R
  ui : R
  vi : R
  hu : u*ui=1
  hv : v*vi=1
  hz : z*(1+u)*(1+v)*(1+ui*vi)=1

namespace Point
variable {z : R} (P : Point z)

theorem cubic_zero : cubic z 1 P.u (P.u*P.v)=0 := by
  unfold cubic
  linear_combination -(P.u^2*P.v)*P.hz +
    z*P.u*(1+P.u)*(1+P.v)*P.v*P.vi*P.hu+z*P.u*(1+P.u)*(1+P.v)*P.hv

theorem first_sum_unit : IsUnit (1+P.u) := by
  have h : IsUnit (z*(1+P.u)*(1+P.v)*(1+P.ui*P.vi)) := by rw [P.hz]; exact isUnit_one
  simp only [IsUnit.mul_iff] at h
  exact h.1.1.2

def W := tangent z 1 P.u (P.u*P.v)

theorem tangent_unit (hz : IsUnit z) (h1 : IsUnit (1+z)) : IsUnit P.W := by
  let S := 1+P.u
  have he : P.W*(1-S+z*P.W*S+z*(1+2*z)*S^2) = -z^2*(1+z)*S^3 := by
    have hc := P.cubic_zero
    unfold cubic at hc
    unfold W tangent S
    linear_combination -hc
  have hu : IsUnit (P.W*(1-S+z*P.W*S+z*(1+2*z)*S^2)) := by
    rw [he]
    exact ((hz.pow 2).neg.mul h1).mul (P.first_sum_unit.pow 3)
  exact (IsUnit.mul_iff.mp hu).1

def inverseW (hz : IsUnit z) (h1 : IsUnit (1+z)) : R :=
  ↑((P.tangent_unit hz h1).unit⁻¹)

theorem W_inverseW (hz : IsUnit z) (h1 : IsUnit (1+z)) :
    P.W*P.inverseW hz h1=1 := by
  change P.W * ↑((P.tangent_unit hz h1).unit⁻¹)=1
  simpa only [(P.tangent_unit hz h1).unit_spec] using
    (Units.mul_inv (P.tangent_unit hz h1).unit)

def dixonX (g : R) (hz : IsUnit z) (h1 : IsUnit (1+z)) :=
  tateX z 1 P.u (P.u*P.v)*g^2*P.inverseW hz h1

def dixonY (g : R) (hz : IsUnit z) (h1 : IsUnit (1+z)) :=
  tateY z 1 P.u (P.u*P.v)*g^3*P.inverseW hz h1

theorem dixon_equation (g : R) (hg : (1-2*z)*g=1) (hz : IsUnit z) (h1 : IsUnit (1+z)) :
    FullAffine.equation (z^2*g^3) (P.dixonX g hz h1) (P.dixonY g hz h1)=0 := by
  apply affine_equation z (1-2*z) g _ _ _ _ hg (P.W_inverseW hz h1)
  exact (projective_identity z 1 P.u (P.u*P.v)).trans (by rw [P.cubic_zero,mul_zero])

theorem dixon_recover (g : R) (hg : (1-2*z)*g=1) (hz : IsUnit z) (h1 : IsUnit (1+z)) :
    first z (1-2*z) (P.dixonX g hz h1) (P.dixonY g hz h1)=z^2*(1+z)*P.inverseW hz h1 ∧
    second z (1-2*z) (P.dixonX g hz h1) (P.dixonY g hz h1)=z^2*(1+z)*P.u*P.inverseW hz h1 ∧
    third z (1-2*z) (P.dixonX g hz h1) (P.dixonY g hz h1)=z^2*(1+z)*(P.u*P.v)*P.inverseW hz h1 := by
  simpa only [dixonX,dixonY,mul_one] using recover_coordinates z (1-2*z) g 1 P.u (P.u*P.v)
    (P.inverseW hz h1) hg (P.W_inverseW hz h1)


def map {S : Type*} [CommRing S] (f : R →+* S) : Point (f z) where
  u := f P.u
  v := f P.v
  ui := f P.ui
  vi := f P.vi
  hu := by rw [← map_mul,P.hu,map_one]
  hv := by rw [← map_mul,P.hv,map_one]
  hz := by simpa only [map_mul,map_add,map_one] using congrArg f P.hz

theorem map_W {S : Type*} [CommRing S] (f : R →+* S) :
    (P.map f).W=f P.W := by simp only [W,tangent,map,map_sub,map_mul,map_one]

theorem map_inverseW {S : Type*} [CommRing S] (f : R →+* S)
    (hz : IsUnit z) (h1 : IsUnit (1+z)) (hz' : IsUnit (f z)) (h1' : IsUnit (1+f z)) :
    f (P.inverseW hz h1)=(P.map f).inverseW hz' h1' := by
  apply ((P.map f).tangent_unit hz' h1').mul_left_cancel
  rw [(P.map f).W_inverseW,map_W,← map_mul,P.W_inverseW,map_one]

theorem map_dixonX {S : Type*} [CommRing S] (f : R →+* S) (g : R)
    (hz : IsUnit z) (h1 : IsUnit (1+z)) (hz' : IsUnit (f z)) (h1' : IsUnit (1+f z)) :
    f (P.dixonX g hz h1)=(P.map f).dixonX (f g) hz' h1' := by
  unfold dixonX
  rw [map_mul,map_mul,map_pow,P.map_inverseW f hz h1 hz' h1']
  simp only [tateX,map,map_neg,map_mul,map_pow,map_add,map_one]

theorem map_dixonY {S : Type*} [CommRing S] (f : R →+* S) (g : R)
    (hz : IsUnit z) (h1 : IsUnit (1+z)) (hz' : IsUnit (f z)) (h1' : IsUnit (1+f z)) :
    f (P.dixonY g hz h1)=(P.map f).dixonY (f g) hz' h1' := by
  unfold dixonY
  rw [map_mul,map_mul,map_pow,P.map_inverseW f hz h1 hz' h1']
  simp only [tateY,map,map_sub,map_mul,map_pow,map_one]


end Point

def fromPlane (z a b c : R) (ha : IsUnit a) (hb : IsUnit b) (hc : IsUnit c)
    (he : cubic z a b c=0) : Point z where
  u := b*unitInverse ha
  v := c*unitInverse hb
  ui := a*unitInverse hb
  vi := b*unitInverse hc
  hu := by
    have hA := mul_unitInverse ha
    have hB := mul_unitInverse hb
    grobner
  hv := by
    have hB := mul_unitInverse hb
    have hC := mul_unitInverse hc
    grobner
  hz := by
    unfold cubic at he
    have hA := mul_unitInverse ha
    have hB := mul_unitInverse hb
    have hC := mul_unitInverse hc
    grobner

theorem fromPlane_coordinates (z a b c : R) (ha : IsUnit a) (hb : IsUnit b) (hc : IsUnit c)
    (he : cubic z a b c=0) :
    (fromPlane z a b c ha hb hc he).u*a=b ∧
    ((fromPlane z a b c ha hb hc he).u*(fromPlane z a b c ha hb hc he).v)*a=c := by
  change (b*unitInverse ha)*a=b ∧ ((b*unitInverse ha)*(c*unitInverse hb))*a=c
  have hA := mul_unitInverse ha
  have hB := mul_unitInverse hb
  constructor <;> grobner


theorem fromPlane_dixon (z g x y : R) (hg : (1-2*z)*g=1)
    (hz : IsUnit z) (h1 : IsUnit (1+z))
    (ha : IsUnit (first z (1-2*z) x y))
    (hb : IsUnit (second z (1-2*z) x y))
    (hc : IsUnit (third z (1-2*z) x y))
    (he : cubic z (first z (1-2*z) x y) (second z (1-2*z) x y) (third z (1-2*z) x y)=0) :
    let P := fromPlane z _ _ _ ha hb hc he
    P.dixonX g hz h1=x ∧ P.dixonY g hz h1=y := by
  let P := fromPlane z _ _ _ ha hb hc he
  obtain ⟨hB,hC⟩ := fromPlane_coordinates z _ _ _ ha hb hc he
  change P.u*first z (1-2*z) x y=second z (1-2*z) x y at hB
  change (P.u*P.v)*first z (1-2*z) x y=third z (1-2*z) x y at hC
  have hW : P.W*first z (1-2*z) x y=z^2*(1+z) := by
    unfold Point.W tangent
    simp only [first,second,third] at hB hC ⊢
    linear_combination hC-z*hB
  have hX : tateX z 1 P.u (P.u*P.v)*first z (1-2*z) x y=z^2*(1+z)*(1-2*z)^2*x := by
    unfold tateX
    simp only [first,second,third] at hB hC ⊢
    linear_combination -z^2*hB-z^2*hC
  have hY : tateY z 1 P.u (P.u*P.v)*first z (1-2*z) x y=z^2*(1+z)*(1-2*z)^3*y := by
    unfold tateY
    simp only [first,second,third] at hB hC ⊢
    linear_combination -z^3*hB-z^3*hC
  have hI := P.W_inverseW hz h1
  have hi : z^2*(1+z)*P.inverseW hz h1=first z (1-2*z) x y := by
    calc
      _=(P.W*first z (1-2*z) x y)*P.inverseW hz h1 := by rw [hW]
      _=first z (1-2*z) x y*(P.W*P.inverseW hz h1) := by ring
      _=_ := by rw [hI,mul_one]
  have hg2 : (1-2*z)^2*g^2=1 := by rw [← mul_pow,hg]; norm_num
  have hg3 : (1-2*z)^3*g^3=1 := by rw [← mul_pow,hg]; norm_num
  change P.dixonX g hz h1=x ∧ P.dixonY g hz h1=y
  constructor
  · apply ((hz.pow 2).mul h1).mul_left_cancel
    change z^2*(1+z)*(tateX z 1 P.u (P.u*P.v)*g^2*P.inverseW hz h1)=z^2*(1+z)*x
    calc
      _=(tateX z 1 P.u (P.u*P.v)*(z^2*(1+z)*P.inverseW hz h1))*g^2 := by ring
      _=(z^2*(1+z)*(1-2*z)^2*x)*g^2 := by rw [hi,hX]
      _=z^2*(1+z)*x*((1-2*z)^2*g^2) := by ring
      _=_ := by rw [hg2,mul_one]
  · apply ((hz.pow 2).mul h1).mul_left_cancel
    change z^2*(1+z)*(tateY z 1 P.u (P.u*P.v)*g^3*P.inverseW hz h1)=z^2*(1+z)*y
    calc
      _=(tateY z 1 P.u (P.u*P.v)*(z^2*(1+z)*P.inverseW hz h1))*g^3 := by ring
      _=(z^2*(1+z)*(1-2*z)^3*y)*g^3 := by rw [hi,hY]
      _=z^2*(1+z)*y*((1-2*z)^3*g^3) := by ring
      _=_ := by rw [hg3,mul_one]

end Coordinates

open MvPolynomial

variable {k : Type} [Field k] (z : k)

def torusIdeal : Ideal (MvPolynomial (Fin 4) k) :=
  Ideal.span { X 0 * X 2 - 1, X 1 * X 3 - 1,
    1 - C z * ((1+X 0)*(1+X 1)*(1+X 2*X 3)) }

abbrev TorusRing := MvPolynomial (Fin 4) k ⧸ torusIdeal z

def torus : Point (algebraMap k (TorusRing z) z) where
  u := Ideal.Quotient.mk _ (X 0)
  v := Ideal.Quotient.mk _ (X 1)
  ui := Ideal.Quotient.mk _ (X 2)
  vi := Ideal.Quotient.mk _ (X 3)
  hu := by
    rw [← map_mul, ← map_one (Ideal.Quotient.mk (torusIdeal z)), ← sub_eq_zero, ← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  hv := by
    rw [← map_mul, ← map_one (Ideal.Quotient.mk (torusIdeal z)), ← sub_eq_zero, ← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  hz := by
    have h : Ideal.Quotient.mk (torusIdeal z)
        (1 - C z * ((1+X 0)*(1+X 1)*(1+X 2*X 3))) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
    symm
    simpa only [ map_add, map_mul, map_sub, map_one, map_neg, map_pow, sub_eq_zero,mul_assoc]
      using! h

variable {A : Type} [CommRing A] [Algebra k A]
variable (P : Point (algebraMap k A z))

private def evalTorus : MvPolynomial (Fin 4) k →ₐ[k] A := aeval ![P.u, P.v, P.ui, P.vi]

private theorem evalTorus_vanishes : torusIdeal z ≤ RingHom.ker (evalTorus z P) := by
  apply Ideal.span_le.mpr
  rintro _ (rfl | rfl | h)
  · change evalTorus z P _ = 0
    simp [evalTorus,P.hu]
  · change evalTorus z P _ = 0
    simp [evalTorus,P.hv]
  · rw [Set.mem_singleton_iff] at h
    subst h
    change evalTorus z P _ = 0
    simpa [evalTorus, mul_assoc] using sub_eq_zero.mpr P.hz.symm

def ofTorus : TorusRing z →ₐ[k] A :=
  Ideal.Quotient.liftₐ _ (evalTorus z P) (fun _ h ↦ evalTorus_vanishes z P h)

@[simp] theorem ofTorus_u : ofTorus z P (torus z).u = P.u := by
  change aeval ![P.u,P.v,P.ui,P.vi] (X (0:Fin 4) : MvPolynomial (Fin 4) k) = _
  rw [aeval_X]
  rfl

@[simp] theorem ofTorus_v : ofTorus z P (torus z).v = P.v := by
  change aeval ![P.u,P.v,P.ui,P.vi] (X (1:Fin 4) : MvPolynomial (Fin 4) k) = _
  rw [aeval_X]
  rfl

@[simp] theorem ofTorus_ui : ofTorus z P (torus z).ui = P.ui := by
  change aeval ![P.u,P.v,P.ui,P.vi] (X (2:Fin 4) : MvPolynomial (Fin 4) k) = _
  rw [aeval_X]
  rfl

@[simp] theorem ofTorus_vi : ofTorus z P (torus z).vi = P.vi := by
  change aeval ![P.u,P.v,P.ui,P.vi] (X (3:Fin 4) : MvPolynomial (Fin 4) k) = _
  rw [aeval_X]
  rfl

theorem torus_ext {g h : TorusRing z →ₐ[k] A}
    (hu : g (torus z).u = h (torus z).u) (hv : g (torus z).v = h (torus z).v) : g = h := by
  have inv (x y : TorusRing z) (hxy : x*y = 1) (he : g x = h x) : g y = h y := by
    apply ((isUnit_iff_exists_inv.mpr ⟨y,hxy⟩).map g).mul_left_cancel
    rw [← map_mul, he, ← map_mul, hxy, map_one, map_one]
  apply Ideal.Quotient.algHom_ext
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i
  · exact hu
  · exact hv
  · exact inv _ _ (torus z).hu hu
  · exact inv _ _ (torus z).hv hv


section Rational
abbrev Base := RatFunc ℚ
local notation "z₀" => (RatFunc.X : Base)
local notation "t₀" => rationalParameter

variable {S : Type} [CommRing S] [Algebra Base S]

abbrev zValue : S := algebraMap Base S z₀
abbrev gaugeValue : S := algebraMap Base S rationalGauge

theorem z_unit : IsUnit (zValue : S) :=
  (isUnit_iff_ne_zero.mpr RatFunc.X_ne_zero).map (algebraMap Base S)

theorem plus_unit : IsUnit (1+(zValue : S)) := by
  have hn : (1+z₀ : Base)≠0 := by
    intro h
    have hd := parameter_discriminant_ne_zero
    rw [discriminant_factorization,h] at hd
    simp at hd
  simpa only [map_add,map_one] using
    (isUnit_iff_ne_zero.mpr hn).map (algebraMap Base S)

theorem gauge_relation : (1-2*(zValue : S))*gaugeValue=1 := by
  have h : (1-2*z₀)*rationalGauge=1 := mul_inv_cancel₀ gauge_denominator_ne_zero
  simpa only [map_mul,map_sub,map_one,map_ofNat] using congrArg (algebraMap Base S) h

theorem parameter_relation : algebraMap Base S t₀=(zValue : S)^2*gaugeValue^3 := by
  simp only [rationalParameter,map_mul,map_pow]

def pointX (P : Point (zValue : S)) := P.dixonX gaugeValue z_unit plus_unit
def pointY (P : Point (zValue : S)) := P.dixonY gaugeValue z_unit plus_unit

theorem point_equation (P : Point (zValue : S)) :
    FullAffine.equation (algebraMap Base S t₀) (pointX P) (pointY P)=0 := by
  rw [parameter_relation]
  exact P.dixon_equation gaugeValue gauge_relation z_unit plus_unit

theorem point_first (P : Point (zValue : S)) :
    first zValue (1-2*zValue) (pointX P) (pointY P)=
      zValue^2*(1+zValue)*P.inverseW z_unit plus_unit :=
  (P.dixon_recover gaugeValue gauge_relation z_unit plus_unit).1

theorem point_second (P : Point (zValue : S)) :
    second zValue (1-2*zValue) (pointX P) (pointY P)=
      zValue^2*(1+zValue)*P.u*P.inverseW z_unit plus_unit :=
  (P.dixon_recover gaugeValue gauge_relation z_unit plus_unit).2.1

theorem point_third (P : Point (zValue : S)) :
    third zValue (1-2*zValue) (pointX P) (pointY P)=
      zValue^2*(1+zValue)*(P.u*P.v)*P.inverseW z_unit plus_unit :=
  (P.dixon_recover gaugeValue gauge_relation z_unit plus_unit).2.2

theorem point_forms_units (P : Point (zValue : S)) :
    IsUnit (first zValue (1-2*zValue) (pointX P) (pointY P)) ∧
    IsUnit (second zValue (1-2*zValue) (pointX P) (pointY P)) ∧
    IsUnit (third zValue (1-2*zValue) (pointX P) (pointY P)) := by
  rw [point_first,point_second,point_third]
  have hi : IsUnit (P.inverseW z_unit plus_unit) := Units.isUnit _
  have hu : IsUnit P.u := isUnit_iff_exists_inv.mpr ⟨P.ui,P.hu⟩
  have hv : IsUnit P.v := isUnit_iff_exists_inv.mpr ⟨P.vi,P.hv⟩
  exact ⟨((z_unit.pow 2).mul plus_unit).mul hi,
    (((z_unit.pow 2).mul plus_unit).mul hu).mul hi,
    (((z_unit.pow 2).mul plus_unit).mul (hu.mul hv)).mul hi⟩

abbrev AffineRing := FullAffine.Ring t₀
abbrev Hypersurface := TorusRing z₀

def projection : AffineRing →ₐ[Base] Hypersurface :=
  FullAffine.pointMap t₀ (pointX (torus z₀)) (pointY (torus z₀)) (point_equation _)

@[simp] theorem projection_x : projection (FullAffine.x t₀)=pointX (torus z₀) :=
  FullAffine.pointMap_x ..
@[simp] theorem projection_y : projection (FullAffine.y t₀)=pointY (torus z₀) :=
  FullAffine.pointMap_y ..

def boundaryA : AffineRing := first zValue (1-2*zValue) (FullAffine.x t₀) (FullAffine.y t₀)
def boundaryB : AffineRing := second zValue (1-2*zValue) (FullAffine.x t₀) (FullAffine.y t₀)
def boundaryC : AffineRing := third zValue (1-2*zValue) (FullAffine.x t₀) (FullAffine.y t₀)

theorem projection_A : projection boundaryA=first zValue (1-2*zValue) (pointX (torus z₀)) (pointY (torus z₀)) := by
  simp only [boundaryA,first,map_sub,map_mul,map_pow,map_one,map_ofNat,projection_x,projection_y,zValue,AlgHom.commutes]
theorem projection_B : projection boundaryB=second zValue (1-2*zValue) (pointX (torus z₀)) (pointY (torus z₀)) := by
  simp only [boundaryB,second,map_sub,map_mul,map_pow,map_one,map_ofNat,projection_x,projection_y,zValue,AlgHom.commutes]
theorem projection_C : projection boundaryC=third zValue (1-2*zValue) (pointX (torus z₀)) (pointY (torus z₀)) := by
  simp only [boundaryC,third,map_sub,map_mul,map_pow,map_one,map_ofNat,projection_x,zValue,AlgHom.commutes]

theorem projection_u : projection boundaryA*(torus z₀).u=projection boundaryB := by
  rw [projection_A,projection_B,point_first,point_second]
  ring

theorem projection_v : projection boundaryB*(torus z₀).v=projection boundaryC := by
  rw [projection_B,projection_C,point_second,point_third]
  ring

theorem projection_cancel (g h : Hypersurface →ₐ[Base] S) (he : g.comp projection=h.comp projection) : g=h := by
  have hA : g (projection boundaryA)=h (projection boundaryA) := DFunLike.congr_fun he boundaryA
  have hB : g (projection boundaryB)=h (projection boundaryB) := DFunLike.congr_fun he boundaryB
  have hC : g (projection boundaryC)=h (projection boundaryC) := DFunLike.congr_fun he boundaryC
  have hAu : IsUnit (projection boundaryA) := projection_A ▸ (point_forms_units (torus z₀)).1
  have hBu : IsUnit (projection boundaryB) := projection_B ▸ (point_forms_units (torus z₀)).2.1
  apply torus_ext z₀
  · apply (hAu.map g).mul_left_cancel
    rw [← map_mul,projection_u,hB,hA,← map_mul,projection_u]
  · apply (hBu.map g).mul_left_cancel
    rw [← map_mul,projection_v,hC,hB,← map_mul,projection_v]

theorem ofTorus_W (P : Point (zValue : S)) : ofTorus z₀ P (torus z₀).W=P.W := by
  simp only [Point.W,tangent,map_sub,map_mul,map_one,ofTorus_u,ofTorus_v,zValue,AlgHom.commutes]

theorem ofTorus_inverseW (P : Point (zValue : S)) :
    ofTorus z₀ P ((torus z₀).inverseW z_unit plus_unit)=P.inverseW z_unit plus_unit := by
  apply (P.tangent_unit z_unit plus_unit).mul_left_cancel
  rw [P.W_inverseW,← ofTorus_W P,← map_mul,(torus z₀).W_inverseW,map_one]

theorem ofTorus_pointX (P : Point (zValue : S)) : ofTorus z₀ P (pointX (torus z₀))=pointX P := by
  unfold pointX Point.dixonX
  rw [map_mul,map_mul,map_pow,ofTorus_inverseW]
  simp only [tateX,map_neg,map_mul,map_pow,map_add,map_one,ofTorus_u,ofTorus_v,zValue,gaugeValue,AlgHom.commutes]

theorem ofTorus_pointY (P : Point (zValue : S)) : ofTorus z₀ P (pointY (torus z₀))=pointY P := by
  unfold pointY Point.dixonY
  rw [map_mul,map_mul,map_pow,ofTorus_inverseW]
  simp only [tateY,map_sub,map_mul,map_pow,map_one,ofTorus_u,ofTorus_v,zValue,gaugeValue,AlgHom.commutes]

theorem boundary_equation (f : AffineRing →ₐ[Base] S) :
    cubic zValue (first zValue (1-2*zValue) (f (FullAffine.x t₀)) (f (FullAffine.y t₀)))
      (second zValue (1-2*zValue) (f (FullAffine.x t₀)) (f (FullAffine.y t₀)))
      (third zValue (1-2*zValue) (f (FullAffine.x t₀)) (f (FullAffine.y t₀)))=0 := by
  have ht : (1-2*(zValue : S))^3*(algebraMap Base S t₀)=zValue^2 := by
    rw [parameter_relation]
    have hg := gauge_relation (S:=S)
    grobner
  rw [inverse_equation _ _ _ _ _ rfl ht]
  have he : FullAffine.equation (algebraMap Base S t₀) (f (FullAffine.x t₀)) (f (FullAffine.y t₀))=0 := by
    simpa only [FullAffine.equation,map_sub,map_pow,map_add,map_mul,map_zero,AlgHom.commutes]
      using congrArg f (FullAffine.satisfies t₀)
  change _*FullAffine.equation _ _ _=0
  rw [he,mul_zero]

theorem boundaryA_map (f : AffineRing →ₐ[Base] S) :
    f boundaryA=first zValue (1-2*zValue) (f (FullAffine.x t₀)) (f (FullAffine.y t₀)) := by
  simp only [boundaryA,first,map_sub,map_mul,map_pow,map_one,map_ofNat,zValue,AlgHom.commutes]
theorem boundaryB_map (f : AffineRing →ₐ[Base] S) :
    f boundaryB=second zValue (1-2*zValue) (f (FullAffine.x t₀)) (f (FullAffine.y t₀)) := by
  simp only [boundaryB,second,map_sub,map_mul,map_pow,map_one,map_ofNat,zValue,AlgHom.commutes]
theorem boundaryC_map (f : AffineRing →ₐ[Base] S) :
    f boundaryC=third zValue (1-2*zValue) (f (FullAffine.x t₀)) (f (FullAffine.y t₀)) := by
  simp only [boundaryC,third,map_sub,map_mul,map_pow,map_one,map_ofNat,zValue,AlgHom.commutes]

theorem lift_projection {A B : Type} [CommRing A] [CommRing B] [Algebra Base A] [Algebra Base B]
    (π : A →ₐ[Base] B) (_hs : Function.Surjective π)
    (href : ∀ a, IsUnit (π a) → IsUnit a)
    (f : AffineRing →ₐ[Base] A) (p : Hypersurface →ₐ[Base] B)
    (he : π.comp f=p.comp projection) : ∃ g : Hypersurface →ₐ[Base] A, g.comp projection=f := by
  have huA : IsUnit (projection boundaryA) := by
    rw [projection_A]
    exact (point_forms_units (torus z₀)).1
  have huB : IsUnit (projection boundaryB) := by
    rw [projection_B]
    exact (point_forms_units (torus z₀)).2.1
  have huC : IsUnit (projection boundaryC) := by
    rw [projection_C]
    exact (point_forms_units (torus z₀)).2.2
  have hA : IsUnit (f boundaryA) := href _ (by
    rw [show π (f boundaryA)=p (projection boundaryA) from DFunLike.congr_fun he boundaryA]
    exact huA.map p)
  have hB : IsUnit (f boundaryB) := href _ (by
    rw [show π (f boundaryB)=p (projection boundaryB) from DFunLike.congr_fun he boundaryB]
    exact huB.map p)
  have hC : IsUnit (f boundaryC) := href _ (by
    rw [show π (f boundaryC)=p (projection boundaryC) from DFunLike.congr_fun he boundaryC]
    exact huC.map p)
  rw [boundaryA_map] at hA
  rw [boundaryB_map] at hB
  rw [boundaryC_map] at hC
  let P := fromPlane zValue _ _ _ hA hB hC (boundary_equation f)
  refine ⟨ofTorus z₀ P,?_⟩
  apply FullAffine.point_ext
  · rw [AlgHom.comp_apply,projection_x,ofTorus_pointX]
    exact (fromPlane_dixon _ _ _ _ gauge_relation z_unit plus_unit hA hB hC
      (boundary_equation f)).1
  · rw [AlgHom.comp_apply,projection_y,ofTorus_pointY]
    exact (fromPlane_dixon _ _ _ _ gauge_relation z_unit plus_unit hA hB hC
      (boundary_equation f)).2

end Rational



end
end BinomialPowerSums.Franel.DixonPullback.Torus
