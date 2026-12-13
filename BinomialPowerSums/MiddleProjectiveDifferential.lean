import BinomialPowerSums.MiddleProjectiveCoordinates
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Tactic.Module

/-! # Differential of the signed cubic transformation

In the two invertible coordinates x,y put U = xy ∂d/∂y and
V = -xy ∂d/∂x. The tangent vector (U,V) acts on the three summands
r,s,q of d as the cyclic vector field r(s-q), s(q-r), q(r-s).
On the affine Dixon cubic it is -d times the invariant tangent vector.
We compare the resulting one-forms without localizing at either partial.
-/

namespace BinomialPowerSums.DixonElliptic.SignedTorus
noncomputable section
variable {R : Type} [CommRing R] {d t : R}

namespace Point

variable (P : Point d)

def U := P.y - P.x*P.s - P.x*P.y
def V := P.y*P.r + P.x - P.x*P.y

theorem tangent_r : P.r * P.U + P.x * (P.r*(P.s-P.q)) = P.V := by
  unfold U V q
  linear_combination -P.x * P.rx

theorem tangent_s : P.s * P.V + P.y * (P.s*(P.q-P.r)) = -P.U := by
  unfold U V q
  linear_combination -P.y * P.sy

theorem tangent_q : P.q*(P.r-P.s) = P.U-P.V := by
  unfold U V q
  linear_combination P.rx + P.sy

theorem tangent_X (ht : d^2*t = -1) :
    P.X t * (P.r-P.q) = -d*(2*P.Y t + P.X t + t) := by
  linear_combination 2*P.rX ht + P.sX t - P.X t * P.sum

theorem tangent_Y (ht : d^2*t = -1) :
    P.Y t * (P.s-P.q + (P.r-P.q)) = d*(P.Y t - 3*P.X t^2) := by
  have hq : d*(P.Y t + P.X t + t) = P.q * P.X t := by
    linear_combination P.rX ht + P.sX t - P.X t * P.sum
  have he : P.q * P.Y t = d * P.X t^2 := by
    apply (P.unit_X ht).mul_right_cancel
    linear_combination d * P.weierstrass ht - P.Y t * hq
  linear_combination P.Y t * P.sum - 3*he

end Point

section

variable {M : Type} [AddCommGroup M] [Module R M]

private theorem cancel_scalar {a : R} (ha : IsUnit a) {v : M} (h : a • v = 0) : v = 0 := by
  obtain ⟨b,hb⟩ := isUnit_iff_exists_inv'.mp ha
  simpa only [← mul_smul, hb, one_smul, smul_zero] using congrArg (b • ·) h

private theorem compare_xy (P : Point d) (hu : IsUnit (2:R))
    {a b r s q : M} (h₁ : P.r • a + P.x • r = b)
    (h₂ : P.s • b + P.y • s = -a)
    (h₃ : q = a-b) (h₄ : r+s+q = 0) :
    (a = 0 ∧ b = 0) ↔ (r = 0 ∧ s = 0) := by
  constructor
  · rintro ⟨rfl,rfl⟩
    exact ⟨cancel_scalar (unit_of_product P.hx) (by simpa using h₁),
      cancel_scalar (unit_of_product P.hy) (by simpa using h₂)⟩
  · rintro ⟨rfl,rfl⟩
    have hab : a = b := by simpa [h₃, sub_eq_zero] using h₄
    rw [← hab,smul_zero,add_zero] at h₁ h₂
    have ha : a = 0 := by
      apply cancel_scalar hu
      rw [← P.complementary]
      linear_combination (norm := module) -P.x • h₁ + P.y • h₂
    exact ⟨ha,hab.symm.trans ha⟩

private theorem compare_XY (P : Point d) (ht : d^2*t = -1)
    {a b r s : M} (h₁ : P.r • a + P.X t • r = -d • b)
    (h₂ : P.s • a + P.X t • s = 0) :
    (a = 0 ∧ b = 0) ↔ (r = 0 ∧ s = 0) := by
  constructor
  · rintro ⟨rfl,rfl⟩
    exact ⟨cancel_scalar (P.unit_X ht) (by simpa using h₁),
      cancel_scalar (P.unit_X ht) (by simpa using h₂)⟩
  · rintro ⟨rfl,rfl⟩
    have hs : IsUnit P.s :=
      unit_of_product (show P.s*(P.X t*d)=1 by linear_combination d*P.sX t - ht)
    have ha : a=0 := cancel_scalar hs (by simpa using h₂)
    have hd : IsUnit (-d) :=
      unit_of_product (show -d * (d*t)=1 by linear_combination -ht)
    exact ⟨ha,cancel_scalar hd (by simpa [ha] using h₁.symm)⟩

variable {k : Type} [CommRing k] [Algebra k R] [Module k M]
  (D : Derivation k R M) (d : R) (w : M)

/-- The error in the proposed one-form identity along a tangent vector. -/
private def E (x v : R) := d • D x + v • w

private theorem E_mul (x y u v : R) :
    E D d w (x*y) (x*v+y*u) = x • E D d w y v + y • E D d w x u := by
  unfold E
  rw [D.leibniz]
  module

variable {d}

theorem compare_tangent (P : Point d) (h₂ : IsUnit (2:R))
    (ht : d^2*t = -1) (hd : D d = 0) (ht' : D t = 0) :
    (d • D P.x + P.U • w = 0 ∧ d • D P.y + P.V • w = 0) ↔
    (d • D (P.X t) + (-d*(2*P.Y t+P.X t+t)) • w = 0 ∧
      d • D (P.Y t) + (d*(P.Y t-3*P.X t^2)) • w = 0) := by
  let a := P.r*(P.s-P.q)
  let b := P.s*(P.q-P.r)
  let c := P.q*(P.r-P.s)
  let u := P.X t * (P.r-P.q)
  let v := P.Y t * (P.s-P.q + (P.r-P.q))
  rw [← P.tangent_X ht, ← P.tangent_Y ht]
  refine Iff.trans (compare_xy P h₂ (r:=E D d w P.r a)
    (s:=E D d w P.s b) (q:=E D d w P.q c)
    (a:=E D d w P.x P.U) (b:=E D d w P.y P.V) ?_ ?_ ?_ ?_)
    (compare_XY P ht (a:=E D d w (P.X t) u) (b:=E D d w (P.Y t) v) ?_ ?_).symm
  · rw [← E_mul, P.rx, add_comm (P.r * P.U), show P.x*a+P.r*P.U = P.V by
      rw [add_comm]; exact P.tangent_r]
    simp [E]
  · rw [← E_mul, P.sy, add_comm (P.s * P.V), show P.y*b+P.s*P.V = -P.U by
      rw [add_comm]; exact P.tangent_s]
    simp [E,add_comm]
  · unfold c E
    rw [P.tangent_q,Point.q,map_sub]
    module
  · have h₀ := congrArg D P.sum
    rw [map_add,map_add,hd] at h₀
    have he : a+b+c=0 := by unfold a b c; ring
    unfold E
    have hc : (a+b+c) • w = 0 := by rw [he,zero_smul]
    linear_combination (norm := module) d • h₀ + hc
  · have hr : P.r*u+P.X t*a = -d*v := by
      unfold u v a
      linear_combination (P.s-P.q+(P.r-P.q)) * P.rX ht
    rw [← E_mul, P.rX ht, hr]
    unfold E
    rw [D.leibniz,map_neg,hd]
    module
  · have hs : P.s*u+P.X t*b = 0 := by unfold u b; ring
    rw [← E_mul,P.sX,hs]
    simp [E,D.leibniz,hd,ht']

end
end
end BinomialPowerSums.DixonElliptic.SignedTorus
