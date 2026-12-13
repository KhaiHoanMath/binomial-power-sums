import Mathlib.RingTheory.Ideal.Quotient.Nilpotent
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # The signed cubic torus and the Dixon cubic

Use the unimodular torus substitution u = -y/x and v = -1/y. Then
the unsquared signed symbol is the negative of
d = (y-1)/x + (1-x)/y + x-y. Denote these three summands by r,s,q.
They satisfy rsq = -d. On the quadratic parameter cover d²t = -1
the triple (r/d,s/d,q/d) has sum one and product t, giving the
plane model of the Dixon elliptic curve.

The calculations below work over all commutative algebras, including
ones with nilpotents. The inverse coordinate calculation does not divide
by any of 1-r, 1+s individually. Those two elements generate the unit
ideal on the torus when 2 is invertible.
-/

namespace BinomialPowerSums.DixonElliptic.SignedTorus
noncomputable section

variable {R S : Type} [CommRing R] [CommRing S] {d t : R}

theorem unit_of_product {a b : R} (h : a*b=1) : IsUnit a :=
  isUnit_iff_exists_inv.mpr ⟨b,h⟩

def value (x y i j : R) := (y-1)*i + (1-x)*j + (x-y)

/-- A point of the signed cubic torus on the branch with parameter d. -/
@[ext] structure Point (d : R) where
  x : R
  y : R
  i : R
  j : R
  hx : x * i = 1
  hy : y * j = 1
  hd : value x y i j = d

namespace Point

variable (P : Point d)

def r := (P.y - 1) * P.i
def s := (1 - P.x) * P.j
def q := P.x - P.y

theorem rx : P.r * P.x = P.y - 1 := by
  unfold r
  rw [mul_assoc, mul_comm P.i, P.hx, mul_one]

theorem sy : P.s * P.y = 1 - P.x := by
  unfold s
  rw [mul_assoc, mul_comm P.j, P.hy, mul_one]

theorem sum : P.r + P.s + P.q = d := P.hd

theorem prod : P.r * P.s * P.q = -d := by
  conv_rhs => rw [← P.sum]
  apply ((unit_of_product P.hx).mul (unit_of_product P.hy)).mul_left_cancel
  unfold q
  linear_combination (P.s * P.y * (P.x-P.y) + P.y) * P.rx +
    ((P.y-1) * (P.x-P.y) + P.x) * P.sy

theorem complementary :
    (1-P.r)*P.x + (1+P.s)*P.y = 2 := by
  linear_combination -P.rx + P.sy

/-- The original two torus variables and their inverses. -/
def u := -P.y * P.i
def v := -P.j
def ui := -P.x * P.j
def vi := -P.y

theorem u_unit : P.u * P.ui = 1 := by
  unfold u ui
  linear_combination P.y*P.j * P.hx + P.hy

theorem v_unit : P.v * P.vi = 1 := by
  unfold v vi
  linear_combination P.hy

theorem symbol : (1+P.u)*(1+P.v)*(1-P.ui*P.vi) = -d := by
  have h : P.ui*P.vi = P.x := by
    unfold ui vi
    linear_combination P.x * P.hy
  rw [h, ← P.prod]
  have h₁ : 1 + P.u = P.q * P.i := by
    unfold u q
    linear_combination -P.hx
  have h₂ : 1 + P.v = (P.y-1) * P.j := by
    unfold v
    linear_combination -P.hy
  rw [h₁,h₂]
  unfold r s
  ring

def map (φ : R →+* S) {e : S} (h : φ d = e) : Point e where
  x := φ P.x
  y := φ P.y
  i := φ P.i
  j := φ P.j
  hx := by rw [← map_mul, P.hx, map_one]
  hy := by rw [← map_mul, P.hy, map_one]
  hd := by simpa only [value, map_add, map_sub, map_mul, map_one] using (congrArg φ P.hd).trans h

@[simp] theorem map_r (φ : R →+* S) {e : S} (h : φ d = e) : (P.map φ h).r = φ P.r := by
  simp only [map, r, map_mul, map_sub, map_one]

@[simp] theorem map_s (φ : R →+* S) {e : S} (h : φ d = e) : (P.map φ h).s = φ P.s := by
  simp only [map, s, map_mul, map_sub, map_one]

@[simp] theorem map_q (φ : R →+* S) {e : S} (h : φ d = e) : (P.map φ h).q = φ P.q := by
  simp only [map, q, map_sub]

theorem eq_of_xy {P Q : Point d} (hx : P.x = Q.x) (hy : P.y = Q.y) : P = Q := by
  apply Point.ext hx hy
  · apply (unit_of_product P.hx).mul_left_cancel
    rw [P.hx, hx, Q.hx]
  · apply (unit_of_product P.hy).mul_left_cancel
    rw [P.hy, hy, Q.hy]

theorem unique_xy (h₂ : IsUnit (2:R)) {a b : R}
    (h₁ : P.r * a = b - 1) (h₂' : P.s * b = 1-a) (h₃ : P.q = a-b) :
    a = P.x ∧ b = P.y := by
  have he : a = P.x := by
    apply h₂.mul_left_cancel
    unfold q at h₃
    linear_combination -P.x * (h₁ - P.rx) + P.y * (h₂' - P.sy) -
      (P.x + P.s*P.y) * h₃ - (a-P.x) * P.complementary
  exact ⟨he, by unfold q at h₃; linear_combination h₃ + he⟩

/-- Coordinates of the Weierstrass point. -/
def X (t : R) := t * P.r * P.q
def Y (t : R) := t * d * P.r * P.X t

theorem sX (t : R) : P.s * P.X t = -d*t := by
  unfold X
  linear_combination t * P.prod

theorem rX (ht : d^2*t = -1) : P.r * P.X t = -d*P.Y t := by
  unfold Y
  linear_combination (P.r * P.X t) * ht

theorem unit_X (ht : d^2*t = -1) : IsUnit (P.X t) := by
  apply unit_of_product (show P.X t * (P.s*d) = 1 from ?_)
  linear_combination d * P.sX t - ht

theorem weierstrass (ht : d^2*t = -1) :
    P.Y t ^ 2 + (P.X t + t) * P.Y t - P.X t ^ 3 = 0 := by
  have hu : IsUnit d := unit_of_product (show d*(-d*t)=1 by linear_combination -ht)
  have hq : d*(P.Y t + P.X t + t) = P.q * P.X t := by
    linear_combination P.rX ht + P.sX t - P.X t * P.sum
  apply (hu.pow 2).mul_left_cancel
  have he : d^2 * P.X t = -P.r * P.q := by
    unfold X
    linear_combination (P.r * P.q) * ht
  linear_combination (d * P.Y t) * hq + (P.q * P.X t) * P.rX ht - P.X t^2 * he

theorem eq_of_projection (h₂ : IsUnit (2:R)) (ht : d^2*t = -1)
    (Q : Point d) (hx : P.X t = Q.X t) (hy : P.Y t = Q.Y t) : P = Q := by
  have hr : P.r = Q.r := by
    apply (P.unit_X ht).mul_right_cancel
    rw [P.rX ht, hy, hx, Q.rX ht]
  have hs : P.s = Q.s := by
    apply (P.unit_X ht).mul_right_cancel
    rw [P.sX t, hx, Q.sX t]
  have hq : P.q = Q.q := by
    linear_combination P.sum - Q.sum - hr - hs
  obtain ⟨ha,hb⟩ := P.unique_xy (a:=Q.x) (b:=Q.y) h₂ (hr ▸ Q.rx) (hs ▸ Q.sy) hq
  exact eq_of_xy ha.symm hb.symm

end Point
end
end BinomialPowerSums.DixonElliptic.SignedTorus
