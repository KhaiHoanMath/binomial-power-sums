import BinomialPowerSums.MiddleProjectiveCoordinates

/-! # Lifting the inverse transformation of the signed torus

The inverse is recovered from a pair of compatible linear equations. A
surjective ring map reflecting units suffices for lifting, in particular
a quotient by a nilpotent ideal.
-/

namespace BinomialPowerSums.DixonElliptic.SignedTorus
noncomputable section

variable {R S : Type} [CommRing R] [CommRing S] {d t : R}

private theorem solve {r s q a b : R} (h : r+s+q+r*s*q = 0)
    (hu : IsUnit ((1-r)*a + (1+s)*b)) :
    ∃ x y : R, r*x = y-1 ∧ s*y = 1-x ∧ q = x-y := by
  obtain ⟨u, hu⟩ := isUnit_iff_exists_inv.mp hu
  let x := ((1+q)*a + (1+s*q)*b)*u
  have h₁ : (1-r)*x = 1+q := by
    unfold x
    linear_combination (1+q)*hu - b*u*h
  have h₂ : (1+s)*x = 1+s*q := by
    unfold x
    linear_combination (1+s*q)*hu + a*u*h
  refine ⟨x, x-q, ?_, ?_, ?_⟩
  · linear_combination -h₁
  · linear_combination h₂
  · ring

private theorem normalize {X Y : R} (ht : d^2*t = -1)
    (hw : Y^2+(X+t)*Y-X^3 = 0) (hu : IsUnit X) :
    ∃ r s q : R, r*X = -d*Y ∧ s*X = -d*t ∧ r+s+q = d ∧ r*s*q = -d := by
  obtain ⟨u, hu'⟩ := isUnit_iff_exists_inv.mp hu
  let r := -d*Y*u
  let s := -d*t*u
  let q := d-r-s
  have hr : r*X = -d*Y := by unfold r; linear_combination -d*Y*hu'
  have hs : s*X = -d*t := by unfold s; linear_combination -d*t*hu'
  have hq : q*X = d*(Y+X+t) := by unfold q; linear_combination -hr - hs
  refine ⟨r, s, q, hr, hs, by unfold q; ring, ?_⟩
  apply (hu.pow 3).mul_right_cancel
  rw [show r*s*q*X^3 = (r*X)*(s*X)*(q*X) by ring, hr, hs, hq]
  linear_combination d*Y*(Y+X+t)*ht - d*hw

private theorem recover {r s q x y : R} (hsum : r+s+q = d)
    (hx : IsUnit x) (hy : IsUnit y)
    (hr : r*x = y-1) (hs : s*y = 1-x) (hq : q = x-y) :
    ∃ P : Point d, P.r = r ∧ P.s = s ∧ P.q = q := by
  obtain ⟨i,hi⟩ := isUnit_iff_exists_inv.mp hx
  obtain ⟨j,hj⟩ := isUnit_iff_exists_inv.mp hy
  have hr' : (y-1)*i = r := by rw [← hr, mul_assoc, hi, mul_one]
  have hs' : (1-x)*j = s := by rw [← hs, mul_assoc, hj, mul_one]
  have hd : value x y i j = d := by rw [value, hr', hs', ← hq, hsum]
  exact ⟨⟨x,y,i,j,hi,hj,hd⟩, hr', hs', hq.symm⟩

private theorem projected {X Y r s : R} (ht : d^2*t = -1)
    (hr : r*X = -d*Y) (hs : s*X = -d*t)
    (P : Point d) (he : P.r = r) (hf : P.s = s) :
    P.X t = X ∧ P.Y t = Y := by
  have hu : IsUnit s :=
    unit_of_product (show s*(X*d) = 1 by linear_combination d*hs - ht)
  have hx : P.X t = X := hu.mul_left_cancel (by rw [← hf, P.sX, hf, hs])
  refine ⟨hx, ?_⟩
  apply (unit_of_product (show d*(-d*t) = 1 by linear_combination -ht)).mul_left_cancel
  have h := P.rX ht
  rw [he,hx] at h
  linear_combination h - hr

/-- Infinitesimal lifting for the torus map, also valid for any
surjection reflecting units. -/
theorem lift_coordinates (π : R →+* S) (hsur : Function.Surjective π)
    (href : ∀ a, IsUnit (π a) → IsUnit a) (h₂ : IsUnit (2:S))
    {X Y : R} (ht : d^2*t = -1) (hw : Y^2+(X+t)*Y-X^3 = 0)
    (P : Point (π d)) (hX : π X = P.X (π t)) (hY : π Y = P.Y (π t)) :
    ∃ Q : Point d, Q.X t = X ∧ Q.Y t = Y := by
  have ht' : (π d)^2 * π t = -1 := by
    simpa only [map_mul, map_pow, map_neg, map_one] using congrArg π ht
  have hu : IsUnit (π X) := by rw [hX]; exact P.unit_X ht'
  obtain ⟨r,s,q,hr,hs,hsum,hprod⟩ := normalize ht hw (href X hu)
  have hr' : π r = P.r := by
    apply hu.mul_right_cancel
    rw [← map_mul, hr, map_mul, map_neg, hX, hY, P.rX ht']
  have hs' : π s = P.s := by
    apply hu.mul_right_cancel
    rw [← map_mul, hs, map_mul, map_neg, hX, P.sX]
  have hq' : π q = P.q := by
    have he := congrArg π hsum
    rw [map_add, map_add, hr', hs'] at he
    linear_combination he - P.sum
  obtain ⟨a,ha⟩ := hsur P.x
  obtain ⟨b,hb⟩ := hsur P.y
  have hc : IsUnit ((1-r)*a+(1+s)*b) := by
    apply href
    rw [map_add, map_mul, map_mul, map_sub, map_one, map_add, map_one,
      hr', hs', ha, hb, P.complementary]
    exact h₂
  obtain ⟨x,y,hx,hy,hq⟩ := solve (by rw [hsum,hprod,add_neg_cancel]) hc
  have hxp : P.r * π x = π y - 1 := by rw [← hr', ← map_mul, hx, map_sub, map_one]
  have hyp : P.s * π y = 1 - π x := by rw [← hs', ← map_mul, hy, map_sub, map_one]
  have hqp : P.q = π x - π y := by rw [← hq', hq, map_sub]
  obtain ⟨h₁, h₂'⟩ := P.unique_xy h₂ hxp hyp hqp
  have hux : IsUnit x := href x (by rw [h₁]; exact unit_of_product P.hx)
  have huy : IsUnit y := href y (by rw [h₂']; exact unit_of_product P.hy)
  obtain ⟨Q,ha',hb',-⟩ := recover hsum hux huy hx hy hq
  exact ⟨Q, projected ht hr hs Q ha' hb'⟩

end
end BinomialPowerSums.DixonElliptic.SignedTorus
