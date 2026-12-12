import BinomialPowerSums.MiddleProjectiveLift
import BinomialPowerSums.DixonAffineSmooth

/-! # The algebra of the signed cubic over the quadratic parameter cover

The four generators are two invertible coordinates and their inverses.
The projection is an algebra map out of the full affine Weierstrass ring.
-/

namespace BinomialPowerSums.DixonElliptic.SignedTorus

open MvPolynomial
noncomputable section
variable {k : Type} [Field k] (d : k)

def relations : Ideal (MvPolynomial (Fin 4) k) :=
  Ideal.span { X 0 * X 2 - 1, X 1 * X 3 - 1,
    value (X 0) (X 1) (X 2) (X 3) - C d }

abbrev Coord := MvPolynomial (Fin 4) k ⧸ relations d

def universal : Point (algebraMap k (Coord d) d) where
  x := Ideal.Quotient.mk _ (X 0)
  y := Ideal.Quotient.mk _ (X 1)
  i := Ideal.Quotient.mk _ (X 2)
  j := Ideal.Quotient.mk _ (X 3)
  hx := by
    rw [← map_mul, ← map_one (Ideal.Quotient.mk (relations d)), ← sub_eq_zero, ← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  hy := by
    rw [← map_mul, ← map_one (Ideal.Quotient.mk (relations d)), ← sub_eq_zero, ← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  hd := by
    change value _ _ _ _ = Ideal.Quotient.mk (relations d) (C d)
    have h : Ideal.Quotient.mk (relations d)
        (value (X 0) (X 1) (X 2) (X 3) - C d) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
    simpa only [value, map_add, map_mul, map_sub, map_one, sub_eq_zero] using h

variable {A : Type} [CommRing A] [Algebra k A]
variable (P : Point (algebraMap k A d))

private def evaluate : MvPolynomial (Fin 4) k →ₐ[k] A := aeval ![P.x, P.y, P.i, P.j]

private theorem vanishes : relations d ≤ RingHom.ker (evaluate d P) := by
  apply Ideal.span_le.mpr
  rintro _ (rfl | rfl | h)
  · change evaluate d P _ = 0
    simp [evaluate,P.hx]
  · change evaluate d P _ = 0
    simp [evaluate,P.hy]
  · rw [Set.mem_singleton_iff] at h
    subst h
    change evaluate d P _ = 0
    simpa [evaluate, value] using sub_eq_zero.mpr P.hd

def ofPoint : Coord d →ₐ[k] A :=
  Ideal.Quotient.liftₐ _ (evaluate d P) (fun _ h ↦ vanishes d P h)

def toPoint (g : Coord d →ₐ[k] A) : Point (algebraMap k A d) :=
  (universal d).map g.toRingHom (g.commutes d)

theorem toPoint_ofPoint : toPoint d (ofPoint d P) = P := by
  apply Point.eq_of_xy
  · change aeval ![P.x, P.y, P.i, P.j] (X (0:Fin 4) : MvPolynomial (Fin 4) k) = _
    rw [aeval_X]
    rfl
  · change aeval ![P.x, P.y, P.i, P.j] (X (1:Fin 4) : MvPolynomial (Fin 4) k) = _
    rw [aeval_X]
    rfl

theorem toPoint_injective :
    Function.Injective (toPoint (A:=A) d) := by
  intro g h e
  apply Ideal.Quotient.algHom_ext
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i
  · exact congrArg Point.x e
  · exact congrArg Point.y e
  · exact congrArg Point.i e
  · exact congrArg Point.j e

/-- Functor of points including nonreduced test algebras. -/
def points : (Coord d →ₐ[k] A) ≃ Point (algebraMap k A d) where
  toFun := toPoint d
  invFun := ofPoint d
  left_inv _ := toPoint_injective d (toPoint_ofPoint d _)
  right_inv := toPoint_ofPoint d

variable (t : k) (ht : d^2*t = -1)
include ht

theorem parameter (A : Type) [CommRing A] [Algebra k A] :
    (algebraMap k A d)^2 * algebraMap k A t = -1 := by
  simpa only [map_mul, map_pow, map_neg, map_one] using congrArg (algebraMap k A) ht

def projection : FullAffine.Ring t →ₐ[k] Coord d :=
  FullAffine.pointMap t ((universal d).X (algebraMap k (Coord d) t))
    ((universal d).Y (algebraMap k (Coord d) t)) ((universal d).weierstrass (parameter d t ht _))

theorem point_X (g : Coord d →ₐ[k] A) :
    (toPoint d g).X (algebraMap k A t) = g (projection d t ht (FullAffine.x t)) := by
  erw [projection, FullAffine.pointMap_x]
  simp only [toPoint, Point.X, Point.map_r, Point.map_q,
    map_mul, AlgHom.commutes]
  rfl

theorem point_Y (g : Coord d →ₐ[k] A) :
    (toPoint d g).Y (algebraMap k A t) = g (projection d t ht (FullAffine.y t)) := by
  erw [projection, FullAffine.pointMap_y]
  simp only [toPoint, Point.Y, Point.X, Point.map_r, Point.map_q,
    map_mul, AlgHom.commutes]
  rfl

theorem projection_cancel (h₂ : (2:k) ≠ 0) (g h : Coord d →ₐ[k] A)
    (he : g.comp (projection d t ht) = h.comp (projection d t ht)) : g = h := by
  have hu : IsUnit (2:A) := by
    simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr h₂).map (algebraMap k A)
  apply toPoint_injective d
  apply Point.eq_of_projection _ hu (parameter d t ht _) _
  · rw [point_X d t ht, point_X d t ht]
    exact DFunLike.congr_fun he (FullAffine.x t)
  · rw [point_Y d t ht, point_Y d t ht]
    exact DFunLike.congr_fun he (FullAffine.y t)

omit ht in
private theorem lift_parameters {B : Type} [CommRing B]
    (π : A →+* B) (hsur : Function.Surjective π)
    (href : ∀ a, IsUnit (π a) → IsUnit a) (h₂ : IsUnit (2:B))
    {d t X Y : A} {d' t' : B} (hd : π d = d') (ht' : π t = t')
    (ht : d^2*t = -1) (hw : Y^2+(X+t)*Y-X^3 = 0)
    (P : Point d') (hX : π X = P.X t') (hY : π Y = P.Y t') :
    ∃ Q : Point d, Q.X t = X ∧ Q.Y t = Y := by
  subst d' t'
  exact lift_coordinates π hsur href h₂ ht hw P hX hY

theorem lift_projection (h₂ : (2:k) ≠ 0) {B : Type} [CommRing B] [Algebra k B]
    (π : A →ₐ[k] B) (hsur : Function.Surjective π)
    (href : ∀ a, IsUnit (π a) → IsUnit a)
    (f : FullAffine.Ring t →ₐ[k] A) (p : Coord d →ₐ[k] B)
    (h : π.comp f = p.comp (projection d t ht)) :
    ∃ g : Coord d →ₐ[k] A, g.comp (projection d t ht) = f := by
  have hu : IsUnit (2:B) := by
    simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr h₂).map (algebraMap k B)
  have hx : π (f (FullAffine.x t)) = (toPoint d p).X (algebraMap k B t) := by
    rw [point_X d t ht]
    exact DFunLike.congr_fun h (FullAffine.x t)
  have hy : π (f (FullAffine.y t)) = (toPoint d p).Y (algebraMap k B t) := by
    rw [point_Y d t ht]
    exact DFunLike.congr_fun h (FullAffine.y t)
  have hw : FullAffine.equation (algebraMap k A t) (f (FullAffine.x t)) (f (FullAffine.y t)) = 0 := by
    simpa only [FullAffine.equation, map_pow, map_mul, map_add, map_sub, map_zero, AlgHom.commutes]
      using congrArg f (FullAffine.satisfies t)
  obtain ⟨Q, h₁, h₂'⟩ := lift_parameters π.toRingHom hsur href hu (π.commutes d) (π.commutes t)
    (parameter d t ht A) hw (toPoint d p) hx hy
  refine ⟨ofPoint d Q, FullAffine.point_ext t _ _ ?_ ?_⟩
  · rw [AlgHom.comp_apply, ← point_X d t ht, toPoint_ofPoint]
    exact h₁
  · rw [AlgHom.comp_apply, ← point_Y d t ht, toPoint_ofPoint]
    exact h₂'

end
end BinomialPowerSums.DixonElliptic.SignedTorus
