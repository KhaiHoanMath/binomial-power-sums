import BinomialPowerSums.MiddleProjectiveRing

/-! # The signed hypersurface before passage to a quadratic branch

Use the presentation of the two-dimensional torus by two units and their
inverses. In these coordinates the third defining equation is 1-zS = 0
with S the negative square of the alternating symbol.
-/

namespace BinomialPowerSums.DixonElliptic.SignedTorus
noncomputable section

variable {R : Type} [CommRing R] {t d : R}

def signedSymbol (u v ui vi : R) := -((1+u)*(1+v)*(1-ui*vi))^2

@[ext] structure TorusPoint (t : R) where
  u : R
  v : R
  ui : R
  vi : R
  hu : u * ui = 1
  hv : v * vi = 1
  ht : t * signedSymbol u v ui vi = 1

def Point.onTorus (P : Point d) (h : d^2*t = -1) : TorusPoint t where
  u := P.u
  v := P.v
  ui := P.ui
  vi := P.vi
  hu := P.u_unit
  hv := P.v_unit
  ht := by
    rw [signedSymbol, P.symbol]
    linear_combination -h

namespace TorusPoint

variable (P : TorusPoint t)

def branch := -((1+P.u)*(1+P.v)*(1-P.ui*P.vi))

theorem branch_equation : P.branch^2*t = -1 := by
  have he := P.ht
  unfold signedSymbol at he
  unfold branch
  linear_combination -he

def onBranch : Point P.branch where
  x := P.ui * P.vi
  y := -P.vi
  i := P.u * P.v
  j := -P.v
  hx := by linear_combination P.v*P.vi * P.hu + P.hv
  hy := by linear_combination P.hv
  hd := by
    unfold value branch
    linear_combination -(1+P.v)*P.vi*P.hu - (P.u+1)*P.hv

theorem onBranch_onTorus :
    P.onBranch.onTorus P.branch_equation = P := by
  apply TorusPoint.ext
  · change - -P.vi * (P.u*P.v) = P.u
    linear_combination P.u * P.hv
  · change - -P.v = P.v
    ring
  · change -(P.ui*P.vi) * (-P.v) = P.ui
    linear_combination P.ui * P.hv
  · change - -P.vi = P.vi
    ring

end TorusPoint

open MvPolynomial

variable {k : Type} [Field k] (z : k)

def torusIdeal : Ideal (MvPolynomial (Fin 4) k) :=
  Ideal.span { X 0 * X 2 - 1, X 1 * X 3 - 1,
    1 - C z * signedSymbol (X 0) (X 1) (X 2) (X 3) }

abbrev TorusRing := MvPolynomial (Fin 4) k ⧸ torusIdeal z

def torus : TorusPoint (algebraMap k (TorusRing z) z) where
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
  ht := by
    have h : Ideal.Quotient.mk (torusIdeal z)
        (1 - C z * signedSymbol (X 0) (X 1) (X 2) (X 3)) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
    symm
    simpa only [signedSymbol, map_add, map_mul, map_sub, map_one, map_neg, map_pow, sub_eq_zero]
      using! h

variable {A : Type} [CommRing A] [Algebra k A]
variable (P : TorusPoint (algebraMap k A z))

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
    simpa [evalTorus, signedSymbol] using sub_eq_zero.mpr P.ht.symm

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
    apply ((unit_of_product hxy).map g).mul_left_cancel
    rw [← map_mul, he, ← map_mul, hxy, map_one, map_one]
  apply Ideal.Quotient.algHom_ext
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i
  · exact hu
  · exact hv
  · exact inv _ _ (torus z).hu hu
  · exact inv _ _ (torus z).hv hv

end
end BinomialPowerSums.DixonElliptic.SignedTorus
