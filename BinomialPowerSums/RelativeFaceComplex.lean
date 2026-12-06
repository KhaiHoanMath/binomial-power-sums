import Mathlib.Algebra.Category.Ring.Basic
import Mathlib.Algebra.Module.LocalizedModule.Exact
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Tactic

/-! # Restricting polynomials to the faces of a cube

In degree zero the augmented complex contains the ambient polynomial ring.
Degree one contains the polynomials on its facets, degree two the polynomials
on their pairwise intersections, and so on. Adding a coordinate retains each
old face as a cylinder and adds its two endpoint faces. This recursive ordering
fixes the signs of the alternating restriction map.

Affine interpolation splits the two endpoint evaluations. It gives exactness
in all positive degrees over an arbitrary commutative coefficient ring.
-/

namespace BinomialPowerSums.RelativeFaces

open Polynomial
universe u
noncomputable section

variable {A B : Type u} [CommRing A] [CommRing B]

private def lift (f : A →+ B) : A[X] →+ B[X] where
  toFun p := ⟨.ofCoeff (p.toFinsupp.coeff.mapRange f f.map_zero)⟩
  map_zero' := by ext k; exact f.map_zero
  map_add' p q := by
    ext k
    change f ((p + q).coeff k) = f (p.coeff k) + f (q.coeff k)
    rw [coeff_add, map_add]

@[simp] private theorem coeff_lift (f : A →+ B) (p : A[X]) (k : ℕ) :
    (lift f p).coeff k = f (p.coeff k) := rfl

@[simp] private theorem lift_monomial (f : A →+ B) (k : ℕ) (a : A) :
    lift f (monomial k a) = monomial k (f a) := by
  ext i
  by_cases h : k = i <;> simp [coeff_monomial, h]

private theorem eval_zero_lift (f : A →+ B) (p : A[X]) :
    (lift f p).eval 0 = f (p.eval 0) := by simp only [← coeff_zero_eq_eval_zero, coeff_lift]

private theorem eval_one_lift (f : A →+ B) (p : A[X]) :
    (lift f p).eval 1 = f (p.eval 1) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial k a => simp

private def interpolate (a b : A) : A[X] := monomial 0 a + monomial 1 (b-a)

@[simp] private theorem interpolate_zero (a b : A) : (interpolate a b).eval 0 = a := by
  simp [interpolate]

@[simp] private theorem interpolate_one (a b : A) : (interpolate a b).eval 1 = b := by
  simp [interpolate]

@[simp] private theorem lift_interpolate (f : A →+ B) (a b : A) :
    lift f (interpolate a b) = interpolate (f a) (f b) := by simp only [interpolate, map_add, lift_monomial, map_sub]

private theorem exists_lift (f : A →+ B) (p : B[X]) (hp : ∀ k, ∃ a, f a = p.coeff k) :
    ∃ q, lift f q = p := by
  classical
  choose a ha using hp
  refine ⟨∑ k ∈ p.support, monomial k (a k), ?_⟩
  simp only [map_sum, lift_monomial, ha, ← as_sum_support p]

/-- Cochains of degree `k` in the augmented coordinate-face resolution with
`n` interval variables. The recursive coefficient rings are iterated
polynomials and finite products. -/
@[reducible] def row (R : Type u) [CommRing R] : ℕ → ℕ → CommRingCat.{u}
  | 0, 0 => CommRingCat.of R
  | 0, _+1 => CommRingCat.of PUnit
  | n+1, 0 => CommRingCat.of (Polynomial (row R n 0))
  | n+1, k+1 => CommRingCat.of
      (Polynomial (row R n (k+1)) × row R n k × row R n k)

variable (R : Type u) [CommRing R]

/-- Alternating restriction to faces. The sign on an old differential reverses
when the new coordinate has already been fixed at an endpoint. -/
def differential : (n k : ℕ) → row R n k →+ row R n (k+1)
  | 0, _ => 0
  | n+1, 0 =>
    { toFun := fun p => (lift (differential n 0) p, p.eval 0, p.eval 1)
      map_zero' := by simp
      map_add' := by intro p q; simp }
  | n+1, k+1 =>
    { toFun := fun p => (lift (differential n (k+1)) p.1,
        p.1.eval 0 - differential n k p.2.1, p.1.eval 1 - differential n k p.2.2)
      map_zero' := by simp
      map_add' := by intro p q; ext <;> simp <;> abel }

private theorem lift_sq {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]
    (f : A →+ B) (g : B →+ C) (h : ∀ x, g (f x) = 0) (p : A[X]) :
    lift g (lift f p) = 0 := by ext; simp [h]

/-- Every codimension-two incidence appears with opposite signs. -/
theorem differential_sq (n k : ℕ) (p : row R n k) :
    differential R n (k+1) (differential R n k p) = 0 := by
  induction n generalizing k with
  | zero => simp [differential]
  | succ n ih =>
    cases k with
    | zero =>
      change (lift _ (lift _ p), (lift _ p).eval 0 - _, (lift _ p).eval 1 - _) = _
      exact Prod.ext (lift_sq _ _ (ih 0) p)
        (Prod.ext (by change (lift _ p).eval 0 - _ = 0; rw [eval_zero_lift]; exact sub_self _) (by change (lift _ p).eval 1 - _ = 0; rw [eval_one_lift]; exact sub_self _))
    | succ k =>
      change (lift _ (lift _ p.1), (lift _ p.1).eval 0 - _, (lift _ p.1).eval 1 - _) = _
      exact Prod.ext (lift_sq _ _ (ih (k+1)) p.1)
        (Prod.ext (by change (lift _ p.1).eval 0 - differential R n _ (_ - _) = 0; rw [eval_zero_lift, map_sub, ih, sub_zero, sub_self])
          (by change (lift _ p.1).eval 1 - differential R n _ (_ - _) = 0; rw [eval_one_lift, map_sub, ih, sub_zero, sub_self]))

/-- The augmented coordinate-face complex is exact in every positive degree.
In degree one this extends every compatible collection of facet polynomials
to an ambient polynomial. -/
theorem exact_positive (n k : ℕ) (p : row R n (k+1))
    (hp : differential R n (k+1) p = 0) :
    ∃ q, differential R n k q = p := by
  induction n generalizing k with
  | zero => exact ⟨0, Subsingleton.elim _ _⟩
  | succ n ih =>
    have hz : lift (differential R n (k+1)) p.1 = 0 := congrArg Prod.fst hp
    have ha : p.1.eval 0 = differential R n k p.2.1 := sub_eq_zero.mp
      (congrArg (fun x => x.2.1) hp)
    have hb : p.1.eval 1 = differential R n k p.2.2 := sub_eq_zero.mp
      (congrArg (fun x => x.2.2) hp)
    obtain ⟨q, hq⟩ := exists_lift (differential R n k) p.1 (fun j => ih k _ (by
      simpa using congrArg (fun f => Polynomial.coeff f j) hz))
    let g := q + interpolate (p.2.1 - q.eval 0) (p.2.2 - q.eval 1)
    have hga : g.eval 0 = p.2.1 := by simp [g]
    have hgb : g.eval 1 = p.2.2 := by simp [g]
    have hgc : lift (differential R n k) g = p.1 := by
      have h0 := congrArg (fun z => Polynomial.eval 0 z) hq
      have h1 := congrArg (fun z => Polynomial.eval 1 z) hq
      rw [eval_zero_lift, ha] at h0
      rw [eval_one_lift, hb] at h1
      simp only [g, map_add, lift_interpolate, map_sub, h0, h1, sub_self, hq]
      simp [interpolate]
    cases k with
    | zero => exact ⟨g, Prod.ext hgc (Prod.ext hga hgb)⟩
    | succ k =>
      refine ⟨(g,0,0), Prod.ext hgc (Prod.ext ?_ ?_)⟩
      · change g.eval 0 - differential R n k 0 = _
        simpa using hga
      · change g.eval 1 - differential R n k 0 = _
        simpa using hgb

/-- Vanishing on both endpoints of every coordinate, including all faces
in the earlier variables coefficient by coefficient. -/
def vanishes : (n : ℕ) → row R n 0 → Prop
  | 0, _ => True
  | n+1, p => (∀ k, vanishes n (p.coeff k)) ∧ p.eval 0 = 0 ∧ p.eval 1 = 0

theorem kernel_zero (n : ℕ) (p : row R n 0) :
    differential R n 0 p = 0 ↔ vanishes R n p := by
  induction n with
  | zero => simp [differential, vanishes]
  | succ n ih =>
    change (lift (differential R n 0) p, p.eval 0, p.eval 1) = 0 ↔ _
    constructor
    · intro h
      refine ⟨fun k => (ih _).mp ?_, congrArg (fun x => x.2.1) h, congrArg (fun x => x.2.2) h⟩
      simpa using congrArg (fun x => (Prod.fst x).coeff k) h
    · rintro ⟨hc,ha,hb⟩
      apply Prod.ext _ (Prod.ext ha hb)
      ext k
      simpa using (ih _).mpr (hc k)

/-- The ambient coordinate ring in the cubical presentation. -/
def ambientEquiv : (n : ℕ) → MvPolynomial (Fin n) R ≃+* row R n 0
  | 0 => MvPolynomial.isEmptyRingEquiv R (Fin 0)
  | n+1 => (MvPolynomial.finSuccEquiv R n).toRingEquiv.trans (mapEquiv (ambientEquiv n))

/-- The product of all coordinate-face equations, in recursive polynomial
coordinates. It cuts out the union of the faces as an effective divisor. -/
def boundary : (n : ℕ) → row R n 0
  | 0 => 1
  | n+1 => C (boundary n) * (X * (X - 1))

private theorem boundary_regular (n : ℕ) : IsLeftRegular (boundary R n) := by
  induction n with
  | zero => intro a b h; simpa [boundary] using h
  | succ n ih =>
    have hc : IsLeftRegular (C (boundary R n)) := by
      intro a b h
      ext k
      apply ih
      simpa only [coeff_C_mul] using congrArg (fun p => coeff p k) h
    have hx : IsLeftRegular ((X : (row R n 0)[X]) * (X - 1)) := by
      exact monic_X.isRegular.left.mul (by simpa using (monic_X_sub_C (1 : row R n 0)).isRegular.left)
    exact hc.mul hx

private theorem vanishes_iff_boundary_dvd (n : ℕ) (p : row R n 0) :
    vanishes R n p ↔ boundary R n ∣ p := by
  induction n with
  | zero => simp [vanishes, boundary]
  | succ n ih =>
    constructor
    · rintro ⟨hc,h0,h1⟩
      obtain ⟨q,hq⟩ := (C_dvd_iff_dvd_coeff (boundary R n) p).mpr (fun k => (ih _).mp (hc k))
      have hqeval (u : row R n 0) (hu : p.eval u = 0) : q.eval u = 0 := by
        apply boundary_regular R n
        simpa [hq] using hu
      have hq0 : X ∣ q := X_dvd_iff.mpr (by rw [coeff_zero_eq_eval_zero]; exact hqeval 0 h0)
      obtain ⟨s,hs⟩ := hq0
      have hs1 : s.eval 1 = 0 := by simpa [hs] using hqeval 1 h1
      have hlast : X - 1 ∣ s := by simpa using (dvd_iff_isRoot.mpr hs1 : X - C 1 ∣ s)
      obtain ⟨t,ht⟩ := hlast
      exact ⟨t, by rw [hq,hs,ht]; change _ = (C _ * (X * (X - 1))) * t; ring⟩
    · rintro ⟨q,hq⟩
      change p = (C (boundary R n) * (X * (X-1))) * q at hq
      have hc : C (boundary R n) ∣ p := ⟨_, hq.trans (mul_assoc _ _ _)⟩
      exact ⟨fun k => (ih _).mpr ((C_dvd_iff_dvd_coeff _ _).mp hc k),
        by simp [hq], by simp [hq]⟩

/-- The joint kernel of the coordinate-face restrictions is the principal
ideal generated by the product of the face equations. -/
theorem kernel_eq_boundary (n : ℕ) (p : row R n 0) :
    differential R n 0 p = 0 ↔ boundary R n ∣ p :=
  (kernel_zero R n p).trans (vanishes_iff_boundary_dvd R n p)

/-- The recursive boundary element is the ordinary product of the endpoint equations. -/
theorem ambientEquiv_boundary (n : ℕ) :
    ambientEquiv R n (∏ i : Fin n, MvPolynomial.X i * (MvPolynomial.X i - 1)) = boundary R n := by
  induction n with
  | zero => simp [boundary]
  | succ n ih =>
    have hz : ambientEquiv R (n+1) (MvPolynomial.X 0) = (X : (row R n 0)[X]) := by
      change map _ ((MvPolynomial.finSuccEquiv R n) (.X 0)) = X
      rw [MvPolynomial.finSuccEquiv_X_zero, map_X]
    have hs (i : Fin n) : ambientEquiv R (n+1) (MvPolynomial.X i.succ) =
        C (ambientEquiv R n (MvPolynomial.X i)) := by
      change map _ ((MvPolynomial.finSuccEquiv R n) (.X i.succ)) = _
      rw [MvPolynomial.finSuccEquiv_X_succ, map_C]
      rfl
    rw [Fin.prod_univ_succ, map_mul, map_prod]
    change _ = C (boundary R n) * (X * (X - 1))
    rw [← ih]
    simp only [map_mul, map_sub, map_one, map_prod, hz, hs]
    ring

/-- In the usual coordinates the ideal of the boundary is generated by
`∏ i, X i * (X i - 1)`, over any commutative ring. -/
theorem kernel_mvPolynomial (n : ℕ) (p : MvPolynomial (Fin n) R) :
    differential R n 0 (ambientEquiv R n p) = 0 ↔
      (∏ i : Fin n, MvPolynomial.X i * (MvPolynomial.X i - 1)) ∣ p := by
  rw [kernel_eq_boundary, ← ambientEquiv_boundary]
  constructor
  · intro h
    simpa using (ambientEquiv R n).symm.toRingHom.map_dvd h
  · exact (ambientEquiv R n).toRingHom.map_dvd

private def restrictPositive : (n k : ℕ) → row R n 0 →+* row R n (k+1)
  | 0, _ => { toFun _ := PUnit.unit, map_zero' := rfl, map_one' := rfl,
              map_add' _ _ := rfl, map_mul' _ _ := rfl }
  | n+1, k =>
    let lower : row R n 0 →+* row R n k := match k with
      | 0 => RingHom.id _
      | j+1 => restrictPositive n j
    (mapRingHom (restrictPositive n k)).prod <|
      (lower.comp (evalRingHom 0)).prod (lower.comp (evalRingHom 1))

/-- Restrict a scalar polynomial to each intersection represented in a row.
This is the ambient coordinate ring action on the restriction complex. -/
def restrictTo (n : ℕ) : (k : ℕ) → row R n 0 →+* row R n k
  | 0 => RingHom.id _
  | k+1 => restrictPositive R n k

@[simp] private theorem restrictTo_zero (n : ℕ) : restrictTo R n 0 = RingHom.id _ := rfl

private theorem lift_scalar {T : Type u} [CommRing T] (a : T →+* A) (b : T →+* B)
    (f : A →+ B) (hf : ∀ s x, f (a s * x) = b s * f x) (s : T[X]) (p : A[X]) :
    lift f (map a s * p) = map b s * lift f p := by
  ext k
  simp only [coeff_lift, coeff_mul, coeff_map, map_sum, hf]

private theorem eval_map_zero (a : A →+* B) (p : A[X]) : (map a p).eval 0 = a (p.eval 0) := by
  rw [eval_map, ← a.map_zero, eval₂_at_apply]

private theorem eval_map_one (a : A →+* B) (p : A[X]) : (map a p).eval 1 = a (p.eval 1) := by
  rw [eval_map, ← a.map_one, eval₂_at_apply]

theorem differential_scalar (n k : ℕ) (s : row R n 0) (p : row R n k) :
    differential R n k (restrictTo R n k s * p) =
      restrictTo R n (k+1) s * differential R n k p := by
  induction n generalizing k with
  | zero => simp [differential]
  | succ n ih =>
    cases k with
    | zero =>
      apply Prod.ext
      · change lift _ (s*p) = map (restrictTo R n 1) s * lift _ p
        simpa [restrictTo] using lift_scalar (restrictTo R n 0) (restrictTo R n 1)
          (differential R n 0) (ih 0) s p
      · apply Prod.ext
        · change (s*p).eval 0 = restrictTo R n 0 (s.eval 0) * p.eval 0
          rw [restrictTo_zero, RingHom.id_apply, eval_mul]
        · change (s*p).eval 1 = restrictTo R n 0 (s.eval 1) * p.eval 1
          rw [restrictTo_zero, RingHom.id_apply, eval_mul]
    | succ k =>
      apply Prod.ext (lift_scalar _ _ _ (ih (k+1)) s p.1)
      apply Prod.ext
      · change (map (restrictTo R n (k+1)) s * p.1).eval 0 -
            differential R n k (restrictTo R n k (s.eval 0) * p.2.1) =
          restrictTo R n (k+1) (s.eval 0) * (p.1.eval 0 - differential R n k p.2.1)
        rw [eval_mul, eval_map_zero, ih, mul_sub]
      · change (map (restrictTo R n (k+1)) s * p.1).eval 1 -
            differential R n k (restrictTo R n k (s.eval 1) * p.2.2) =
          restrictTo R n (k+1) (s.eval 1) * (p.1.eval 1 - differential R n k p.2.2)
        rw [eval_mul, eval_map_one, ih, mul_sub]

/-- The module structure used to localize all face rows at the same ambient
denominator. On a stratum it acts through the restriction of that denominator. -/
scoped instance ambientModule (n : ℕ) : (k : ℕ) → Module (row R n 0) (row R n k)
  | 0 => Semiring.toModule
  | k+1 => (restrictTo R n (k+1)).toModule

def differentialLinear (n k : ℕ) : row R n k →ₗ[row R n 0] row R n (k+1) where
  __ := differential R n k
  map_smul' s p := by cases k <;> exact differential_scalar R n _ s p

/-- Alternating face restriction after localization in the ambient polynomial
ring. In particular the multiplicative set can be generated by the product of
a polar denominator and the coordinates that must be inverted. -/
def localizedDifferential (n k : ℕ) (S : Submonoid (row R n 0)) :
    LocalizedModule S (row R n k) →ₗ[row R n 0] LocalizedModule S (row R n (k+1)) :=
  IsLocalizedModule.map S (LocalizedModule.mkLinearMap S _) (LocalizedModule.mkLinearMap S _)
    (differentialLinear R n k)

/-- Restriction to a principal open, or any multiplicative localization,
preserves the augmented face resolution in every positive degree. -/
theorem localized_exact (n k : ℕ) (S : Submonoid (row R n 0)) :
    Function.Exact (localizedDifferential R n k S) (localizedDifferential R n (k+1) S) := by
  apply LocalizedModule.map_exact
  intro p
  constructor
  · exact exact_positive R n k p
  · rintro ⟨q,rfl⟩
    exact differential_sq R n k q

/-- Multiplication by the product of the face equations gives the augmentation
from the ideal of the boundary. -/
def boundaryMap (n : ℕ) : row R n 0 →ₗ[row R n 0] row R n 0 where
  toFun a := boundary R n * a
  map_add' := mul_add _
  map_smul' r a := by
    change boundary R n * (restrictTo R n 0 r * a) = restrictTo R n 0 r * (boundary R n * a)
    ring

/-- The joint kernel in the polar-open coordinate ring is still the image
of multiplication by the boundary equation. -/
theorem localized_kernel_zero (n : ℕ) (S : Submonoid (row R n 0)) :
    Function.Exact (IsLocalizedModule.map S (LocalizedModule.mkLinearMap S _)
      (LocalizedModule.mkLinearMap S _) (boundaryMap R n)) (localizedDifferential R n 0 S) := by
  apply LocalizedModule.map_exact
  intro p
  change differential R n 0 p = 0 ↔ ∃ a, boundary R n * a = p
  rw [kernel_eq_boundary]
  exact exists_congr (fun _ => eq_comm)

end
end BinomialPowerSums.RelativeFaces
