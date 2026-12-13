import BinomialPowerSums.MiddleProjectiveTorus
import Mathlib.FieldTheory.RatFunc.Degree
import Mathlib.Algebra.Polynomial.FieldDivision

/-! # Quadratic field of constants of the signed torus

The signed cubic torus over K = ℚ(z) is an affine curve over the quadratic
extension obtained by adjoining d with d²z = -1. The equivalence below
is an equivalence of coordinate rings over K. In particular it does not
discard one of the geometric components of the signed hypersurface.
-/

namespace BinomialPowerSums.DixonElliptic.SignedTorus

open Polynomial
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

abbrev K := RatFunc ℚ
abbrev z := (RatFunc.X : K)
def extensionPolynomial : Polynomial K := X^2 + C z⁻¹

theorem extension_irreducible : Irreducible extensionPolynomial := by
  have hm : extensionPolynomial.Monic := monic_X_pow_add_C z⁻¹ (by decide : 2 ≠ 0)
  have hd : extensionPolynomial.natDegree = 2 := natDegree_X_pow_add_C
  have h : extensionPolynomial ≠ 1 := by intro he; rw [he, natDegree_one] at hd; contradiction
  apply (hm.irreducible_iff_lt_natDegree_lt h).mpr
  intro p hp hn hdiv
  rw [hd] at hn
  have hp1 : p.natDegree = 1 := by simpa using hn
  rw [hp.eq_X_add_C hp1, ← sub_neg_eq_add, ← C_neg] at hdiv
  have he := dvd_iff_isRoot.mp hdiv
  simp only [IsRoot, extensionPolynomial, eval_add, eval_pow, eval_X, eval_C] at he
  have hdeg := congrArg RatFunc.intDegree (eq_neg_of_add_eq_zero_left he)
  rw [RatFunc.intDegree_neg, RatFunc.intDegree_inv, RatFunc.intDegree_X, sq] at hdeg
  by_cases hx : -p.coeff 0 = 0
  · rw [hx,zero_mul,RatFunc.intDegree_zero] at hdeg
    omega
  · rw [RatFunc.intDegree_mul hx hx] at hdeg
    omega

instance : Fact (Irreducible extensionPolynomial) := ⟨extension_irreducible⟩

abbrev L := AdjoinRoot extensionPolynomial
def d : L := AdjoinRoot.root extensionPolynomial
abbrev t := algebraMap K L z

instance : FiniteDimensional K L :=
  (AdjoinRoot.powerBasis extension_irreducible.ne_zero).finite

instance : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective

theorem extension_degree : Module.finrank K L = 2 := by
  rw [PowerBasis.finrank (AdjoinRoot.powerBasis extension_irreducible.ne_zero)]
  exact natDegree_X_pow_add_C

theorem branch_relation : d^2*t = -1 := by
  have h : aeval d extensionPolynomial = 0 := by
    rw [d, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  change aeval d (X^2 + C z⁻¹) = 0 at h
  rw [map_add, map_pow, aeval_X, aeval_C] at h
  rw [eq_neg_of_add_eq_zero_left h, neg_mul, t, ← map_mul,
    inv_mul_cancel₀ RatFunc.X_ne_zero, map_one]

abbrev Branch := Coord d
abbrev Hypersurface := TorusRing z

/-- Extract the signed value in any K-algebra. -/
def constants {A : Type} [CommRing A] [Algebra K A]
    (a : A) (ha : a^2*algebraMap K A z = -1) : L →ₐ[K] A :=
  AdjoinRoot.liftAlgHom extensionPolynomial (Algebra.ofId K A) a <| by
    have h : algebraMap K A z * algebraMap K A z⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel₀ RatFunc.X_ne_zero, map_one]
    simp only [extensionPolynomial, eval₂_add, eval₂_pow, eval₂_X, eval₂_C]
    change a^2 + algebraMap K A z⁻¹ = 0
    linear_combination (algebraMap K A z⁻¹)*ha - a^2*h

theorem constants_d {A : Type} [CommRing A] [Algebra K A]
    (a : A) (ha : a^2 * algebraMap K A z = -1) : constants a ha d = a :=
  AdjoinRoot.liftAlgHom_root _ _ _ _

theorem branch_ext {A : Type} [CommRing A] [Algebra K A] (g h : Branch →ₐ[K] A)
    (hx : g (universal d).x = h (universal d).x)
    (hy : g (universal d).y = h (universal d).y) : g = h := by
  have hi : g (universal d).i = h (universal d).i := by
    apply ((unit_of_product (universal d).hx).map g).mul_left_cancel
    rw [← map_mul, hx, ← map_mul, (universal d).hx, map_one, map_one]
  have hj : g (universal d).j = h (universal d).j := by
    apply ((unit_of_product (universal d).hy).map g).mul_left_cancel
    rw [← map_mul, hy, ← map_mul, (universal d).hy, map_one, map_one]
  have hd : g (algebraMap L Branch d) = h (algebraMap L Branch d) := by
    rw [← (universal d).hd]
    simp only [value, map_mul, map_add, map_sub, map_one, hx, hy, hi, hj]
  have he : g.comp (IsScalarTower.toAlgHom K L Branch) =
      h.comp (IsScalarTower.toAlgHom K L Branch) := AdjoinRoot.algHom_ext hd
  let : Algebra L A := (h.toRingHom.comp (algebraMap L Branch)).toAlgebra
  let g' : Branch →ₐ[L] A := ⟨g.toRingHom, fun a ↦ DFunLike.congr_fun he a⟩
  let h' : Branch →ₐ[L] A := ⟨h.toRingHom, fun _ ↦ rfl⟩
  have heq : g' = h' := toPoint_injective d (Point.eq_of_xy hx hy)
  exact AlgHom.ext (fun a ↦ DFunLike.congr_fun heq a)

private theorem lift_branch {A : Type} [CommRing A] [Algebra K A]
    (a : A) (ha : a^2*algebraMap K A z = -1) (P : Point a) :
    ∃ g : Branch →ₐ[K] A, g (universal d).x = P.x ∧ g (universal d).y = P.y ∧
      g (universal d).i = P.i ∧ g (universal d).j = P.j := by
  let ι := constants a ha
  let : Algebra L A := ι.toAlgebra
  let : IsScalarTower K L A := IsScalarTower.of_algebraMap_eq fun b ↦ (ι.commutes b).symm
  have hh : a = algebraMap L A d := (constants_d a ha).symm
  let Q : Point (algebraMap L A d) := P.map (RingHom.id _) hh
  refine ⟨(ofPoint d Q).restrictScalars K, ?_, ?_, ?_, ?_⟩
  · exact congrArg Point.x (toPoint_ofPoint d Q)
  · exact congrArg Point.y (toPoint_ofPoint d Q)
  · exact congrArg Point.i (toPoint_ofPoint d Q)
  · exact congrArg Point.j (toPoint_ofPoint d Q)

theorem branch_equation : (algebraMap L Branch d)^2 * (algebraMap K Branch z) = -1 :=
  parameter d t branch_relation _

/-- The Laurent substitutions give an isomorphism over the original
parameter field between the signed hypersurface and the quadratic branch. -/
def identify : Hypersurface ≃ₐ[K] Branch := by
  let P := torus z
  let Q := universal d
  let f := ofTorus z (Q.onTorus branch_equation)
  have hu : f P.u = Q.u := ofTorus_u _ _
  have hv : f P.v = Q.v := ofTorus_v _ _
  have hui : f P.ui = Q.ui := ofTorus_ui _ _
  have hvi : f P.vi = Q.vi := ofTorus_vi _ _
  let g := (lift_branch P.branch P.branch_equation P.onBranch).choose
  obtain ⟨hx,hy,hi,hj⟩ := (lift_branch P.branch P.branch_equation P.onBranch).choose_spec
  change g Q.x = P.ui * P.vi at hx
  change g Q.y = -P.vi at hy
  change g Q.i = P.u * P.v at hi
  change g Q.j = -P.v at hj
  refine AlgEquiv.ofAlgHom f g (branch_ext _ _ ?_ ?_) (torus_ext z ?_ ?_)
  · change f (g Q.x) = Q.x
    rw [hx,map_mul,hui,hvi,Point.ui,Point.vi]
    linear_combination Q.x * Q.hy
  · change f (g Q.y) = Q.y
    rw [hy,map_neg,hvi,Point.vi,neg_neg]
  · change g (f P.u) = P.u
    rw [hu,Point.u,map_mul,map_neg,hy,hi]
    linear_combination P.u * P.hv
  · change g (f P.v) = P.v
    rw [hv,Point.v,map_neg,hj,neg_neg]

end
end BinomialPowerSums.DixonElliptic.SignedTorus
