import Mathlib.RingTheory.GradedAlgebra.HomogeneousLocalization
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-! # The affine coordinate charts of projective space

The degree-zero fractions in the localization of the homogeneous coordinate
ring at `X i` form a polynomial ring in the ratios `X j / X i`, for `j ≠ i`.
We construct both coordinate maps over the coefficient ring.
-/

namespace BinomialPowerSums.ProjectivePolynomialChart

open MvPolynomial HomogeneousLocalization
open scoped BigOperators
noncomputable section
attribute [local instance] MvPolynomial.gradedAlgebra

variable {k σ : Type*} [CommRing k]

abbrev Grading (σ k : Type*) [CommRing k] := homogeneousSubmodule σ k
abbrev Chart (k : Type*) [CommRing k] {σ : Type*} (i : σ) :=
  HomogeneousLocalization.Away (Grading σ k) (X i)
abbrev Coords (k : Type*) [CommRing k] {σ : Type*} (i : σ) :=
  MvPolynomial {j : σ // j ≠ i} k

private def variableValue (i j : σ) : Coords k i := by
  classical exact if h : j = i then 1 else X ⟨j,h⟩

private def substitute (i : σ) : MvPolynomial σ k →+* Coords k i :=
  eval₂Hom C (variableValue i)

private lemma substitute_pivot (i : σ) : substitute (k := k) i (X i) = 1 := by
  classical simp [substitute, variableValue]

private def dehom (i : σ) : Chart k i →+* Coords k i :=
  (Localization.awayLift (substitute i) (X i)
    (by rw [substitute_pivot]; exact isUnit_one)).comp
      (algebraMap (Chart k i) (Localization.Away (X i : MvPolynomial σ k)))

private lemma dehom_mk (i : σ) (n : ℕ) (p : MvPolynomial σ k)
    (hp : p ∈ Grading σ k (n • (1 : ℕ))) :
    dehom i (Away.mk _ (isHomogeneous_X k i) n p hp) = substitute i p := by
  change Localization.awayLift (substitute i) (X i) (by simp [substitute_pivot])
    (Localization.mk p ⟨(X i) ^ n, n, rfl⟩) = _
  simpa using Localization.awayLift_mk (substitute i) (X i) p 1
    (by simp [substitute_pivot]) n

private def constants (i : σ) : k →+* Chart k i :=
  (algebraMap (Grading σ k 0) (Chart k i)).comp (algebraMap k (Grading σ k 0))

private def ratio (i : σ) (j : {j : σ // j ≠ i}) : Chart k i :=
  Away.mk _ (isHomogeneous_X k i) 1 (X j.val) (by simpa using isHomogeneous_X k j.val)

private def homogenize (i : σ) : Coords k i →+* Chart k i := eval₂Hom (constants i) (ratio i)

private lemma dehom_constants (i : σ) (a : k) : dehom i (constants i a) = C a := by
  exact (dehom_mk i 0 (C a) (isHomogeneous_C σ a)).trans (by simp [substitute])

private lemma dehom_homogenize (i : σ) (a : Coords k i) : dehom i (homogenize i a) = a := by
  have h : (dehom i).comp (homogenize i) = RingHom.id (Coords k i) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simpa [homogenize] using dehom_constants i r
    · intro j
      classical simp [homogenize, ratio, dehom_mk, substitute, variableValue, j.2]
  exact DFunLike.congr_fun h a

private lemma eval₂_scaled {S : Type*} [CommRing S] (f : k →+* S) (g : σ → S)
    (z : S) {p : MvPolynomial σ k} {n : ℕ} (hp : p.IsHomogeneous n) :
    p.eval₂ f (fun j ↦ z * g j) = z ^ n * p.eval₂ f g := by
  classical
  simp only [eval₂_eq, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  rw [Finset.prod_congr rfl (fun j _ ↦ mul_pow z (g j) (d j)), Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum]
  rw [← hp.degree_eq_sum_deg_support hd]
  ac_rfl

private abbrev Loc (k : Type*) [CommRing k] {σ : Type*} (i : σ) :=
  Localization.Away (X i : MvPolynomial σ k)

private abbrev intoLoc (i : σ) := algebraMap (MvPolynomial σ k) (Loc k i)

private abbrev invPivot (i : σ) : Loc k i := IsLocalization.Away.invSelf (X i : MvPolynomial σ k)

private lemma mk_as_scaled (i : σ) (n : ℕ) (p : MvPolynomial σ k)
    (hp : p ∈ Grading σ k (n • (1 : ℕ))) :
    (Away.mk _ (isHomogeneous_X k i) n p hp).val = invPivot i ^ n * intoLoc i p := by
  change Localization.mk (S := Submonoid.powers (X i : MvPolynomial σ k)) p ⟨(X i) ^ n, n, rfl⟩ = _
  rw [Localization.mk_eq_mk', IsLocalization.mk'_eq_iff_eq_mul]
  change intoLoc i p = invPivot i ^ n * intoLoc i p * intoLoc i ((X i) ^ n)
  rw [map_pow]
  calc
    _ = (intoLoc i (X i) * invPivot i) ^ n * intoLoc i p := by
      simp [intoLoc, invPivot]
    _ = _ := by rw [mul_pow]; simp only [mul_assoc, mul_comm, mul_left_comm]

private lemma normalize (i : σ) (p : MvPolynomial σ k) :
    (homogenize i (substitute i p)).val =
      p.eval₂ ((intoLoc i).comp C) (fun j ↦ invPivot i * intoLoc i (X j)) := by
  let φ := (algebraMap (Chart k i) (Loc k i)).comp ((homogenize i).comp (substitute i))
  have hφ : φ = eval₂Hom ((intoLoc i).comp C) (fun j ↦ invPivot i * intoLoc i (X j)) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      change ((homogenize i) (substitute i (C a))).val = _
      simp only [substitute, eval₂Hom_C, homogenize]
      rfl
    · intro j
      by_cases h : j = i
      · subst j
        classical simp [φ, substitute, variableValue, intoLoc, invPivot]
        rw [mul_comm]
        exact (IsLocalization.Away.mul_invSelf (S := Loc k i) (X i : MvPolynomial σ k)).symm
      · classical simp [φ, substitute, variableValue, h, homogenize, ratio, mk_as_scaled]
  exact DFunLike.congr_fun hφ p

private lemma homogenize_dehom (i : σ) (a : Chart k i) : homogenize i (dehom i a) = a := by
  obtain ⟨n, p, hp, rfl⟩ := Away.mk_surjective (Grading σ k) (isHomogeneous_X k i) a
  rw [dehom_mk]
  apply HomogeneousLocalization.val_injective
  rw [normalize, mk_as_scaled, eval₂_scaled _ _ _ (by simpa using hp : p.IsHomogeneous n)]
  congr 1
  have h : eval₂Hom ((intoLoc i).comp C) (fun j ↦ intoLoc i (X j)) = intoLoc (k := k) i := by
    apply MvPolynomial.ringHom_ext <;> simp
  exact DFunLike.congr_fun h p

/-- Setting the pivot coordinate to one identifies the affine projective
chart with the polynomial ring on all the other coordinates. -/
def chartEquiv (k : Type*) [CommRing k] {σ : Type*} (i : σ) : Chart k i ≃+* Coords k i :=
  RingEquiv.ofRingHom (dehom i) (homogenize i)
    (DFunLike.ext _ _ (dehom_homogenize i)) (DFunLike.ext _ _ (homogenize_dehom i))

/-- A degree-zero fraction is evaluated by setting the pivot to one in
its numerator. -/
theorem chartEquiv_mk (i : σ) (n : ℕ) (p : MvPolynomial σ k)
    (hp : p ∈ Grading σ k (n • (1 : ℕ))) :
    chartEquiv k i (Away.mk _ (isHomogeneous_X k i) n p hp) =
      eval₂Hom C (fun j ↦ by
        classical exact if h : j = i then 1 else X ⟨j,h⟩) p :=
  dehom_mk i n p hp

/-- Dehomogenization fixes the coefficients of the base ring. -/
theorem chartEquiv_constants (i : σ) (a : k) :
    chartEquiv k i (HomogeneousLocalization.fromZeroRingHom (Grading σ k) _
      (algebraMap k (Grading σ k 0) a)) = C a :=
  dehom_constants i a

end
end BinomialPowerSums.ProjectivePolynomialChart
