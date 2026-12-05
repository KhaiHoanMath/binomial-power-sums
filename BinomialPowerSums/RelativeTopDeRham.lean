import Mathlib.RingTheory.Kaehler.Polynomial
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.Pi

import BinomialPowerSums.PeriodSubquotient
import BinomialPowerSums.RelativePeriodAlgebra
import BinomialPowerSums.RationalParameterDerivative
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.Tactic.Ring

/-! # Top-degree relative forms on a torus with cubical faces

We use the ordinary coordinate volume form. A primitive is specified by its
signed coefficients in the forms obtained by omitting one differential. In
an interval direction the omitted-coordinate coefficient must vanish on both
faces. Thus it is a multiple of the product of the two face equations. There
is no boundary condition in a torus direction. The differential of a
primitive is the divergence of its signed coefficients.

The quotient of top forms by these differentials carries the parameter
connection. Its construction uses that the face equations are independent of
the parameter and that the parameter derivative commutes with the coordinate
derivatives. The scalar derivative appears explicitly in the Leibniz rule.
-/

namespace BinomialPowerSums.RelativeTopDeRham

open scoped Differential

noncomputable section

variable {t c : ℕ} {K A : Type*} [Field K] [CommRing A] [Algebra K A]

/-- Coordinate directions in the torus and affine cube, in that order. -/
abbrev Index (t c : ℕ) := Fin t ⊕ Fin c

/-- The factor in a normal primitive coefficient which enforces both face conditions. -/
def faceFactor (x : Index t c → A) : Index t c → A
  | .inl _ => 1
  | .inr j => x (.inr j) * (1 - x (.inr j))

/-- The ideals of the two opposite faces are comaximal, even after localization. -/
theorem faceFactor_dvd_iff (z a : A) :
    z * (1-z) ∣ a ↔ z ∣ a ∧ 1-z ∣ a := by
  constructor
  · intro h
    exact ⟨(dvd_mul_right z (1-z)).trans h, (dvd_mul_left (1-z) z).trans h⟩
  · rintro ⟨⟨p,hp⟩, ⟨q,hq⟩⟩
    refine ⟨p+q, ?_⟩
    calc
      a = (1-z)*a + z*a := by ring
      _ = (1-z)*(z*p) + z*((1-z)*q) := congrArg₂ (· + ·)
        (congrArg ((1-z) * ·) hp) (congrArg (z * ·) hq)
      _ = _ := by ring

/-- The signed coefficients of a relative primitive vanish on both opposite
faces in each interval direction. -/
def RelativePrimitive (x g : Index t c → A) : Prop :=
  ∀ j : Fin c, x (.inr j) ∣ g (.inr j) ∧ 1-x (.inr j) ∣ g (.inr j)

/-- Restriction to a coordinate face is reduction modulo its defining equation.
This expresses the normal boundary condition as actual vanishing in both face rings. -/
theorem relativePrimitive_iff_face_restriction (x g : Index t c → A) :
    RelativePrimitive x g ↔ ∀ j : Fin c,
      Ideal.Quotient.mk (Ideal.span {x (.inr j)}) (g (.inr j)) = 0 ∧
      Ideal.Quotient.mk (Ideal.span {1-x (.inr j)}) (g (.inr j)) = 0 := by
  simp only [RelativePrimitive, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]

/-- Multiplying arbitrary coefficients by the face factors gives all relative primitives. -/
theorem relativePrimitive_iff (x g : Index t c → A) :
    RelativePrimitive x g ↔ ∃ f : Index t c → A, ∀ i, g i = faceFactor x i * f i := by
  constructor
  · intro hg
    choose f hf using fun j => (faceFactor_dvd_iff _ _).mpr (hg j)
    refine ⟨Sum.elim (fun i => g (.inl i)) f, ?_⟩
    rintro (i|j)
    · simp [faceFactor]
    · exact hf j
  · rintro ⟨f,hf⟩ j
    exact (faceFactor_dvd_iff _ _).mp ⟨f (.inr j),hf (.inr j)⟩

/-- The exterior derivative in top degree, applied to the factored signed primitive. -/
def divergence (x : Index t c → A) (partialD : Index t c → Derivation K A A) :
    (Index t c → A) →ₗ[K] A where
  toFun f := ∑ i, partialD i (faceFactor x i * f i)
  map_add' f g := by simp only [Pi.add_apply, mul_add, map_add, Finset.sum_add_distrib]
  map_smul' a f := by
    simp only [Pi.smul_apply, mul_smul_comm, Derivation.map_smul, RingHom.id_apply, Finset.smul_sum]

/-- Exact top forms are the divergences of relative primitives. -/
def exactForms (x : Index t c → A) (partialD : Index t c → Derivation K A A) : Submodule K A :=
  LinearMap.range (divergence x partialD)

/-- The top-degree quotient of relative coordinate forms. -/
abbrev Top (x : Index t c → A) (partialD : Index t c → Derivation K A A) :=
  A ⧸ exactForms x partialD

/-- The class of a top form represented by its coefficient of the coordinate volume. -/
def topClass (x : Index t c → A) (partialD : Index t c → Derivation K A A) :
    A →ₗ[K] Top x partialD := (exactForms x partialD).mkQ

/-- A top form has zero class exactly when it has a primitive with zero
normal coefficients on the interval faces. -/
theorem topClass_eq_zero_iff (x : Index t c → A) (partialD : Index t c → Derivation K A A) (a : A) :
    topClass x partialD a = 0 ↔
      ∃ g : Index t c → A, RelativePrimitive x g ∧ (∑ i, partialD i (g i)) = a := by
  change Submodule.Quotient.mk a = (0 : Top x partialD) ↔ _
  rw [Submodule.Quotient.mk_eq_zero]
  constructor
  · rintro ⟨f,rfl⟩
    exact ⟨fun i => faceFactor x i * f i, (relativePrimitive_iff _ _).mpr ⟨f, fun _ => rfl⟩, rfl⟩
  · rintro ⟨g,hg,ha⟩
    obtain ⟨f,hf⟩ := (relativePrimitive_iff x g).mp hg
    exact ⟨f, by simpa only [divergence, LinearMap.coe_mk, AddHom.coe_mk, hf] using ha⟩

variable (x : Index t c → A) (partialD : Index t c → Derivation K A A)
    (P : Derivation ℤ A A) (hx : ∀ i, P (x i) = 0)
    (hmix : ∀ i a, P (partialD i a) = partialD i (P a))

include hx in
private theorem parameter_faceFactor (i : Index t c) : P (faceFactor x i) = 0 := by
  rcases i with i|j
  · exact P.map_one_eq_zero
  · simp [faceFactor, Derivation.leibniz, hx]

include hx hmix in
theorem parameter_divergence (f : Index t c → A) :
    P (divergence x partialD f) = divergence x partialD (fun i => P (f i)) := by
  change P (∑ i, partialD i (faceFactor x i * f i)) = ∑ i, partialD i (faceFactor x i * P (f i))
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [hmix, P.leibniz, parameter_faceFactor x P hx, smul_zero, add_zero, smul_eq_mul]

include hx hmix in
theorem parameter_exact {a : A} (ha : a ∈ exactForms x partialD) :
    P a ∈ exactForms x partialD := by
  obtain ⟨f,rfl⟩ := ha
  exact ⟨fun i => P (f i), (parameter_divergence x partialD P hx hmix f).symm⟩

/-- Parameter differentiation on the relative top-degree quotient. -/
def quotientDerivative : Top x partialD →+ Top x partialD :=
  QuotientAddGroup.map (exactForms x partialD).toAddSubgroup (exactForms x partialD).toAddSubgroup
    P.toLinearMap.toAddHom (fun _ ha => parameter_exact x partialD P hx hmix ha)

@[simp] theorem quotientDerivative_class (a : A) :
    quotientDerivative x partialD P hx hmix (topClass x partialD a) = topClass x partialD (P a) := rfl

section Connection

variable [Differential K] (hK : ∀ k : K, P (algebraMap K A k) = algebraMap K A k′)

/-- The parameter derivative gives a connection over the differential field of scalars. -/
def topConnection : PeriodSubquotient.Connection K (Top x partialD) where
  deriv := quotientDerivative x partialD P hx hmix
  leibniz k v := by
    induction v using Submodule.Quotient.induction_on with
    | _ a =>
      change topClass x partialD (P (k • a)) = k′ • topClass x partialD a + k • topClass x partialD (P a)
      rw [← map_smul, ← map_smul, ← map_add]
      apply congrArg (topClass x partialD)
      simp only [Algebra.smul_def, Derivation.leibniz, hK, Algebra.algebraMap_self_apply]
      ring

end Connection

section CoordinateRing

/-- Inverting this one equation simultaneously removes the poles and inverts
every torus coordinate. Here `B` is the polynomial denominator of the rational kernel. -/
def polarPolynomial (B : MvPolynomial (Index t c) K) : MvPolynomial (Index t c) K :=
  B * ∏ i : Fin t, MvPolynomial.X (Sum.inl i)

/-- The coordinate algebra of the affine torus–cube with the poles removed. -/
abbrev OpenRing (B : MvPolynomial (Index t c) K) := Localization.Away (polarPolynomial B)

/-- The torus monomial whose inversion gives the Laurent coordinate ring. -/
def torusMonomial (t c : ℕ) (K : Type*) [Field K] : MvPolynomial (Index t c) K :=
  ∏ i : Fin t, MvPolynomial.X (.inl i)

/-- Inverting the torus monomial first and a Laurent denominator second gives
the same open ring as inverting their product after clearing the Laurent denominator. -/
def iteratedOpenEquiv (B : Localization.Away (torusMonomial t c K)) :
    Localization.Away B ≃ₐ[MvPolynomial (Index t c) K]
      OpenRing (IsLocalization.Away.sec (torusMonomial t c K) B).1 := by
  let T := torusMonomial t c K
  let b := (IsLocalization.Away.sec T B).1
  letI : IsLocalization.Away (polarPolynomial b) (Localization.Away B) := by
    change IsLocalization.Away (b*T) (Localization.Away B)
    rw [mul_comm b T]
    exact IsLocalization.Away.mul_of_associated T b B (IsLocalization.Away.associated_sec_fst T B)
  exact IsLocalization.algEquiv (Submonoid.powers (polarPolynomial b)) _ _

/-- The regular coordinate functions on the complement of the poles. -/
def coordinate (B : MvPolynomial (Index t c) K) (i : Index t c) : OpenRing B :=
  algebraMap _ _ (MvPolynomial.X i : MvPolynomial (Index t c) K)

/-- The angular coordinates really are units in this presentation. -/
theorem torus_coordinate_isUnit (B : MvPolynomial (Index t c) K) (i : Fin t) :
    IsUnit (coordinate B (.inl i)) := by
  let f : Fin t → MvPolynomial (Index t c) K := fun j => MvPolynomial.X (.inl j)
  have hd : f i ∣ ∏ j : Fin t, f j := Finset.dvd_prod_of_mem f (Finset.mem_univ i)
  have hP : f i ∣ polarPolynomial B := dvd_mul_of_dvd_right hd B
  exact IsLocalization.Away.isUnit_of_dvd (S := OpenRing B) (polarPolynomial B) hP

/-- The coefficient of `(N/B) ∏ duᵢ/uᵢ ∏ dvⱼ` in the ordinary coordinate volume form. -/
def rationalDensity (N B : MvPolynomial (Index t c) K) : OpenRing B :=
  algebraMap _ _ N * IsLocalization.Away.invSelf (polarPolynomial B)

/-- Clearing the polar polynomial recovers the numerator, including when there
are no angular variables. -/
theorem polar_mul_rationalDensity (N B : MvPolynomial (Index t c) K) :
    algebraMap _ (OpenRing B) (polarPolynomial B) * rationalDensity N B = algebraMap _ _ N := by
  rw [rationalDensity, mul_left_comm, IsLocalization.Away.mul_invSelf, mul_one]

/-- Top-degree relative coordinate forms modulo relative exact forms on the open pair. -/
abbrev OpenTop (B : MvPolynomial (Index t c) K) :=
  Top (coordinate B) (RelativePeriodAlgebra.fiberDerivative (polarPolynomial B))

/-- The algebraic class of the rational kernel with its logarithmic torus volume form. -/
def rationalTopClass (N B : MvPolynomial (Index t c) K) : OpenTop B :=
  topClass (coordinate B) (RelativePeriodAlgebra.fiberDerivative (polarPolynomial B)) (rationalDensity N B)

section CoordinateDifferentials

open KaehlerDifferential

/-- The coordinate differentials freely generate the relative Kähler
differentials on the complement of the poles. -/
def cotangentBasis (B : MvPolynomial (Index t c) K) :
    Module.Basis (Index t c) (OpenRing B) Ω[OpenRing B⁄K] :=
  ((KaehlerDifferential.mvPolynomialBasis K (Index t c)).baseChange (OpenRing B)).map
    (tensorKaehlerEquivOfFormallyEtale K (MvPolynomial (Index t c) K) (OpenRing B))

@[simp] theorem cotangentBasis_apply (B : MvPolynomial (Index t c) K) (i : Index t c) :
    cotangentBasis B i = D K (OpenRing B) (coordinate B i) := by
  rw [cotangentBasis, Module.Basis.map_apply, Module.Basis.baseChange_apply,
    KaehlerDifferential.mvPolynomialBasis_apply]
  apply (tensorKaehlerEquivOfFormallyEtale K (MvPolynomial (Index t c) K) (OpenRing B)).symm.injective
  rw [LinearEquiv.symm_apply_apply, coordinate, tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap]

/-- The coefficient of each coordinate differential in the universal derivative
is the ordinary partial derivative on the localized fiber ring. -/
theorem cotangent_coord_D (B : MvPolynomial (Index t c) K) (i : Index t c) (a : OpenRing B) :
    (cotangentBasis B).coord i (D K (OpenRing B) a) =
      RelativePeriodAlgebra.fiberDerivative (polarPolynomial B) i a := by
  classical
  let d := ((cotangentBasis B).coord i).compDer (D K (OpenRing B))
  let p := RelativePeriodAlgebra.fiberDerivative (polarPolynomial B) i
  have eq : d = p := by
    apply RelativePeriodAlgebra.etale_derivation_ext (A := MvPolynomial (Index t c) K) (OpenRing B)
    intro f
    induction f using MvPolynomial.induction_on with
    | C k =>
      change d (algebraMap _ _ (algebraMap K (MvPolynomial (Index t c) K) k)) =
        p (algebraMap _ _ (algebraMap K (MvPolynomial (Index t c) K) k))
      rw [← IsScalarTower.algebraMap_apply, d.map_algebraMap, p.map_algebraMap]
    | add f g hf hg => rw [map_add, map_add, map_add, hf, hg]
    | mul_X f j hf =>
      have hj : d (coordinate B j) = p (coordinate B j) := by
        change (cotangentBasis B).coord i (D K (OpenRing B) (coordinate B j)) =
          RelativePeriodAlgebra.fiberDerivative (polarPolynomial B) i
            (algebraMap _ _ (MvPolynomial.X j : MvPolynomial (Index t c) K))
        rw [←cotangentBasis_apply, RelativePeriodAlgebra.fiberDerivative_algebraMap]
        by_cases h : i = j
        · subst j
          simp only [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same,
            MvPolynomial.pderiv_X_self, map_one]
        · rw [MvPolynomial.pderiv_X_of_ne (Ne.symm h), map_zero]
          simp only [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_of_ne h]
      rw [map_mul, d.leibniz, p.leibniz, hf]
      change _ • d (coordinate B j) + _ = _ • p (coordinate B j) + _
      rw [hj]
  exact Derivation.congr_fun eq a

@[instance_reducible] private def uniqueTopIndex (d : ℕ) : Unique (Set.powersetCard (Fin d) d) where
  default := ⟨Finset.univ, by simp⟩
  uniq s := Subtype.ext <| Finset.eq_univ_of_card s.val (by simp)

/-- The coefficient in the coordinate volume form identifies the top exterior
power of the Kähler differentials with the localized coordinate ring, in every dimension. -/
def volumeCoefficient (B : MvPolynomial (Index t c) K) :
    (⋀[OpenRing B]^(t+c) Ω[OpenRing B⁄K]) ≃ₗ[OpenRing B] OpenRing B := by
  classical
  letI := uniqueTopIndex (t+c)
  let b := ((cotangentBasis B).reindex finSumFinEquiv).exteriorPower (t+c)
  exact b.equivFun.trans (LinearEquiv.funUnique _ _ _)

end CoordinateDifferentials

section Parameter

variable [Differential K]

/-- The horizontal parameter derivative on the open torus–cube pair. -/
def openConnection (B : MvPolynomial (Index t c) K) : PeriodSubquotient.Connection K (OpenTop B) :=
  topConnection (coordinate B) (RelativePeriodAlgebra.fiberDerivative (polarPolynomial B))
    (RelativePeriodAlgebra.parameterDerivative (polarPolynomial B))
    (RelativePeriodAlgebra.parameter_coordinate (polarPolynomial B))
    (RelativePeriodAlgebra.parameter_fiber_commute (polarPolynomial B))
    (RelativePeriodAlgebra.parameter_algebraMap (polarPolynomial B))

/-- Differentiation of a rational top class is represented by differentiation of its density. -/
theorem openConnection_rationalTopClass (N B : MvPolynomial (Index t c) K) :
    (openConnection B).deriv (rationalTopClass N B) =
      topClass (coordinate B) (RelativePeriodAlgebra.fiberDerivative (polarPolynomial B))
        (RelativePeriodAlgebra.parameterDerivative (polarPolynomial B) (rationalDensity N B)) := rfl

end Parameter

section Faces

/-- The lower or upper affine face equation, according to the endpoint. -/
def faceEquation (B : MvPolynomial (Index t c) K) (e : Fin c × Bool) : OpenRing B :=
  if e.2 then 1-coordinate B (.inr e.1) else coordinate B (.inr e.1)

/-- The ideal of an intersection of the coordinate faces in the open pair. -/
def faceIdeal (B : MvPolynomial (Index t c) K) (E : Set (Fin c × Bool)) : Ideal (OpenRing B) :=
  Ideal.span (faceEquation B '' E)

theorem faceIdeal_mono (B : MvPolynomial (Index t c) K) {E F : Set (Fin c × Bool)}
    (h : E ⊆ F) : faceIdeal B E ≤ faceIdeal B F := Ideal.span_mono (Set.image_mono h)

variable [Differential K]

attribute [local instance 2000] Ring.toIntAlgebra

/-- Every face-intersection ideal is stable under parameter differentiation. -/
theorem parameter_mem_faceIdeal (B : MvPolynomial (Index t c) K) (E : Set (Fin c × Bool))
    {a : OpenRing B} (ha : a ∈ faceIdeal B E) :
    RelativePeriodAlgebra.parameterDerivative (polarPolynomial B) a ∈ faceIdeal B E := by
  let d := RelativePeriodAlgebra.parameterDerivative (polarPolynomial B)
  change d a ∈ faceIdeal B E
  induction ha using Submodule.span_induction with
  | mem a h =>
    obtain ⟨⟨j,b⟩,_,rfl⟩ := h
    have hz : d (coordinate B (.inr j)) = 0 := RelativePeriodAlgebra.parameter_coordinate _ _
    cases b <;> simp [faceEquation, hz]
  | zero => simp
  | add a b _ _ ha hb => simpa only [map_add] using (faceIdeal B E).add_mem ha hb
  | smul u a ha hd =>
    rw [smul_eq_mul, d.leibniz]
    exact (faceIdeal B E).add_mem ((faceIdeal B E).smul_mem u hd)
      (by simpa [smul_eq_mul, mul_comm] using (faceIdeal B E).smul_mem (d u) ha)

/-- Parameter differentiation in the localized coordinate ring of a face intersection. -/
def faceDerivative (B : MvPolynomial (Index t c) K) (E : Set (Fin c × Bool)) :
    Derivation ℤ (OpenRing B ⧸ faceIdeal B E) (OpenRing B ⧸ faceIdeal B E) :=
  let I := faceIdeal B E
  let d := RelativePeriodAlgebra.parameterDerivative (polarPolynomial B)
  let q : (OpenRing B ⧸ I) →+ (OpenRing B ⧸ I) :=
    QuotientAddGroup.map I.toAddSubgroup I.toAddSubgroup d.toLinearMap.toAddHom
      (fun _ h => parameter_mem_faceIdeal B E h)
  Derivation.mk' q.toIntLinearMap fun x y => by
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective y
    change Ideal.Quotient.mk I (d (a*b)) =
      Ideal.Quotient.mk I a * Ideal.Quotient.mk I (d b) + Ideal.Quotient.mk I b * Ideal.Quotient.mk I (d a)
    simp [d.leibniz, smul_eq_mul]

/-- Restriction of regular functions to any face intersection commutes with the parameter derivative. -/
theorem faceDerivative_mk (B : MvPolynomial (Index t c) K) (E : Set (Fin c × Bool)) (a : OpenRing B) :
    faceDerivative B E (Ideal.Quotient.mk (faceIdeal B E) a) =
      Ideal.Quotient.mk (faceIdeal B E) (RelativePeriodAlgebra.parameterDerivative (polarPolynomial B) a) := rfl

/-- All restriction maps between face intersections are horizontal. -/
theorem faceRestriction_horizontal (B : MvPolynomial (Index t c) K) {E F : Set (Fin c × Bool)}
    (h : E ⊆ F) (u : OpenRing B ⧸ faceIdeal B E) :
    Ideal.Quotient.factor (faceIdeal_mono B h) (faceDerivative B E u) =
      faceDerivative B F (Ideal.Quotient.factor (faceIdeal_mono B h) u) := by
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective u
  rfl

end Faces

section RationalParameter

local instance : Differential (RatFunc ℚ) := RelativePeriodAlgebra.rationalParameter

/-- The concrete connection for the paper's parameter field, with `dz/dz = 1`. -/
def rationalConnection (B : MvPolynomial (Index t c) (RatFunc ℚ)) :
    PeriodSubquotient.Connection (RatFunc ℚ) (OpenTop B) := openConnection B

/-- Multiplication by the rational parameter contributes the class itself to its derivative. -/
theorem rationalConnection_parameter_smul (B : MvPolynomial (Index t c) (RatFunc ℚ)) (u : OpenTop B) :
    (rationalConnection B).deriv ((RatFunc.X : RatFunc ℚ) • u) = u + (RatFunc.X : RatFunc ℚ) • (rationalConnection B).deriv u := by
  rw [(rationalConnection B).leibniz]
  change RelativePeriodAlgebra.rationalParameter.deriv RatFunc.X • u + _ = _
  rw [RelativePeriodAlgebra.rationalParameter_X, one_smul]

end RationalParameter

end CoordinateRing

end
end BinomialPowerSums.RelativeTopDeRham
