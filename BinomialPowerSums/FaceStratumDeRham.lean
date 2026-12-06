import BinomialPowerSums.RelativeCoordinateComplex

/-! # Exterior differentiation and restriction on cubical strata

Restricting a coordinate form to an intersection of faces has two effects. Its
coefficients descend to the quotient by the face equations, and any wedge
containing a fixed coordinate differential disappears. The surviving partial
derivatives preserve the face ideal. They give the exterior differential on
tangential coefficients in every degree. All face inclusions act by horizontal
cochain maps, and the simultaneous kernel on the facets is the relative complex.
-/

namespace BinomialPowerSums.FaceStratumDeRham

open RelativeTopDeRham RelativePeriodAlgebra
open scoped Differential

noncomputable section

variable {K : Type*} [Field K] {t c k : ℕ}
variable (B : MvPolynomial (Index t c) K)
variable (E : Set (Fin c × Bool))

abbrev FaceRing := OpenRing B ⧸ faceIdeal B E

/-- A tangent coordinate is one whose value has not been fixed on the stratum. -/
def Tangent (i : Fin (t+c)) : Prop :=
  ∀ e ∈ E, i ≠ (finSumFinEquiv : Index t c ≃ _) (.inr e.1)

/-- Increasing wedges of tangent coordinate differentials. -/
abbrev TangentWedge (k : ℕ) :=
  {w : Fin k ↪o Fin (t+c) // ∀ i, Tangent E (w i)}

abbrev Form (k : ℕ) := TangentWedge (t := t) E k → FaceRing B E

/-- Pull back an ambient form by the closed immersion of a face stratum. -/
def pullback (k : ℕ) :
    CoordinateForm (t+c) k (OpenRing B) →ₗ[K] Form B E k where
  toFun a w := Ideal.Quotient.mkₐ K (faceIdeal B E) (a w.1)
  map_add' a b := by funext w; exact map_add _ _ _
  map_smul' z a := by funext w; exact (Ideal.Quotient.mkₐ K _).toLinearMap.map_smul z _

/-- Every tuple of tangential coefficients has an ambient lift. -/
theorem pullback_surjective (k : ℕ) : Function.Surjective (pullback B E k) := by
  classical
  intro a
  choose lift hlift using fun w : TangentWedge (t := t) E k =>
    Ideal.Quotient.mk_surjective (a w)
  refine ⟨fun w => if h : ∀ i, Tangent E (w i) then lift ⟨w,h⟩ else 0, ?_⟩
  funext w
  change Ideal.Quotient.mk _ (if h : ∀ i, Tangent E (w.1 i) then lift ⟨w.1,h⟩ else 0) = a w
  simpa only [dif_pos w.2] using hlift w

variable {E} {F G : Set (Fin c × Bool)}

/-- Restriction along an inclusion of face strata. -/
def restrict (h : E ⊆ F) (k : ℕ) : Form B E k →ₗ[K] Form B F k where
  toFun a w := Ideal.Quotient.factorₐ K (faceIdeal_mono B h)
    (a ⟨w.1, fun i e he => w.2 i e (h he)⟩)
  map_add' a b := by funext w; exact map_add _ _ _
  map_smul' z a := by funext w; exact (Ideal.Quotient.factorₐ K (faceIdeal_mono B h)).toLinearMap.map_smul z _

@[simp] theorem restrict_pullback (h : E ⊆ F) (a : CoordinateForm (t+c) k (OpenRing B)) :
    restrict B h k (pullback B E k a) = pullback B F k a := rfl

@[simp] theorem restrict_self (a : Form B E k) : restrict B (Set.Subset.rfl : E ⊆ E) k a = a := by
  obtain ⟨u,rfl⟩ := pullback_surjective B E k a
  rfl

theorem restrict_comp (h : E ⊆ F) (h' : F ⊆ G) (a : Form B E k) :
    restrict B h' k (restrict B h k a) = restrict B (h.trans h') k a := by
  obtain ⟨u,rfl⟩ := pullback_surjective B E k a
  rfl

/-- The partial derivative in a surviving direction preserves the localized face ideal. -/
theorem partial_mem_faceIdeal {i : Fin (t+c)} (hi : Tangent E i) {a : OpenRing B}
    (ha : a ∈ faceIdeal B E) :
    fiberDerivative (polarPolynomial B) (finSumFinEquiv.symm i) a ∈ faceIdeal B E := by
  let D := fiberDerivative (polarPolynomial B) (finSumFinEquiv.symm i)
  change D a ∈ faceIdeal B E
  induction ha using Submodule.span_induction with
  | mem a h =>
    obtain ⟨⟨j,b⟩,he,rfl⟩ := h
    have hz : D (RelativeTopDeRham.coordinate B (.inr j)) = 0 :=
      frame_tangent_coordinate B finSumFinEquiv i j (hi (j,b) he)
    cases b <;> simp [faceEquation, hz]
  | zero => simp
  | add a b _ _ ha hb => simpa only [map_add] using (faceIdeal B E).add_mem ha hb
  | smul u a ha hd =>
    rw [smul_eq_mul, D.leibniz]
    exact (faceIdeal B E).add_mem ((faceIdeal B E).smul_mem u hd)
      (by simpa [smul_eq_mul, mul_comm] using (faceIdeal B E).smul_mem (D u) ha)

/-- Partial differentiation on the quotient coordinate ring, in a tangent direction. -/
def tangentDerivative {i : Fin (t+c)} (hi : Tangent E i) : FaceRing B E →+ FaceRing B E :=
  QuotientAddGroup.map (faceIdeal B E).toAddSubgroup (faceIdeal B E).toAddSubgroup
    (fiberDerivative (polarPolynomial B) (finSumFinEquiv.symm i)).toLinearMap.toAddHom
    (fun _ h => partial_mem_faceIdeal B hi h)

@[simp] theorem partial_mk {i : Fin (t+c)} (hi : Tangent E i) (a : OpenRing B) :
    tangentDerivative B hi (Ideal.Quotient.mk _ a) =
      Ideal.Quotient.mk _ (fiberDerivative (polarPolynomial B) (finSumFinEquiv.symm i) a) := rfl

/-- Removing a member from a tangential wedge leaves a tangential wedge. -/
def omitTangent (w : TangentWedge (t := t) E (k+1)) (i : Fin (k+1)) : TangentWedge (t := t) E k :=
  ⟨omitDirection w.1 i, fun j => w.2 (i.succAbove j)⟩

variable (E)

/-- The coordinate formula for exterior differentiation on each face ring. -/
def exteriorD (a : Form B E k) : Form B E (k+1) :=
  fun w => ∑ i : Fin (k+1), (-1 : ℤ)^i.val • tangentDerivative B (w.2 i) (a (omitTangent w i))

/-- Tangential pullback commutes with the exterior differential. -/
theorem exteriorD_pullback (a : CoordinateForm (t+c) k (OpenRing B)) :
    exteriorD B E (pullback B E k a) = pullback B E (k+1) (affineD B k a) := by
  funext w
  change (∑ i : Fin (k+1), (-1 : ℤ)^i.val • Ideal.Quotient.mk (faceIdeal B E)
    (fiberDerivative (polarPolynomial B) (finSumFinEquiv.symm (w.1 i))
      (a (omitDirection w.1 i)))) = Ideal.Quotient.mk (faceIdeal B E) (∑ i : Fin (k+1), (-1 : ℤ)^i.val •
        fiberDerivative (polarPolynomial B) (finSumFinEquiv.symm (w.1 i)) (a (omitDirection w.1 i)))
  simp only [map_sum, map_zsmul]

/-- Linear differential of the stratum cochain complex. -/
def d (k : ℕ) : Form B E k →ₗ[K] Form B E (k+1) where
  toFun := exteriorD B E
  map_add' a b := by
    obtain ⟨u,rfl⟩ := pullback_surjective B E k a
    obtain ⟨v,rfl⟩ := pullback_surjective B E k b
    rw [← (pullback B E k).map_add, exteriorD_pullback, exteriorD_pullback, exteriorD_pullback, map_add, map_add]
  map_smul' z a := by
    obtain ⟨u,rfl⟩ := pullback_surjective B E k a
    rw [← (pullback B E k).map_smul, exteriorD_pullback, exteriorD_pullback, map_smul, map_smul]
    rfl

@[simp] theorem d_pullback (a : CoordinateForm (t+c) k (OpenRing B)) :
    d B E k (pullback B E k a) = pullback B E (k+1) (affineD B k a) :=
  exteriorD_pullback B E a

theorem d_squared (a : Form B E k) : d B E (k+1) (d B E k a) = 0 := by
  obtain ⟨u,rfl⟩ := pullback_surjective B E k a
  simp only [d_pullback, affineD_squared, map_zero]

variable {E}

theorem restrict_d (h : E ⊆ F) (a : Form B E k) :
    restrict B h (k+1) (d B E k a) = d B F k (restrict B h k a) := by
  obtain ⟨u,rfl⟩ := pullback_surjective B E k a
  simp only [d_pullback, restrict_pullback]

/-- The relative complex consists exactly of the forms whose pullbacks to the
two endpoints of each interval coordinate vanish. -/
theorem mem_relative_iff_facet_pullback (a : CoordinateForm (t+c) k (OpenRing B)) :
    a ∈ AffineRelativeForms B k ↔ ∀ j : Fin c, ∀ b : Bool, pullback B {(j,b)} k a = 0 := by
  have hm (j : Fin c) (b : Bool) (w : Fin k ↪o Fin (t+c)) :
      (∀ i, Tangent {(j,b)} (w i)) ↔ ∀ i, w i ≠ (finSumFinEquiv : Index t c ≃ _) (.inr j) := by
    simp [Tangent]
  have hz (j : Fin c) (b : Bool) (u : OpenRing B) :
      Ideal.Quotient.mk (faceIdeal B {(j,b)}) u = 0 ↔ faceEquation B (j,b) ∣ u := by
    rw [Ideal.Quotient.eq_zero_iff_mem, faceIdeal, Set.image_singleton, Ideal.mem_span_singleton]
  constructor
  · intro ha j b
    funext w
    apply (hz j b _).mpr
    have h := (faceFactor_dvd_iff _ _).mp (ha w.1 j ((hm j b w.1).mp w.2))
    cases b
    · exact h.1
    · exact h.2
  · intro ha w j hw
    have he (b : Bool) := (hz j b (a w)).mp
      (congrFun (ha j b) (⟨w,(hm j b w).mpr hw⟩ : TangentWedge (t := t) {(j,b)} k))
    exact (faceFactor_dvd_iff _ _).mpr ⟨he false,he true⟩

section Parameter

variable [Differential K] (E)

/-- Coefficientwise parameter connection on stratum forms. -/
def connection (k : ℕ) : PeriodSubquotient.Connection K (Form B E k) where
  deriv :=
    { toFun := fun a w => faceDerivative B E (a w)
      map_zero' := by funext w; exact map_zero _
      map_add' := fun a b => funext fun w => map_add _ _ _ }
  leibniz z a := by
    funext w
    obtain ⟨u,hu⟩ := Ideal.Quotient.mk_surjective (a w)
    change faceDerivative B E (z • a w) = z′ • a w + z • faceDerivative B E (a w)
    rw [← hu]
    let q := (Ideal.Quotient.mkₐ K (faceIdeal B E)).toLinearMap
    change faceDerivative B E (z • q u) = z′ • q u + z • faceDerivative B E (q u)
    rw [← q.map_smul]
    change q (parameterDerivative (polarPolynomial B) (z • u)) =
      z′ • q u + z • q (parameterDerivative (polarPolynomial B) u)
    rw [← q.map_smul, ← q.map_smul, ← q.map_add]
    apply congrArg q
    simp only [Algebra.smul_def, Derivation.leibniz, parameter_algebraMap, Algebra.algebraMap_self_apply]
    ring

/-- The connection on each stratum commutes with exterior differentiation. -/
theorem d_horizontal (k : ℕ) :
    (connection B E k).Horizontal (connection B E (k+1)) (d B E k) := by
  intro a
  obtain ⟨u,rfl⟩ := pullback_surjective B E k a
  let P := parameterDerivative (polarPolynomial B)
  change d B E k (pullback B E k (fun w => P (u w))) =
    (connection B E (k+1)).deriv (d B E k (pullback B E k u))
  rw [d_pullback, d_pullback]
  funext w
  apply congrArg (Ideal.Quotient.mk (faceIdeal B E))
  change (∑ i : Fin (k+1), (-1 : ℤ)^i.val • fiberDerivative _ (finSumFinEquiv.symm (w.1 i))
      (P (u (omitDirection w.1 i)))) =
    P (∑ i : Fin (k+1), (-1 : ℤ)^i.val • fiberDerivative _ (finSumFinEquiv.symm (w.1 i))
      (u (omitDirection w.1 i)))
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_zsmul, ← parameter_fiber_commute (polarPolynomial B) (finSumFinEquiv.symm (w.1 i))]

variable {E}

/-- Face inclusions preserve the parameter connection in all exterior degrees. -/
theorem restrict_horizontal (h : E ⊆ F) (k : ℕ) :
    (connection B E k).Horizontal (connection B F k) (restrict B h k) := by
  intro a
  funext w
  exact faceRestriction_horizontal B h _

end Parameter

end

end BinomialPowerSums.FaceStratumDeRham
