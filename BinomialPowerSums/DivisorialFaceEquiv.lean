import BinomialPowerSums.DivisorialFaceOrientation
import BinomialPowerSums.CrossingResidueComplex

/-! # Residue targets indexed by global intersections

Replace each coordinate-face quotient by the algebra of the corresponding
global intersection, insert the sign of the change of order, and extend
by zero on the remaining intersections. This comparison commutes with
the de Rham differential in every degree.
-/

namespace BinomialPowerSums.DivisorialLog
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite KaehlerDifferential
  CartierCrossing CrossingResidue ClosedForms UniversalExterior
open scoped Classical ExteriorAlgebra
universe u
variable {K : Type u} [Field K] {X : Scheme.{u}} {ι : Type u}
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4000
set_option maxHeartbeats 600000

/-- Exterior forms on one intersection over an ambient open. -/
abbrev stratumForms (p : X ⟶ Spec (.of K)) (D : ι → X.IdealSheafData)
    {w : ℕ} (V : Opens X) (q : ℕ) (S : Labels ι w) : Type u :=
  ⋀[stratum p (stratumIdeal D S.1) V]^q Ω[stratum p (stratumIdeal D S.1) V⁄K]

/-- The unsheafified forms indexed by all intersections. -/
abbrev strataForms (p : X ⟶ Spec (.of K)) (D : ι → X.IdealSheafData)
    (w : ℕ) (V : Opens X) (q : ℕ) :=
  (S : Labels ι w) → stratumForms p D V q S

/-- The ordinary componentwise exterior derivative on the residue target. -/
def strataFormsD (p : X ⟶ Spec (.of K)) (D : ι → X.IdealSheafData)
    (w : ℕ) (V : Opens X) (q : ℕ) :
    strataForms p D w V q →ₗ[K] strataForms p D w V (q+1) :=
  LinearMap.pi fun S =>
    (deRhamDifferential (A := K) (B := stratum p (stratumIdeal D S.1) V) q).comp (LinearMap.proj S)

private def extendZero {J : Type u} (M : J → Type u)
    [∀ j, AddCommGroup (M j)] [∀ j, Module K (M j)]
    (P : J → Prop) (h : ∀ j, ¬P j → Subsingleton (M j)) :
    ((j : Subtype P) → M j.1) ≃ₗ[K] ((j : J) → M j) := by
  refine LinearEquiv.symm {
    toFun := fun a j => a j.1
    invFun := fun b j => if hj : P j then b ⟨j, hj⟩ else 0
    left_inv := ?_
    right_inv := ?_
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  · intro a
    funext j
    by_cases hj : P j
    · exact dif_pos hj
    · exact (h j hj).elim _ _
  · intro b
    funext j
    exact dif_pos j.2

private theorem signed_pullForm_d {A B : Type u} [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
    (f : A →ₐ[K] B) (q : ℕ) (e : ℤˣ) (x : ⋀[A]^q Ω[A⁄K]) :
    e • pullForm f (q+1) (deRhamDifferential (A := K) (B := A) q x) =
      deRhamDifferential (A := K) (B := B) q (e • pullForm f q x) := by
  rw [Units.smul_def, Units.smul_def, map_zsmul]
  exact congrArg ((e : ℤ) • ·) (LinearMap.congr_fun (pullForm_d f q) x)

namespace ComponentChart
variable {p : X ⟶ Spec (.of K)} {U V : Opens X} {D : ι → X.IdealSheafData}
  (C : ComponentChart p U V D) {w q : ℕ}
local notation "t" => chartFactor C.normal C.equation
local notation "N" => components C.normal

abbrev coordinateForms (q : ℕ) (A : ActiveFace N w) : Type u :=
  ⋀[FaceRing t A.1.1]^q Ω[FaceRing t A.1.1⁄K]

theorem missing_forms (S : Labels ι w) (hS : ¬ (S.1 : Set ι) ⊆ Set.range C.component) (q : ℕ) :
    Subsingleton (stratumForms p D V q S) := by
  have := C.stratum_subsingleton S hS
  exact Module.subsingleton (stratum p (stratumIdeal D S.1) V) _

theorem strataForms_ext {x y : strataForms p D w V q}
    (h : ∀ T : Labels C.I w, x (Labels.map C.component T) = y (Labels.map C.component T)) :
    x = y := by
  funext S
  by_cases hS : (S.1 : Set ι) ⊆ Set.range C.component
  · obtain ⟨T, rfl⟩ := (Labels.mem_range_map C.component S).mpr hS
    exact h T
  · exact (C.missing_forms S hS q).elim _ _

variable [LinearOrder ι]

/-- The quotient algebra comparison on one residue, with the orientation sign. -/
def orientedForm (T : Labels C.I w) (q : ℕ) :
    C.coordinateForms q (C.activeFace T) ≃ₗ[K] stratumForms p D V q (Labels.map C.component T) :=
  let e := (formFunctor K q).mapIso (CommAlgCat.isoMk (C.activeAlgebra T))
  e.toLinearEquiv.trans (signEquiv K _ (C.orientation T))

theorem orientedForm_apply (T : Labels C.I w) (q : ℕ) (x : C.coordinateForms q (C.activeFace T)) :
    C.orientedForm T q x = C.orientation T • pullForm (C.activeAlgebra T).toAlgHom q x := rfl

/-- The signed identification with all global residue summands on the chart. -/
def faceEquiv (w q : ℕ) :
    faceForms K t N w q ≃ₗ[K] strataForms p D w V q :=
  (LinearEquiv.piCongrLeft K (C.coordinateForms (w := w) q) (C.activeEquiv w)).symm.trans <|
    (LinearEquiv.piCongrRight (fun T : Labels C.I w => C.orientedForm T q)).trans <|
    (LinearEquiv.piCongrLeft K (fun S : C.visible w => stratumForms p D V q S.1)
      (C.visibleEquiv w)).trans <|
      extendZero (K := K) (fun S : Labels ι w => stratumForms p D V q S)
        (fun S => (S.1 : Set ι) ⊆ Set.range C.component) (fun S hS => C.missing_forms S hS q)

theorem faceEquiv_apply (T : Labels C.I w) (x : faceForms K t N w q) :
    C.faceEquiv w q x (Labels.map C.component T) =
      C.orientation T • pullForm (C.activeAlgebra T).toAlgHom q (x (C.activeFace T)) := by
  let M := fun S : C.visible w => stratumForms p D V q S.1
  let z := fun T : Labels C.I w => C.orientedForm T q (x (C.activeFace T))
  let y := LinearEquiv.piCongrLeft K M (C.visibleEquiv w) z
  let S := (C.visibleEquiv w T).1
  change (if h : (S.1 : Set ι) ⊆ Set.range C.component then y ⟨S, h⟩ else 0) = z T
  rw [dif_pos (C.visibleEquiv w T).2]
  exact Equiv.piCongrLeft_apply_apply M (C.visibleEquiv w) z T

theorem faceEquiv_single (T : Labels C.I w) (x : C.coordinateForms q (C.activeFace T)) :
    C.faceEquiv w q (Pi.single (M := C.coordinateForms q) (C.activeFace T) x) =
      Pi.single (M := fun S : Labels ι w => stratumForms p D V q S) (Labels.map C.component T)
        (C.orientation T • pullForm (C.activeAlgebra T).toAlgHom q x) := by
  apply C.strataForms_ext
  intro S
  let f := Pi.single (M := C.coordinateForms q) (C.activeFace T) x
  let g := Pi.single (M := fun S : Labels ι w => stratumForms p D V q S)
    (Labels.map C.component T) (C.orientedForm T q x)
  refine (C.faceEquiv_apply S f).trans ?_
  change C.orientedForm S q (f (C.activeFace S)) = g (Labels.map C.component S)
  by_cases h : S = T
  · subst S
    exact (congrArg (C.orientedForm T q) (Pi.single_eq_same _ _)).trans
      (Pi.single_eq_same _ _).symm
  · have h₁ : C.activeFace S ≠ C.activeFace T := (C.activeEquiv w).injective.ne h
    have h₂ := (Labels.map_injective C.component).ne h
    have ha : f (C.activeFace S) = 0 := Pi.single_eq_of_ne h₁ _
    have hb : g (Labels.map C.component S) = 0 := Pi.single_eq_of_ne h₂ _
    exact (congrArg (C.orientedForm S q) ha).trans ((map_zero _).trans hb.symm)

/-- The comparison preserves the componentwise exterior differential. -/
theorem faceEquiv_d (w q : ℕ) (x : faceForms K t N w q) :
    C.faceEquiv w (q+1) (faceDifferential K t N w q x) =
      strataFormsD p D w V q (C.faceEquiv w q x) := by
  apply C.strataForms_ext
  intro T
  refine (C.faceEquiv_apply T (faceDifferential K t N w q x)).trans ?_
  refine (signed_pullForm_d (C.activeAlgebra T).toAlgHom q (C.orientation T)
    (x (C.activeFace T))).trans ?_
  exact congrArg (deRhamDifferential (A := K) (B := stratum p (C.intersection T.1) V) q)
    (C.faceEquiv_apply T x).symm

end ComponentChart
end
end BinomialPowerSums.DivisorialLog
