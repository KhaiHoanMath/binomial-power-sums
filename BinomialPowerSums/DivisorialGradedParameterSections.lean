import BinomialPowerSums.DivisorialGradedParameter
import BinomialPowerSums.DivisorialGradeParameter

/-! # Computing parameter maps on logarithmic sections

The natural maps from the weighted ring lattice to the sheaf commute
with projection and insertion. The structure change on absolute forms
is essential since the two constructions of the ℚ-algebra on the ring
of sections need not be definitionally equal.
-/

namespace BinomialPowerSums.DivisorialLog.RingComplex
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open UniversalExterior SchemeForms ClosedForms ParameterCotangent
open scoped ExteriorAlgebra
noncomputable section
local notation "K" => RatFunc ℚ
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 5000
set_option maxHeartbeats 700000

section
variable (A : CommAlgCat.{0} K) [a : Algebra ℚ A] [IsScalarTower ℚ K A]

private theorem change_projection (i : CommAlgCat.of ℚ A ⟶ (lowerAlgebras ℚ K).obj A)
    (hi : ∀ x : A, i x = x) (n : ℕ) (x : ⋀[A]^n Ω[A⁄ℚ]) :
    (baseProjectionNat (k:=ℚ) n).app A ((formFunctor ℚ n).map i x) =
      ParameterCotangent.projection (S:=A) n x := by
  have ha : a = ((lowerAlgebras ℚ K).obj A).algebra :=
    Algebra.algebra_ext _ _ (fun c => RingHom.congr_fun
      (Subsingleton.elim (@algebraMap ℚ A _ _ a) (@algebraMap ℚ A _ _ ((lowerAlgebras ℚ K).obj A).algebra)) c)
  subst a
  have hi' : i = 𝟙 ((lowerAlgebras ℚ K).obj A) := by ext t; exact hi t
  erw [hi', (formFunctor ℚ n).map_id]
  rfl

private theorem change_insertion (i : (lowerAlgebras ℚ K).obj A ⟶ CommAlgCat.of ℚ A)
    (hi : ∀ x : A, i x = x) (n : ℕ) (x : ⋀[A]^n Ω[A⁄K]) :
    (formFunctor ℚ (n+1)).map i ((wedgeDzNat n).app A x) =
      canonicalWedgeDz (A:=A) n x := by
  have ha : a = ((lowerAlgebras ℚ K).obj A).algebra :=
    Algebra.algebra_ext _ _ (fun c => RingHom.congr_fun
      (Subsingleton.elim (@algebraMap ℚ A _ _ a) (@algebraMap ℚ A _ _ ((lowerAlgebras ℚ K).obj A).algebra)) c)
  subst a
  have hi' : i = 𝟙 ((lowerAlgebras ℚ K).obj A) := by ext t; exact hi t
  erw [hi', (formFunctor ℚ (n+1)).map_id]
  rfl

end

variable {X : Scheme.{0}} (p : X ⟶ Spec (.of K)) (U : Opens X)
    (h : ∀ x : X, ∃ V : Opens X, x ∈ V ∧ Nonempty (Adapted p U V))
    (h₀ : ∀ x : X, ∃ V : Opens X, x ∈ V ∧ Nonempty (Adapted (absoluteStructure p ℚ) U V))
    (V : Opens X) (hV : IsAffineOpen (V ⊓ U)) (w n : ℕ)

private abbrev R := regularAlgebras p
private abbrev A := absoluteStructure p ℚ
private abbrev J (X : Scheme.{0}) := Opens.grothendieckTopology (TopCat.of X)
private abbrev e := structureAlgebrasBaseIso (k:=ℚ) p

/-- Canonical realization of a presheaf filtered term as a sheaf section. -/
abbrev weightUnit {k : Type} [Field k] (g : X ⟶ Spec (.of k)) (U V : Opens X) (w n : ℕ) :=
  (toSheafify (J X) (weightPresheaf g U w n)).app (op V)

/-- Canonical realization of a presheaf quotient as a section of the associated graded. -/
abbrev gradeUnit {k : Type} [Field k] (g : X ⟶ Spec (.of k)) (U V : Opens X) (w n : ℕ) :=
  (toSheafify (J X) (gradePresheaf g U w n)).app (op V)

private abbrev unitA (x : (absP (R p) U (some w) n).obj (op V)) :=
  (toSheafify (J X) (absP (R p) U (some w) n)).app (op V) x
private abbrev unitR (x : (relP (R p) U (some w) n).obj (op V)) :=
  (toSheafify (J X) (relP (R p) U (some w) n)).app (op V) x

private theorem absolute_cmp (x : (absP (R p) U (some w) n).obj (op V)) :
    ((absoluteWeightIso p U h₀ w).hom.f n).hom.app (op V) (unitA p U V w n x) =
    weightUnit (A p) U V w n (weightTermEquiv (A p) U V hV w n
      ((pullP (e p).inv U (some w) n).app (op V) x)) := by
  let f := pullP (e p).inv U (some w) n ≫ comparison (A p) U (some w) n
  have hh := toSheafify_naturality (J X) f
  unfold f at hh
  rw [sheafifyMap_comp] at hh
  exact CategoryTheory.congr_fun (NatTrans.congr_app hh.symm (op V)) x

private theorem relative_cmp (x : (relP (R p) U (some w) n).obj (op V)) :
    ((relativeWeightIso p U h w).hom.f n).hom.app (op V) (unitR p U V w n x) =
    weightUnit p U V w n (weightTermEquiv p U V hV w n x) := by
  have hs : toSheafify (J X) (relP (R p) U (some w) n) ≫
      ((relativeIso (R p) U (some w)).hom.f n).hom =
    Functor.whiskerRight (toSheafify (J X) (presheaf (R p) U (some w) n)) res :=
    sheafComposeNatTrans_fac (J X) res (sheafificationAdjunction (J X) (ModuleCat K))
      (sheafificationAdjunction (J X) (ModuleCat ℚ)) _
  have hc := CategoryTheory.congr_fun (NatTrans.congr_app hs (op V)) x
  let f := comparison p U (some w) n
  refine (congrArg (fun y => (sheafifyMap (J X) f).app (op V) y) hc).trans ?_
  exact CategoryTheory.congr_fun (NatTrans.congr_app
    (toSheafify_naturality (J X) f).symm (op V)) x

private instance (priority := 1200) lowerAmbient : Algebra ℚ (ambient p V) :=
  inferInstanceAs (Algebra ℚ (ambient (absoluteStructure p ℚ) V))
private instance (priority := 1200) lowerPuncture : Algebra ℚ (puncture p U V) :=
  inferInstanceAs (Algebra ℚ (puncture (absoluteStructure p ℚ) U V))
private theorem towerRat (A : Type) [CommRing A] [Algebra ℚ A] [Algebra K A] :
    IsScalarTower ℚ K A := by
  constructor
  intro q r a
  rw [RatFunc.smul_eq_C_mul]
  simp only [Algebra.smul_def, map_mul, mul_assoc]
  have h : (algebraMap K A).comp RatFunc.C = algebraMap ℚ A := Subsingleton.elim _ _
  rw [show algebraMap K A (RatFunc.C q) = algebraMap ℚ A q from RingHom.congr_fun h q]

private instance towerAmbient : IsScalarTower ℚ K (ambient p V) :=
  towerRat _
private instance towerPuncture : IsScalarTower ℚ K (puncture p U V) :=
  towerRat _


/-- Project a representative using the actual absolute structure. -/
def projectRep (x : ringWeight (toPuncturedRing (A p) U (op V)) n w) :
    ringWeight (toPuncturedRing p U (op V)) n w :=
  ⟨ParameterCotangent.projection (S:=puncture p U V) n x.1,
    projection_ringWeight (toPuncturedRing p U (op V)) n w x.2⟩

/-- Insert dz on a representative using the actual absolute structure. -/
def insertRep (x : ringWeight (toPuncturedRing p U (op V)) n w) :
    ringWeight (toPuncturedRing (A p) U (op V)) (n+1) w :=
  ⟨canonicalWedgeDz (A:=puncture p U V) n x.1,
    canonicalWedgeDz_ringWeight (toPuncturedRing p U (op V)) n w x.2⟩

private theorem projectRep_eq (x : ringWeight (toPuncturedRing (A p) U (op V)) n w) :
    (projP (R p) U (some w) n).app (op V)
      ((pullP (e p).hom U (some w) n).app (op V) x) = projectRep p U V w n x := by
  apply rel_ext (R p) U (some w) n (op V)
  exact change_projection (puncture p U V) ((e p).hom.app (puncturedOpen U (op V)))
    (fun _ => rfl) n x.val

private theorem insertRep_eq (x : ringWeight (toPuncturedRing p U (op V)) n w) :
    (pullP (e p).inv U (some w) (n+1)).app (op V)
      ((dzP (R p) U (some w) n).app (op V) x) = insertRep p U V w n x := by
  apply Subtype.ext
  exact change_insertion (puncture p U V) ((e p).inv.app (puncturedOpen U (op V)))
    (fun _ => rfl) n x.val

private theorem absolute_cmp_inv (x : ringWeight (toPuncturedRing (A p) U (op V)) n w) :
    ((absoluteWeightIso p U h₀ w).inv.f n).hom.app (op V)
        (weightUnit (A p) U V w n (weightTermEquiv (A p) U V hV w n x)) =
      unitA p U V w n ((pullP (e p).hom U (some w) n).app (op V) x) := by
  let y := (pullP (e p).hom U (some w) n).app (op V) x
  let a := absoluteWeightIso p U h₀ w
  have h₁ : (pullP (e p).inv U (some w) n).app (op V) y = x :=
    congrArg (fun m : complex (regularAlgebras (A p)) U (some w) ⟶
        complex (regularAlgebras (A p)) U (some w) => (m.f n).app (op V) x)
      (pullIso U (some w) (e p)).hom_inv_id
  have hh := absolute_cmp p U h₀ V hV w n y
  rw [h₁] at hh
  rw [← hh]
  exact congrArg (fun m : absolute (R p) U (some w) ⟶ absolute (R p) U (some w) =>
    (m.f n).hom.app (op V) (unitA p U V w n y)) a.hom_inv_id

private theorem relative_cmp_inv (x : ringWeight (toPuncturedRing p U (op V)) n w) :
    ((relativeWeightIso p U h w).inv.f n).hom.app (op V)
        (weightUnit p U V w n (weightTermEquiv p U V hV w n x)) = unitR p U V w n x := by
  rw [← relative_cmp p U h V hV w n x]
  exact congrArg (fun m : relative (R p) U (some w) ⟶ relative (R p) U (some w) =>
    (m.f n).hom.app (op V) (unitR p U V w n x)) (relativeWeightIso p U h w).hom_inv_id

/-- Projection on an affine representative of the weighted sheaf. -/
theorem weightProject_unit (x : ringWeight (toPuncturedRing (A p) U (op V)) n w) :
    ((weightProject p U h h₀ w).f n).hom.app (op V)
        (weightUnit (A p) U V w n (weightTermEquiv (A p) U V hV w n x)) =
      weightUnit p U V w n (weightTermEquiv p U V hV w n (projectRep p U V w n x)) := by
  let y := (pullP (e p).hom U (some w) n).app (op V) x
  let f := projP (R p) U (some w) n
  let g := ((relativeWeightIso p U h w).hom.f n).hom.app (op V)
  change g ((sheafifyMap (J X) f).app (op V)
    (((absoluteWeightIso p U h₀ w).inv.f n).hom.app (op V) _)) = _
  rw [absolute_cmp_inv]
  have he : (sheafifyMap (J X) f).app (op V) (unitA p U V w n y) =
      unitR p U V w n (f.app (op V) y) :=
    CategoryTheory.congr_fun (NatTrans.congr_app (toSheafify_naturality (J X) f).symm (op V)) y
  refine (congrArg g he).trans ?_
  rw [show f.app (op V) y = projectRep p U V w n x from projectRep_eq p U V w n x]
  exact relative_cmp p U h V hV w n _

/-- Left insertion on an affine representative of the weighted sheaf. -/
theorem weightInsert_unit (x : ringWeight (toPuncturedRing p U (op V)) n w) :
    ((weightInsert p U h h₀ w).f (n+1)).hom.app (op V)
        (weightUnit p U V w n (weightTermEquiv p U V hV w n x)) =
      weightUnit (A p) U V w (n+1)
        (weightTermEquiv (A p) U V hV w (n+1) (insertRep p U V w n x)) := by
  let f := dzP (R p) U (some w) n
  let g := ((absoluteWeightIso p U h₀ w).hom.f (n+1)).hom.app (op V)
  change g ((sheafifyMap (J X) f).app (op V)
    (((relativeWeightIso p U h w).inv.f n).hom.app (op V) _)) = _
  rw [relative_cmp_inv]
  have he : (sheafifyMap (J X) f).app (op V) (unitR p U V w n x) =
      unitA p U V w (n+1) (f.app (op V) x) :=
    CategoryTheory.congr_fun (NatTrans.congr_app (toSheafify_naturality (J X) f).symm (op V)) x
  refine (congrArg g he).trans ?_
  rw [← insertRep_eq]
  exact absolute_cmp p U h₀ V hV w (n+1) _

/-! ## Affine representatives in the associated graded -/

theorem gradeMap_unit {k : Type} [Field k] (g : X ⟶ Spec (.of k)) (U V : Opens X) (w n : ℕ)
    (x : weightTerm g U (w+1) n (op V)) :
    ((gradeSequence g U w).g.f n).hom.app (op V) (weightUnit g U V (w+1) n x) =
      gradeUnit g U V w n (projectGrade g U w n (op V) x) :=
  CategoryTheory.congr_fun (NatTrans.congr_app
    (toSheafify_naturality (Opens.grothendieckTopology (TopCat.of X))
      (DivisorialLog.projection g U w n)).symm (op V)) x

private abbrev Q (X : Scheme.{0}) := restrictQ (TopCat.of X)

/-- On each affine cut, the sheaf map is projection of graded representatives. -/
theorem gradedProject_unit (x : gradeTerm (A p) U w n (op V)) :
    ((gradedProject p U h h₀ w).f n).hom.app (op V) (gradeUnit (A p) U V w n x) =
      gradeUnit p U V w n (gradeProject p U V hV w n x) := by
  obtain ⟨x,hx⟩ := (lowerTerm (A p) U w n (op V)).mkQ_surjective x
  obtain ⟨a,ha⟩ := (weightTermEquiv (A p) U V hV (w+1) n).surjective x
  subst x
  rw [← hx]
  change ((gradedProject p U h h₀ w).f n).hom.app (op V)
      (gradeUnit (A p) U V w n (projectGrade (A p) U w n (op V)
        (weightTermEquiv (A p) U V hV (w+1) n a))) =
    gradeUnit p U V w n (gradeProject p U V hV w n
      (projectGrade (A p) U w n (op V) (weightTermEquiv (A p) U V hV (w+1) n a)))
  rw [gradeProject_apply, ← gradeMap_unit, ← gradeMap_unit]
  let z := weightUnit (A p) U V (w+1) n (weightTermEquiv (A p) U V hV (w+1) n a)
  have hh := congrArg (fun m : weightComplex (A p) U (w+1) ⟶
      (Q X).obj (gradedSheafComplex p U w) => (m.f n).hom.app (op V) z)
      (gradedProject_fac p U h h₀ w)
  exact hh.trans (congrArg (((gradeSequence p U w).g.f n).hom.app (op V))
    (weightProject_unit p U h h₀ V hV (w+1) n a))

/-- The sheaf insertion in degree n+1 is left wedge with dz on the
representative in degree n. -/
theorem gradedInsert_unit (x : gradeTerm p U w n (op V)) :
    ((gradedInsert p U h h₀ w).f (n+1)).hom.app (op V) (gradeUnit p U V w n x) =
      gradeUnit (A p) U V w (n+1) (gradeInsert p U V hV w n x) := by
  obtain ⟨x,hx⟩ := (lowerTerm p U w n (op V)).mkQ_surjective x
  obtain ⟨a,ha⟩ := (weightTermEquiv p U V hV (w+1) n).surjective x
  subst x
  rw [← hx]
  change ((gradedInsert p U h h₀ w).f (n+1)).hom.app (op V)
      (gradeUnit p U V w n (projectGrade p U w n (op V)
        (weightTermEquiv p U V hV (w+1) n a))) =
    gradeUnit (A p) U V w (n+1) (gradeInsert p U V hV w n
      (projectGrade p U w n (op V) (weightTermEquiv p U V hV (w+1) n a)))
  rw [gradeInsert_apply, ← gradeMap_unit, ← gradeMap_unit]
  let z := weightUnit p U V (w+1) n (weightTermEquiv p U V hV (w+1) n a)
  have hh := congrArg (fun m : degreeDelay ((Q X).obj (weightComplex p U (w+1))) ⟶
      gradedSheafComplex (A p) U w => (m.f (n+1)).hom.app (op V) z)
      (gradedInsert_fac p U h h₀ w)
  exact hh.trans (congrArg (((gradeSequence (A p) U w).g.f (n+1)).hom.app (op V))
    (weightInsert_unit p U h h₀ V hV (w+1) n a))

end
end BinomialPowerSums.DivisorialLog.RingComplex
