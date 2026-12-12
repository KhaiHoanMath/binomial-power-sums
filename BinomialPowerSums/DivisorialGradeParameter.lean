import BinomialPowerSums.DivisorialAffineGrade
import BinomialPowerSums.DivisorialComponentTransition
import BinomialPowerSums.DivisorialKatzOda
import BinomialPowerSums.DeRhamProjectionOnSchemes
import Mathlib.Algebra.Module.LinearMap.Rat

/-! # Parameter maps on sections of the weight quotient

On an affine intersection we can lift a presheaf weight class to an
ordinary differential form on the puncture. Any additive operator
respecting both weights induces an operator on the quotient. Insertion
of dz and projection from absolute to relative forms satisfy this condition.
-/

namespace BinomialPowerSums.DivisorialLog
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open SchemeForms UniversalExterior ClosedForms ParameterCotangent
open scoped ExteriorAlgebra
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 5000
set_option maxHeartbeats 700000

section
variable {k k' : Type} [Field k] [Field k'] {X : Scheme.{0}}
    (p : X ⟶ Spec (.of k)) (p' : X ⟶ Spec (.of k')) (U V : Opens X) (h : IsAffineOpen (V ⊓ U))
    (n m : ℕ) (F : (⋀[puncture p U V]^n Ω[puncture p U V⁄k]) →+
      (⋀[puncture p' U V]^m Ω[puncture p' U V⁄k']))
    (hf : ∀ w, ∀ x ∈ ringWeight (toPuncturedRing p U (op V)) n w,
      F x ∈ ringWeight (toPuncturedRing p' U (op V)) m w)

private def onWeight (w : ℕ) : weightTerm p U w n (op V) →+ weightTerm p' U w m (op V) :=
  (weightTermEquiv p' U V h w m).toLinearMap.toAddMonoidHom.comp <|
    (show ringWeight (toPuncturedRing p U (op V)) n w →+
      ringWeight (toPuncturedRing p' U (op V)) m w from
      { toFun := fun x => ⟨F x.1, hf w x.1 x.2⟩
        map_zero' := Subtype.ext F.map_zero
        map_add' := fun x y => Subtype.ext (F.map_add x.1 y.1) }).comp
      (weightTermEquiv p U V h w n).symm.toLinearMap.toAddMonoidHom

private theorem onWeight_apply (w : ℕ) (x) :
    onWeight p p' U V h n m F hf w (weightTermEquiv p U V h w n x) =
      weightTermEquiv p' U V h w m ⟨F x.1, hf w x.1 x.2⟩ := by
  simp only [onWeight, AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe,
    LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  rfl

private theorem onWeight_lower (w : ℕ) (x : weightTerm p U (w+1) n (op V))
    (hx : x ∈ lowerTerm p U w n (op V)) :
    onWeight p p' U V h n m F hf (w+1) x ∈ lowerTerm p' U w m (op V) := by
  obtain ⟨z,hz⟩ := (weightTermEquiv p U V h w n).surjective ⟨x.1,hx⟩
  let z' : ringWeight (toPuncturedRing p U (op V)) n (w+1) :=
    ⟨z.1, ringWeight_mono _ n (Nat.le_succ w) z.2⟩
  have he : weightTermEquiv p U V h (w+1) n z' = x := Subtype.ext
    (congrArg (fun y : weightTerm p U w n (op V) => y.val) hz)
  rw [← he, onWeight_apply]
  exact (weightTermEquiv p' U V h w m ⟨F z.1, hf w z.1 z.2⟩).2

/-- Descent through the pole-weight subquotient. -/
def gradeAdditive (w : ℕ) : gradeTerm p U w n (op V) →+ gradeTerm p' U w m (op V) :=
  QuotientAddGroup.lift (lowerTerm p U w n (op V)).toAddSubgroup
    ((projectGrade p' U w m (op V)).toAddMonoidHom.comp (onWeight p p' U V h n m F hf (w+1)))
    (fun x hx => (Submodule.Quotient.mk_eq_zero _).mpr (onWeight_lower p p' U V h n m F hf w x hx))

theorem gradeAdditive_apply (w : ℕ) (x) :
    gradeAdditive p p' U V h n m F hf w
      (projectGrade p U w n (op V) (weightTermEquiv p U V h (w+1) n x)) =
    projectGrade p' U w m (op V)
      (weightTermEquiv p' U V h (w+1) m ⟨F x.1, hf (w+1) x.1 x.2⟩) :=
  congrArg (projectGrade p' U w m (op V)) (onWeight_apply p p' U V h n m F hf (w+1) x)

end

local notation "K" => RatFunc ℚ
variable {X : Scheme.{0}} (p : X ⟶ Spec (.of K)) (U V : Opens X) (h : IsAffineOpen (V ⊓ U))
    (w n : ℕ)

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

/-- Relative graded sections, viewed as a vector space over ℚ. -/
abbrev relativeGradeTerm :=
  (ModuleCat.restrictScalars.{0} (algebraMap ℚ K)).obj (ModuleCat.of K (gradeTerm p U w n (op V)))

/-- Projection from absolute to relative forms on a weight quotient. -/
def gradeProject :
    gradeTerm (absoluteStructure p ℚ) U w n (op V) →ₗ[ℚ] relativeGradeTerm p U V w n :=
  AddMonoidHom.toRatLinearMap (gradeAdditive (absoluteStructure p ℚ) p U V h n n
    (ParameterCotangent.projection (S:=puncture p U V) n).toAddMonoidHom
    (fun k _ hx => projection_ringWeight (toPuncturedRing p U (op V)) n k hx) w)

theorem gradeProject_apply (x : ringWeight (toPuncturedRing (absoluteStructure p ℚ) U (op V)) n (w+1)) :
    gradeProject p U V h w n
      (projectGrade (absoluteStructure p ℚ) U w n (op V)
        (weightTermEquiv (absoluteStructure p ℚ) U V h (w+1) n x)) =
    projectGrade p U w n (op V)
      (weightTermEquiv p U V h (w+1) n
        ⟨ParameterCotangent.projection (S:=puncture p U V) n x.1,
          projection_ringWeight (toPuncturedRing p U (op V)) n (w+1) x.2⟩) :=
  gradeAdditive_apply (absoluteStructure p ℚ) p U V h n n
    (ParameterCotangent.projection (S:=puncture p U V) n).toAddMonoidHom
    (fun k _ hx => projection_ringWeight (toPuncturedRing p U (op V)) n k hx) w x

/-- Left wedge with the parameter differential on a weight quotient. -/
def gradeInsert :
    relativeGradeTerm p U V w n →ₗ[ℚ] gradeTerm (absoluteStructure p ℚ) U w (n+1) (op V) :=
  AddMonoidHom.toRatLinearMap (gradeAdditive p (absoluteStructure p ℚ) U V h n (n+1)
    (canonicalWedgeDz (A:=puncture p U V) n).toAddMonoidHom
    (fun k _ hx => canonicalWedgeDz_ringWeight (toPuncturedRing p U (op V)) n k hx) w)

theorem gradeInsert_apply (x : ringWeight (toPuncturedRing p U (op V)) n (w+1)) :
    gradeInsert p U V h w n (projectGrade p U w n (op V)
        (weightTermEquiv p U V h (w+1) n x)) =
    projectGrade (absoluteStructure p ℚ) U w (n+1) (op V)
      (weightTermEquiv (absoluteStructure p ℚ) U V h (w+1) (n+1)
        ⟨canonicalWedgeDz (A:=puncture p U V) n x.1,
          canonicalWedgeDz_ringWeight (toPuncturedRing p U (op V)) n (w+1) x.2⟩) :=
  gradeAdditive_apply p (absoluteStructure p ℚ) U V h n (n+1)
    (canonicalWedgeDz (A:=puncture p U V) n).toAddMonoidHom
    (fun k _ hx => canonicalWedgeDz_ringWeight (toPuncturedRing p U (op V)) n k hx) w x

end
end BinomialPowerSums.DivisorialLog
