import BinomialPowerSums.DivisorialGraded
import BinomialPowerSums.DivisorialAffineForms
import BinomialPowerSums.DivisorialChartLattice
import BinomialPowerSums.UniversalLogGradeComplex

/-! # The presheaf weight quotient on affine charts

The unit into the sheaf of punctured forms identifies the weighted modules
computed in the section ring with the actual terms of the presheaf filtration.
On the successive quotients this gives a cochain isomorphism, induced in
each degree by the same map on representatives.
-/

namespace BinomialPowerSums.DivisorialLog
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite LogBoundary
noncomputable section
universe u
variable {K : Type u} [Field K] {X : Scheme.{u}} (p : X ⟶ Spec (.of K)) (U V : Opens X)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 5000
set_option maxHeartbeats 240000

private abbrev R := SchemeForms.regularAlgebras p
private abbrev localRing := (R p).obj (op V)
private abbrev punctureRing := (R p).obj (puncturedOpen U (op V))

variable (h : IsAffineOpen (V ⊓ U))

/-- The image of each ring weight is the corresponding presheaf term. -/
def weightTermEquiv (w n : ℕ) :
    ringWeight (toPuncturedRing p U (op V)) n w ≃ₗ[K] weightTerm p U w n (op V) := by
  have := isIso_puncturedUnit p U (op V) h n
  let i := (ConcreteCategory.bijective_of_isIso (puncturedUnit p U n (op V))).1
  exact ((ringWeight (toPuncturedRing p U (op V)) n w).equivMapOfInjective (puncturedUnit p U n (op V)).hom i).trans
    (LinearEquiv.ofEq _ _ (weightTerm_eq_image p U w n (op V)).symm)

@[simp] theorem weightTermEquiv_val (w n : ℕ) (x) :
    (weightTermEquiv p U V h w n x).1 = puncturedUnit p U n (op V) x.1 := rfl

section Equations
variable {I : Type u} [Algebra (localRing p V) (punctureRing p U V)] [IsScalarTower K (localRing p V) (punctureRing p U V)] (v : I → (punctureRing p U V)ˣ)
  (hv : ∀ n w, ringWeight (toPuncturedRing p U (op V)) n w = weightSpace (K:=K) (A := localRing p V) v n w)

/-- The isomorphism from weighted forms for a chosen list of boundary units,
provided this list computes the intrinsic weights. -/
def chartWeightEquiv (w n : ℕ) :
    weightSpace (K:=K) (A := localRing p V) v n w ≃ₗ[K] weightTerm p U w n (op V) :=
  (LinearEquiv.ofEq (weightSpace (K:=K) (A := localRing p V) v n w)
    (ringWeight (toPuncturedRing p U (op V)) n w) (hv n w).symm).trans (weightTermEquiv p U V h w n)

@[simp] theorem chartWeightEquiv_val (w n : ℕ) (x) :
    (chartWeightEquiv p U V h v hv w n x).1 = puncturedUnit p U n (op V) x.1 := by
  rw [chartWeightEquiv, LinearEquiv.trans_apply, weightTermEquiv_val, LinearEquiv.coe_ofEq_apply]

theorem chartWeightEquiv_d (w n : ℕ) (x) :
    (weightDifferential p U w n).app (op V) (chartWeightEquiv p U V h v hv w n x) =
      chartWeightEquiv p U V h v hv w (n+1) (universalWeightD (A := localRing p V) v n w x) := by
  apply Subtype.ext
  change (onComplementD p U n).app (op V) (chartWeightEquiv p U V h v hv w n x).1 =
    (chartWeightEquiv p U V h v hv w (n+1) _).1
  rw [chartWeightEquiv_val, chartWeightEquiv_val]
  exact congrArg (fun f : (UniversalExterior.formPresheaf (R p) n).obj
    (puncturedOpen U (op V)) ⟶ _ => f x.1) (puncturedUnit_d p U (op V) n)

private theorem chartWeightEquiv_lower (w n : ℕ) :
    (lowerWeight (K:=K) (A := localRing p V) v n w).map (chartWeightEquiv p U V h v hv (w+1) n).toLinearMap =
      lowerTerm p U w n (op V) := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    have hh := (chartWeightEquiv p U V h v hv w n ⟨x.1,hx⟩).2
    change (chartWeightEquiv p U V h v hv (w+1) n x).1 ∈ weightTerm p U w n (op V)
    rw [chartWeightEquiv_val]
    rw [chartWeightEquiv_val] at hh
    exact hh
  · intro hy
    obtain ⟨x,hx⟩ := (chartWeightEquiv p U V h v hv (w+1) n).surjective y
    subst y
    obtain ⟨z,hz⟩ := (chartWeightEquiv p U V h v hv w n).surjective ⟨_,hy⟩
    refine ⟨x, ?_, rfl⟩
    have := isIso_puncturedUnit p U (op V) h n
    have hz' : (chartWeightEquiv p U V h v hv w n z).1 =
        (chartWeightEquiv p U V h v hv (w+1) n x).1 :=
      congrArg (fun a : weightTerm p U w n (op V) => a.1) hz
    rw [chartWeightEquiv_val, chartWeightEquiv_val] at hz'
    have he : z.1 = x.1 :=
      (ConcreteCategory.bijective_of_isIso (puncturedUnit p U n (op V))).1 hz'
    change x.1 ∈ weightSpace (K:=K) (A := localRing p V) v n w
    rw [← he]
    exact z.2

/-- The induced equivalence on the weight w+1 quotient by weight w. -/
def gradeEquiv (w n : ℕ) :
    weightGraded (K:=K) (A := localRing p V) v n w ≃ₗ[K] gradeTerm p U w n (op V) :=
  Submodule.Quotient.equiv _ _ (chartWeightEquiv p U V h v hv (w+1) n)
    (chartWeightEquiv_lower p U V h v hv w n)

theorem gradeEquiv_projection (w n : ℕ) (x) :
    gradeEquiv p U V h v hv w n (gradeProjection (A := localRing p V) v n w x) =
      projectGrade p U w n (op V) (chartWeightEquiv p U V h v hv (w+1) n x) := rfl

theorem gradeEquiv_d (w n : ℕ) (x) :
    (gradeDifferential p U w n).app (op V) (gradeEquiv p U V h v hv w n x) =
      gradeEquiv p U V h v hv w (n+1) (universalGradeD (A := localRing p V) v n w x) := by
  obtain ⟨x⟩ := x
  exact congrArg (projectGrade p U w (n+1) (op V)) (chartWeightEquiv_d p U V h v hv (w+1) n x)

/-- The quotient on the affine intersection agrees with the ring complex,
including its differential in every degree. -/
def gradeComplexIso (w : ℕ) :
    universalGradeComplex (K:=K) (A := localRing p V) v w ≅
      (((evaluation (Opens X)ᵒᵖ (ModuleCat.{u} K)).obj (op V)).mapHomologicalComplex
        (ComplexShape.up ℕ)).obj (gradeComplex p U w) := by
  refine HomologicalComplex.Hom.isoOfComponents
    (fun n => (gradeEquiv p U V h v hv w n).toModuleIso) ?_
  rintro n j rfl
  rw [universalGradeComplex_d, Functor.mapHomologicalComplex_obj_d, gradeComplex_d]
  exact ModuleCat.hom_ext (LinearMap.ext (gradeEquiv_d p U V h v hv w n))

end Equations

end
end BinomialPowerSums.DivisorialLog
