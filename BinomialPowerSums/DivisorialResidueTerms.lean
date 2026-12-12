import BinomialPowerSums.DivisorialResidueGluing
import BinomialPowerSums.IteratedDegreeDelayTerms

/-! # Computing the components of the global residue isomorphism

On any component chart the sheafification unit for the presheaf quotient
is bijective in every degree at or above its weight. The identifications
in the delayed complex recover precisely the affine residue on these
sections. -/

namespace BinomialPowerSums.DivisorialLog
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite ClosedForms UniversalExterior
universe u
variable {K : Type u} [Field K] {X : Scheme.{u}} {ι : Type u} [LinearOrder ι]
    (p : X ⟶ Spec (.of K)) (U : Opens X) (D : ι → X.IdealSheafData)
    (h : ∀ x : X, ∃ V : Opens X, x ∈ V ∧ Nonempty (ComponentChart p U V D))
    (w : ℕ) {V : X.Opens} (C : ComponentChart p U V D) (q : ℕ)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 5000
set_option maxHeartbeats 650000

include C D h in
/-- Every graded section on an adapted open comes from a unique presheaf
class. This also applies to the absolute structure map. -/
theorem gradeUnit_bijective :
    Function.Bijective ((toSheafify (Opens.grothendieckTopology (TopCat.of X))
      (gradePresheaf p U w (w+1+q))).app (op V)) := by
  let e := ((sheafToPresheaf _ _).mapIso (globalResidueTermIso p U D h w q)).app (op V)
  constructor
  · intro x y hxy
    apply (C.strataResidue w q).injective
    exact ((globalResidueTermIso_at p U D h w C q x).symm.trans
      (congrArg (fun z => e.hom z) hxy)).trans (globalResidueTermIso_at p U D h w C q y)
  · intro y
    obtain ⟨x,hx⟩ := (C.strataResidue w q).surjective (e.hom y)
    exact ⟨x, e.toLinearEquiv.injective ((globalResidueTermIso_at p U D h w C q x).trans hx)⟩

/-- On the surviving components the complex isomorphism is the sheaf
isomorphism used to construct it. -/
@[reassoc]
theorem globalResidueIso_hom_f :
    (globalResidueIso p U D h w).hom.f (w+1+q) ≫
        (iteratedDelayXIso (strataComplex p D (w+1)) (w+1) q).hom =
      (globalResidueTermIso p U D h w q).hom :=
  isoIteratedDelay_hom_f _ _ _ (gradedSheafComplex_isZero p U w)
    (globalResidueTermIso p U D h w) (globalResidueTermIso_d p U D h w) q

end
end BinomialPowerSums.DivisorialLog
