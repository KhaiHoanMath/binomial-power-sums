import BinomialPowerSums.DivisorialResidueNaturality
import BinomialPowerSums.DivisorialGradeFamily

/-! # Global residue isomorphism for the pole-weight filtration

For global components admitting a covering by adapted charts, residue
identifies each positive graded piece with the signed shift of ordinary
forms on the corresponding scheme-theoretic intersections. The proof
applies to the sheafification of the intrinsic filtration on the given
open complement. -/

namespace BinomialPowerSums.DivisorialLog
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite ClosedForms UniversalExterior
open scoped Classical ExteriorAlgebra
universe u
variable {K : Type u} [Field K] {X : Scheme.{u}} {ι : Type u} [LinearOrder ι]
    (p : X ⟶ Spec (.of K)) (U : Opens X) (D : ι → X.IdealSheafData)
    (h : ∀ x : X, ∃ V : Opens X, x ∈ V ∧ Nonempty (ComponentChart p U V D)) (w : ℕ)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 5000
set_option maxHeartbeats 600000

local notation "J" => {V : Opens X // Nonempty (ComponentChart p U V D)}
local notation "I" => (fun T : Labels ι (w+1) => stratumIdeal D (Subtype.val T))

private def chartResidue (i : J) (q : ℕ) :
    gradeTerm p U w (w+1+q) (op i.1) ≃ₗ[K] strataSections p D (w+1) i.1 q :=
  (Classical.choice i.2).strataResidue w q

private theorem chartResidue_restrict (i j : J) (a : j.1 ⟶ i.1) (q : ℕ) (x) :
    chartResidue p U D w j q ((gradePresheaf p U w (w+1+q)).map a.op x) =
      strataRestrict p D (w+1) a q (chartResidue p U D w i q x) :=
  (Classical.choice i.2).strataResidue_restrict (Classical.choice j.2) a w q x

private theorem chartResidue_d (i : J) (q : ℕ) (x) :
    chartResidue p U D w i (q+1) ((gradeDifferential p U w (w+1+q)).app (op i.1) x) =
      (-1:ℤ)^(w+1) • strataD p D (w+1) i.1 q (chartResidue p U D w i q x) :=
  (Classical.choice i.2).strataResidue_d w q x

/-- The residue isomorphism on each individual sheaf of forms. -/
def globalResidueTermIso (q : ℕ) :
    (gradedSheafComplex p U w).X (w+1+q) ≅ (strataComplex p D (w+1)).X q :=
  gradeFamilyTermIso p U w I (fun i : J => i.1) (componentChart_isBasis p U D h)
    (chartResidue p U D w) (chartResidue_restrict p U D w) q

/-- On any adapted chart the global comparison is computed by the
ordinary affine residue, irrespective of all auxiliary choices. -/
theorem globalResidueTermIso_at {V : Opens X} (C : ComponentChart p U V D)
    (q : ℕ) (x : gradeTerm p U w (w+1+q) (op V)) :
    (globalResidueTermIso p U D h w q).hom.hom.app (op V)
      ((toSheafify (Opens.grothendieckTopology (TopCat.of X))
        (gradePresheaf p U w (w+1+q))).app (op V) x) = C.strataResidue w q x :=
  (gradeFamilyTermIso_at p U w I (fun i : J => i.1) (componentChart_isBasis p U D h)
    (chartResidue p U D w) (chartResidue_restrict p U D w) ⟨V,⟨C⟩⟩ q x).trans
      ((Classical.choice (show Nonempty (ComponentChart p U V D) from ⟨C⟩)).strataResidue_eq C w q x)

/-- The signed differential identity on the global sheaves. -/
theorem globalResidueTermIso_d (q : ℕ) :
    (globalResidueTermIso p U D h w q).hom ≫
        ((-1:ℤ)^(w+1) • (strataComplex p D (w+1)).d q (q+1)) =
      (gradedSheafComplex p U w).d (w+1+q) (w+1+(q+1)) ≫
        (globalResidueTermIso p U D h w (q+1)).hom :=
  gradeFamilyTermIso_d p U w I (fun i : J => i.1) (componentChart_isBasis p U D h)
    (chartResidue p U D w) (chartResidue_restrict p U D w) (chartResidue_d p U D w) q

/-- Poincaré residue is an isomorphism of complexes from the intrinsic
positive pole-weight quotient to the delayed product of the ordinary
de Rham complexes pushed forward along the closed intersections. -/
def globalResidueIso :
    gradedSheafComplex p U w ≅ iteratedDelay (strataComplex p D (w+1)) (w+1) :=
  isoIteratedDelay _ _ _ (gradedSheafComplex_isZero p U w)
    (globalResidueTermIso p U D h w) (globalResidueTermIso_d p U D h w)

end
end BinomialPowerSums.DivisorialLog
