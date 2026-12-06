import BinomialPowerSums.FaceStratumSheafRestriction
import BinomialPowerSums.LogBoundaryLiftActions

/-! # Intrinsic parameter differentiation on a face scheme

On each distinguished open the parameter connection is the Lie action of
the regular lift on universal Kähler forms. Changing this lift by a
vertical vector field changes its action on a closed positive-degree
form by the exterior derivative of its contraction. In degree zero the
two actions agree on closed functions.
-/

namespace BinomialPowerSums.FaceStratumDeRham

open CategoryTheory AlgebraicGeometry Opposite AffineRegular RelativeTopDeRham LogBoundary
open KaehlerDifferential ProductLogResidue.SplitLaurent
open scoped ExteriorAlgebra
noncomputable section
universe u
variable {K : Type u} [Field K] [Differential K] {t c : ℕ}
variable (B : MvPolynomial (Index t c) K) (E : Set (Fin c × Bool)) (b : FaceRing B E)
attribute [local instance 2000] Ring.toIntAlgebra
set_option backward.isDefEq.respectTransparency false

private abbrev U := PrimeSpectrum.basicOpen b
private abbrev S := Sections (U B E b)

/-- The differentiated regular sections carry an actual lifted action on
exterior powers of the universal Kähler module. -/
def basicLiftAction : LiftAction (basicCotangentBasis B E b) (sectionDerivation (faceDerivative B E) (U B E b)) :=
  LiftAction.ofCommuting _ _ (basicParameter_commutes B E b)

/-- The intrinsic lifted action agrees with the sheaf connection for
every exterior form on the distinguished open. -/
theorem basicKaehlerForms_parameter (q : ℕ) (x : form (K := K) (S := S B E b) q) :
    basicKaehlerForms B E b q ((basicLiftAction B E b).act q x) =
      (stratumSectionConnection B E q (U B E b)).deriv (basicKaehlerForms B E b q x) := by
  apply Subtype.ext
  exact (formCoordinates (basicCotangentBasis B E b) q).apply_symm_apply _

/-- The differential on each basic open satisfies the defining formula
for all generators a₀ da₁ ∧ ⋯ ∧ da_q. -/
theorem basicKaehlerForms_exact_generator (q : ℕ) (a : S B E b) (f : Fin q → S B E b) :
    (((stratumSheafComplex B E).d q (q+1)).hom.app (op (U B E b)))
      (basicKaehlerForms B E b q (a • exactWedge (K := K) f)) =
      basicKaehlerForms B E b (q+1) (exteriorPower.ιMulti _ _
        (Fin.cons (D K _ a) (fun i => D K _ (f i)))) := by
  rw [← basicKaehlerForms_d,exactWedge,frameExteriorD_exact_generator _ (basicFrame_commutes B E b)]

/-- Positive-degree cohomology is independent of the choice of regular
parameter lift. The equation displays an actual Kähler primitive for the
difference on each cocycle. -/
theorem basicLift_difference_exact {P : Derivation ℤ (S B E b) (S B E b)}
    (L : LiftAction (basicCotangentBasis B E b) P)
    (h : ∀ a : K, P (algebraMap K (S B E b) a) =
      sectionDerivation (faceDerivative B E) (U B E b) (algebraMap K _ a))
    (q : ℕ) (x : form (K := K) (S := S B E b) (q+1))
    (hx : frameExteriorD (basicCotangentBasis B E b) (q+1) x = 0) :
    ∃ y : form (K := K) (S := S B E b) q, frameExteriorD (basicCotangentBasis B E b) q y =
      L.act (q+1) x - (basicLiftAction B E b).act (q+1) x := by
  let V := verticalDifference P (sectionDerivation (faceDerivative B E) (U B E b)) h
  refine ⟨contraction V q x,?_⟩
  rw [lift_difference (basicFrame_commutes B E b) L (basicLiftAction B E b) h]
  change _ = frameExteriorD (basicCotangentBasis B E b) q (contraction V q x) +
    contraction V (q+1) (frameExteriorD (basicCotangentBasis B E b) (q+1) x)
  rw [hx,map_zero,add_zero]

/-- All regular parameter lifts induce the same action on closed functions. -/
theorem basicLift_agree_zero {P : Derivation ℤ (S B E b) (S B E b)}
    (L : LiftAction (basicCotangentBasis B E b) P)
    (h : ∀ a : K, P (algebraMap K (S B E b) a) =
      sectionDerivation (faceDerivative B E) (U B E b) (algebraMap K _ a))
    (x : form (K := K) (S := S B E b) 0) (hx : frameExteriorD (basicCotangentBasis B E b) 0 x = 0) :
    L.act 0 x = (basicLiftAction B E b).act 0 x := by
  apply sub_eq_zero.mp
  rw [lift_difference (basicFrame_commutes B E b) L (basicLiftAction B E b) h]
  change contraction _ 0 (frameExteriorD (basicCotangentBasis B E b) 0 x) = 0
  rw [hx,map_zero]

end
end BinomialPowerSums.FaceStratumDeRham
