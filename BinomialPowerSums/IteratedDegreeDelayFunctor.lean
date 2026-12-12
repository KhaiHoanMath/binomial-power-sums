import BinomialPowerSums.BasisComplexOperations
import BinomialPowerSums.IteratedDegreeDelayTerms

/-! # Evaluation of an additive functor on a delayed term -/

namespace BinomialPowerSums.BasisSheafification
noncomputable section
open CategoryTheory Limits UniversalExterior
open scoped ZeroObject
set_option backward.isDefEq.respectTransparency false

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
    (F : C ⥤ D) [F.Additive] {A : CochainComplex C ℕ} {B : CochainComplex D ℕ}
    (e : (F.mapHomologicalComplex (ComplexShape.up ℕ)).obj A ≅ B)

private theorem term_shift {i j : ℕ} (h : i = j) :
    e.hom.f i ≫ (B.XIsoOfEq h).hom =
      F.map (A.XIsoOfEq h).hom ≫ e.hom.f j := by
  subst j
  simp

variable [HasZeroObject C] [HasZeroObject D]

/-- After removing the inserted zeros on both sides of the comparison,
one recovers the given image of the original term. -/
theorem mapIteratedDelayIso_f (w q : ℕ) :
    (mapIteratedDelayIso F e w).hom.f (w+q) ≫ (iteratedDelayXIso B w q).hom =
      F.map (iteratedDelayXIso A w q).hom ≫ e.hom.f q := by
  induction w generalizing A B q with
  | zero => exact term_shift F e (Nat.zero_add q)
  | succ w ih =>
    let m := mapIteratedDelayIso F (mapDelayIso F e) w
    let h := Nat.succ_add w q
    change m.hom.f (w+1+q) ≫ ((iteratedDelay (degreeDelay B) w).XIsoOfEq h).hom ≫
      (iteratedDelayXIso (degreeDelay B) w (q+1)).hom =
      F.map (((iteratedDelay (degreeDelay A) w).XIsoOfEq h).hom ≫
        (iteratedDelayXIso (degreeDelay A) w (q+1)).hom) ≫ e.hom.f q
    rw [← Category.assoc,term_shift,Category.assoc,F.map_comp,Category.assoc]
    exact congrArg (F.map ((iteratedDelay (degreeDelay A) w).XIsoOfEq h).hom ≫ ·)
      (ih (mapDelayIso F e) (q+1))

end
end BinomialPowerSums.BasisSheafification
