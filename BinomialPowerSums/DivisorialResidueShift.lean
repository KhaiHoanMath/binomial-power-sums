import BinomialPowerSums.VectorSheafDelay
import BinomialPowerSums.ClosedStratumResidueGroups
import BinomialPowerSums.DivisorialStratumResidue
import BinomialPowerSums.ClosedStratumSequence

/-! # Residue in cohomology with the rational degree comparison

In positive weight w+1 the target is indexed by all sets of w+1
components. Each projection is computed over ℚ by taking the residue,
moving down w+1 degrees, and then comparing the cohomology of the
closed direct image with that of the closed subscheme.
-/

namespace BinomialPowerSums.DivisorialLog
open CategoryTheory AlgebraicGeometry UniversalExterior VectorSheafScalars
open HypercohomologyExact DerivedOpenDirectImage
noncomputable section
local notation "K" => RatFunc ℚ
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 5000
set_option maxHeartbeats 800000

variable {X : Scheme.{0}} {ι : Type} [LinearOrder ι] [Finite ι]
  (p : X ⟶ Spec (.of K)) (U : X.Opens) (D : ι → X.IdealSheafData)
  (hc : ∀ x : X, ∃ V : X.Opens, x ∈ V ∧ Nonempty (ComponentChart p U V D))
  (w : ℕ) (q r : ℤ) (hr : ((w+1:ℕ):ℤ) + r = q)

private abbrev V := strataComplex p D (w+1)
private abbrev J (T : Labels ι (w+1)) := stratumIdeal D T.1
private abbrev H := hyperFunctor K (TopCat.of X) q

/-- The linear residue comparison with shifts taken over ℚ. -/
def residueGroupIso :
    hypercohomology (gradedSheafComplex p U w) q ≅ strataGroups p D (w+1) r := by
  let _ := Fintype.ofFinite ι
  exact (H (X:=X) q).mapIso (globalResidueIso p U D hc w) ≪≫
    linearDelayGroupIso ℚ K X (V p D w) (w+1) q r hr ≪≫
    ClosedForms.familyHypercohomologyIso p (J D w) r


private theorem compare_projection {A B B' C C' Z : ModuleCat.{0} K}
    (g : A ⟶ B) (f : B ⟶ C) (e : B ⟶ B') (f' : B' ⟶ C') (e' : C ⟶ C')
    (j : C' ⟶ Z) (he : f ≫ e' = e ≫ f') (x : A) :
    (f' ≫ j) (e (g x)) = j (e' ((g ≫ f) x)) :=
  congrArg j (ConcreteCategory.congr_hom he.symm (g x))

/-- The component of the comparison is induced by the projected
cochain residue. -/
theorem residueGroupIso_proj (T : Labels ι (w+1))
    (x : hypercohomology (gradedSheafComplex p U w) q) :
    (residueGroupIso p U D hc w q r hr).hom x T =
      (ClosedForms.directHypercohomologyIso p (J D w T) r).hom
        ((linearDelayGroupIso ℚ K X (ClosedForms.directComplex p (J D w T)) (w+1) q r hr).hom
          ((H (X:=X) q).map (stratumResidue p U D hc w T) x)) := by
  let _ := Fintype.ofFinite ι
  let f := ClosedForms.familyProjection p (J D w) T
  let g := (globalResidueIso p U D hc w).hom
  let y := (H (X:=X) q).map g x
  let z := (linearDelayGroupIso ℚ K X (V p D w) (w+1) q r hr).hom y
  change (ClosedForms.familyHypercohomologyIso p (J D w) r).hom z T =
    (ClosedForms.directHypercohomologyIso p (J D w T) r).hom
      ((linearDelayGroupIso ℚ K X _ (w+1) q r hr).hom
        ((H (X:=X) q).map (g ≫ iteratedDelayMap f (w+1)) x))
  rw [ClosedForms.familyHypercohomologyIso_apply, Functor.map_comp]
  have he := linearDelayGroupIso_naturality ℚ K X (w+1) q r hr f
  exact compare_projection ((H (X:=X) q).map g) _ _ _ _
    (ClosedForms.directHypercohomologyIso p (J D w T) r).hom he x


/-- The formula on the rational complexes used to compute the two
Katz–Oda boundaries. -/
theorem residueGroupIso_apply (T : Labels ι (w+1))
    (x : hypercohomology (gradedSheafComplex p U w) q) :
    (residueGroupIso p U D hc w q r hr).hom x T =
      (ClosedForms.directHypercohomologyIso p (J D w T) r).hom
        ((restrictHyperIso ℚ K X r (ClosedForms.directComplex p (J D w T))).inv
          ((delayGroupIso (sections ℚ X) (ClosedForms.lowerComplex p (J D w T)) (w+1) q r hr).hom
            ((hyperFunctor ℚ X q).map (lowerStratumResidue p U D hc w T ℚ)
              ((restrictHyperIso ℚ K X q (gradedSheafComplex p U w)).hom x)))) := by
  rw [residueGroupIso_proj]
  exact congrArg (fun a => (ClosedForms.directHypercohomologyIso p (J D w T) r).hom a)
    (linearDelayGroupIso_apply ℚ K X (ClosedForms.directComplex p (J D w T))
      (w+1) q r hr (stratumResidue p U D hc w T) x)

end
end BinomialPowerSums.DivisorialLog
