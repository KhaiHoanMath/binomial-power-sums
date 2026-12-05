import BinomialPowerSums.FixedFiberHaar
import BinomialPowerSums.SignedBlockCoordinates
import BinomialPowerSums.PeriodCubeChain

/-! # Algebraic periods on the original harmonic block chain -/

namespace BinomialPowerSums.RelativeTopDeRham.FixedFiber

open HarmonicPeriods HarmonicPeriods.RelativeBox HarmonicPeriods.SignedBlockCoordinates TorusSymbol
  RelativePeriodAlgebra MeasureTheory Set MvPolynomial

noncomputable section

variable (s : ℕ) (e : (Bool × ℕ) →₀ ℕ)
variable {K : Type*} [Field K] [Algebra K ℂ]

local notation "m" => Fintype.card (CubeIndex e)
local notation "S" => MvPolynomial (SpatialIndex s e) K

/-- Regroup the scalar cube coordinates by harmonic block. -/
def regroup : Chain s m ≃ᵐ (Fin s → UnitAddCircle) × BlockPoint e :=
  (MeasurableEquiv.refl _).prodCongr (blocksEquiv (Fintype.equivFin (CubeIndex e)))

theorem regroup_measurePreserving :
    MeasurePreserving (regroup s e) ((torusHaar (Fin s)).prod (volume.restrict (cube m)))
      ((torusHaar (Fin s)).prod (blockMeasure e)) :=
  (MeasurePreserving.id _).prod (measurePreserving_blocksEquiv (Fintype.equivFin (CubeIndex e)))

def boxToBlock (x : BoxParameter (s+m)) : (Fin s → UnitAddCircle) × BlockPoint e :=
  regroup s e (boxToChain s m x)

theorem boxToBlock_measurePreserving :
    MeasurePreserving (boxToBlock s e) (volume.restrict (domain (s+m)))
      ((torusHaar (Fin s)).prod (blockMeasure e)) :=
  (regroup_measurePreserving s e).comp boxToChain_measurePreserving

theorem integral_boxToBlock (F : (Fin s → UnitAddCircle) × BlockPoint e → ℂ) (hF : Measurable F) :
    (∫ x in domain (s+m), F (boxToBlock s e x)) =
      ∫ z, F z ∂(torusHaar (Fin s)).prod (blockMeasure e) := by
  have h := boxToBlock_measurePreserving s e
  rw [← h.map_eq, integral_map h.measurable.aemeasurable hF.aestronglyMeasurable]

theorem boxToBlock_onChain (x : BoxParameter (s+m)) (hx : x ∈ domain (s+m)) :
    ∀ i k, (boxToBlock s e x).2 i k ∈ Icc 0 1 := by
  intro i k
  let j := number s m (.inr (Fintype.equivFin (CubeIndex e) ⟨i,k⟩))
  exact ⟨hx.1 j, hx.2 j⟩

private theorem regroup_coordinates (z : (Fin s → UnitAddCircle) × BlockPoint e) :
    mixedCoordinates ((regroup s e).symm z) = chainCoordinates s e z.1 z.2 := rfl

theorem polynomialValue_boxToBlock (p : S) (x : BoxParameter (s+m)) :
    polynomialValue x p = eval₂ (algebraMap K ℂ)
      (chainCoordinates s e (boxToBlock s e x).1 (boxToBlock s e x).2) p := by
  rw [polynomialValue_eq_mixed]
  have h := regroup_coordinates s e (boxToBlock s e x)
  change mixedCoordinates ((regroup s e).symm ((regroup s e) (boxToChain s m x))) = _ at h
  rw [MeasurableEquiv.symm_apply_apply] at h
  exact congrArg (fun v ↦ eval₂ (algebraMap K ℂ) v p) h

theorem angularProduct_boxToBlock (x : BoxParameter (s+m)) :
    angularProduct s m x = ∏ i : Fin s, circleCoord ((boxToBlock s e x).1 i) := by
  apply Finset.prod_congr rfl
  intro i _
  have h := polynomialValue_boxToBlock (K := ℂ) s e (X (.inl i)) x
  change eval _ (specialize (X (.inl i) : MvPolynomial (SpatialIndex s e) ℂ)) = _ at h
  rw [eval₂_X] at h
  simpa only [specialize, RingHom.comp_apply, map_X, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
    rename_X, eval_X, chartValue, chainCoordinates, Sum.elim_inl] using h

def blockAlgebraValue (B : S) (g : OpenRing B) (z : (Fin s → UnitAddCircle) × BlockPoint e) : ℂ :=
  mixedAlgebraValue B g ((regroup s e).symm z)

theorem blockAlgebraValue_eq_lift (B : S) (g : OpenRing B) (z : (Fin s → UnitAddCircle) × BlockPoint e)
    (hz : eval₂ (algebraMap K ℂ) (chainCoordinates s e z.1 z.2) (polarPolynomial B) ≠ 0) :
    blockAlgebraValue s e B g z =
      IsLocalization.Away.lift (polarPolynomial B) (g := eval₂Hom (algebraMap K ℂ) (chainCoordinates s e z.1 z.2))
        (isUnit_iff_ne_zero.mpr hz) g :=
  mixedAlgebraValue_eq_lift B g ((regroup s e).symm z) hz

/-- Evaluation of any localized relative class on the original product of the
angular Haar measure and the dependent cube blocks. -/
theorem normalizedPeriod_topClass_block (B : S) (hB : Regular B) (g : OpenRing B) :
    normalizedPeriod B hB (topClass (coordinate B) (fiberDerivative (polarPolynomial B)) g) =
      ∫ z, blockAlgebraValue s e B g z * ∏ i, circleCoord (z.1 i)
        ∂(torusHaar (Fin s)).prod (blockMeasure e) := by
  rw [normalizedPeriod_topClass_haar]
  exact ((regroup_measurePreserving s e).symm.integral_comp'
    (fun z ↦ mixedAlgebraValue B g z * ∏ i, circleCoord (z.1 i))).symm

/-- The logarithmic period on the harmonic block chain in numerator/denominator form. -/
theorem normalizedPeriod_rationalTopClass_block (N B : S) (hB : Regular B) :
    normalizedPeriod B hB (rationalTopClass N B) =
      ∫ z, eval₂ (algebraMap K ℂ) (chainCoordinates s e z.1 z.2) N /
        eval₂ (algebraMap K ℂ) (chainCoordinates s e z.1 z.2) B
        ∂(torusHaar (Fin s)).prod (blockMeasure e) := by
  rw [normalizedPeriod_rationalTopClass_haar]
  exact ((regroup_measurePreserving s e).symm.integral_comp'
    (fun z ↦ mixedValue N z / mixedValue B z)).symm

end
end BinomialPowerSums.RelativeTopDeRham.FixedFiber
