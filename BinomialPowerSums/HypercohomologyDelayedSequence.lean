import BinomialPowerSums.IteratedDegreeDelayKernel
import BinomialPowerSums.IteratedDegreeDelaySequence

/-! # Undoing a signed delay of an exact sequence

The comparison of the shifted row with the original one includes
the residue sign in its first component. It cancels the sign attached
to the shift of a triangle in the kernel identification.
-/

namespace BinomialPowerSums.BoundaryCone
noncomputable section
open CategoryTheory Limits HomologicalComplex UniversalExterior
variable {C : Type*} [Category* C] [Abelian C]
  {G B : CochainComplex C ℕ} (f : degreeDelay G ⟶ B) (g : B ⟶ G)
  (hfg : f ≫ g = 0) (w : ℕ)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
private abbrev delayEmb := ComplexShape.embeddingUpNat

/-- The shifted, extended delayed sequence maps to the extension
of the original exact sequence, with the sign on the first arrow. -/
def delayedSequenceMap :
    ((delayedSequence f g hfg w).map (delayEmb.extendFunctor C)).map
        (shiftFunctor (CochainComplex C ℤ) (w:ℤ)) ⟶
      (ShortComplex.mk f g hfg).map (delayEmb.extendFunctor C) :=
  ShortComplex.homMk ((-1:ℤ)^w • shiftedDelayKernel G w) (shiftIteratedDelayIso B w).hom
    (shiftIteratedDelayIso G w).hom (by
      rw [Preadditive.zsmul_comp]
      exact (iteratedDelayInsert_natural f w).symm)
    (iteratedDelayMap_natural g w).symm

/-- Kernel identification for the shifted sequence. -/
theorem delayedSequenceMap_kernel :
    let φ := delayedSequenceMap f g hfg w
    ((w:ℤ).negOnePow • ((shiftFunctorComm _ 1 (w:ℤ)).inv.app _ ≫
      (shiftDelayIso (iteratedDelay G w)).hom⟦(w:ℤ)⟧')) ≫ φ.τ₃ =
    φ.τ₁⟦(1:ℤ)⟧' ≫ (shiftDelayIso G).hom := by
  change ((w:ℤ).negOnePow • ((shiftFunctorComm _ 1 (w:ℤ)).inv.app _ ≫
    (shiftDelayIso (iteratedDelay G w)).hom⟦(w:ℤ)⟧')) ≫ (shiftIteratedDelayIso G w).hom =
    (shiftFunctor (CochainComplex C ℤ) (1:ℤ)).map ((-1:ℤ)^w • shiftedDelayKernel G w) ≫
      (shiftDelayIso G).hom
  rw [Units.smul_def, Int.coe_negOnePow_natCast, Functor.map_zsmul, Preadditive.zsmul_comp,
    Preadditive.zsmul_comp, Category.assoc, shiftedDelayKernel_comm]

end
end BinomialPowerSums.BoundaryCone
