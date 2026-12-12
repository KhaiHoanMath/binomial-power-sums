import BinomialPowerSums.IteratedDegreeDelayInsertion
import BinomialPowerSums.DivisorialGradedDescent

/-! # Exact sequences after an iterated signed delay

Delaying a sequence preserves short exactness. For insertion of a
one-form we also commute the kernel delay past the w preceding delays
and apply the sign (−1)^w. This only changes the source by an
isomorphism, so the resulting sequence remains short exact.
-/

namespace BinomialPowerSums.UniversalExterior
noncomputable section
open CategoryTheory DerivedBoundary DivisorialLog.RingComplex
variable {C : Type*} [Category* C] [Abelian C] {G B A : CochainComplex C ℕ}
set_option backward.isDefEq.respectTransparency false

private theorem delayed_zero (f : A ⟶ B) (g : B ⟶ G) (hfg : f ≫ g = 0) (w : ℕ) :
    iteratedDelayMap f w ≫ iteratedDelayMap g w = 0 := by
  induction w generalizing A B G with
  | zero => exact hfg
  | succ w ih =>
    exact ih (delayMap f) (delayMap g) ((ShortComplex.mk f g hfg).map (delay C)).zero

private theorem delayed_exact (f : A ⟶ B) (g : B ⟶ G) (hfg : f ≫ g = 0) (w : ℕ)
    (h : (ShortComplex.mk f g hfg).ShortExact) :
    (ShortComplex.mk (iteratedDelayMap f w) (iteratedDelayMap g w) (delayed_zero f g hfg w)).ShortExact := by
  induction w generalizing A B G with
  | zero => exact h
  | succ w ih =>
    exact ih (delayMap f) (delayMap g) ((ShortComplex.mk f g hfg).map (delay C)).zero
      (delay_shortExact h)

private def signedKernelIso (G : CochainComplex C ℕ) (w : ℕ) :
    degreeDelay (iteratedDelay G w) ≅ iteratedDelay (degreeDelay G) w where
  hom := (-1:ℤ)^w • (iteratedDelayKernelIso G w).hom
  inv := (-1:ℤ)^w • (iteratedDelayKernelIso G w).inv
  hom_inv_id := by
    rw [Preadditive.zsmul_comp, Preadditive.comp_zsmul, smul_smul, ← mul_pow]
    simp
  inv_hom_id := by
    rw [Preadditive.zsmul_comp, Preadditive.comp_zsmul, smul_smul, ← mul_pow]
    simp

variable (f : degreeDelay G ⟶ B) (g : B ⟶ G) (hfg : f ≫ g = 0) (w : ℕ)

/-- The sequence with delayed projection and signed insertion. -/
def delayedSequence : ShortComplex (CochainComplex C ℕ) :=
  ShortComplex.mk (iteratedDelayInsert f w) (iteratedDelayMap g w) (by
    rw [iteratedDelayInsert, Preadditive.zsmul_comp, Category.assoc, delayed_zero f g hfg w,
      Limits.comp_zero, smul_zero])

/-- Exactness is preserved, including the sign on the delayed kernel. -/
theorem delayedSequence_shortExact (h : (ShortComplex.mk f g hfg).ShortExact) :
    (delayedSequence f g hfg w).ShortExact := by
  let T := ShortComplex.mk (iteratedDelayMap f w) (iteratedDelayMap g w) (delayed_zero f g hfg w)
  let e : delayedSequence f g hfg w ≅ T := ShortComplex.isoMk (signedKernelIso G w)
    (Iso.refl _) (Iso.refl _) (by
      change ((-1:ℤ)^w • (iteratedDelayKernelIso G w).hom) ≫ iteratedDelayMap f w =
        iteratedDelayInsert f w ≫ 𝟙 _
      rw [Category.comp_id, Preadditive.zsmul_comp, iteratedDelayInsert]) (by
      change 𝟙 _ ≫ iteratedDelayMap g w = iteratedDelayMap g w ≫ 𝟙 _
      rw [Category.id_comp, Category.comp_id])
  exact ShortComplex.shortExact_of_iso e.symm (delayed_exact f g hfg w h)

end
end BinomialPowerSums.UniversalExterior
