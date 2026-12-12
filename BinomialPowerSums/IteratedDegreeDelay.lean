import BinomialPowerSums.RightDegreeDelay

/-! # A signed shift through any number of initial zero degrees

A comparison of terms from degree p on, carrying the differential to
(-1)^p d, extends to an isomorphism with a complex shifted p places to
the right, provided that the preceding p terms vanish. -/

namespace BinomialPowerSums.UniversalExterior
open CategoryTheory Limits
open scoped ZeroObject
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C]

/-- Right shift by p places, inserting zero in each missing degree. -/
def iteratedDelay (G : CochainComplex C ℕ) : ℕ → CochainComplex C ℕ
  | 0 => G
  | w+1 => iteratedDelay (degreeDelay G) w

private def firstDelayIso (F G : CochainComplex C ℕ) (w : ℕ)
    (hz : ∀ n < w+1, IsZero (F.X n))
    (e : ∀ q, F.X (w+1+q) ≅ G.X q) :
    ∀ q, F.X (w+q) ≅ (degreeDelay G).X q
  | 0 => (hz w (Nat.lt_succ_self _)).iso (isZero_zero _)
  | q+1 => (F.XIsoOfEq (Nat.succ_add w q).symm) ≪≫ e q

/-- Termwise isomorphisms satisfying the shifted sign rule give a
cochain isomorphism, including all degrees below the shift. -/
def isoIteratedDelay (F G : CochainComplex C ℕ) (w : ℕ)
    (hz : ∀ n < w, IsZero (F.X n))
    (e : ∀ q, F.X (w+q) ≅ G.X q)
    (hd : ∀ q, (e q).hom ≫ ((-1:ℤ)^w • G.d q (q+1)) = F.d (w+q) (w+(q+1)) ≫ (e (q+1)).hom) :
    F ≅ iteratedDelay G w := by
  induction w generalizing G with
  | zero =>
    rw [iteratedDelay]
    refine HomologicalComplex.Hom.isoOfComponents
      (fun q => F.XIsoOfEq (Nat.zero_add q).symm ≪≫ e q) ?_
    rintro q j rfl
    have h := hd q
    rw [pow_zero,one_smul] at h
    simp only [Iso.trans_hom,Category.assoc,h,HomologicalComplex.XIsoOfEq_hom_comp_d_assoc,
      HomologicalComplex.d_comp_XIsoOfEq_hom_assoc]
  | succ w ih =>
    refine ih (degreeDelay G) (fun n h => hz n (Nat.lt_succ_of_lt h)) (firstDelayIso F G w hz e) ?_
    intro q
    cases q with
    | zero => exact (hz w (Nat.lt_succ_self _)).eq_of_src _ _
    | succ i =>
      have h := hd i
      rw [pow_succ,mul_neg_one,neg_smul] at h
      rw [degreeDelay_succ_d,smul_neg]
      simp only [firstDelayIso,Iso.trans_hom,Category.assoc,h,HomologicalComplex.XIsoOfEq_hom_comp_d_assoc,
        HomologicalComplex.d_comp_XIsoOfEq_hom_assoc]

/-- After extending to integer degrees, shifting left p places recovers
the original complex with its original differential. -/
def shiftIteratedDelayIso (G : CochainComplex C ℕ) (w : ℕ) :
    (((iteratedDelay G w).extend ComplexShape.embeddingUpNat)⟦(w : ℤ)⟧) ≅
      G.extend ComplexShape.embeddingUpNat := by
  induction w generalizing G with
  | zero => exact (shiftFunctorZero _ ℤ).app _
  | succ w ih =>
    rw [Nat.cast_succ,iteratedDelay]
    exact (shiftFunctorAdd _ (w:ℤ) 1).app _ ≪≫
      (shiftFunctor _ (1:ℤ)).mapIso (ih (degreeDelay G)) ≪≫ shiftDelayIso G

end
end BinomialPowerSums.UniversalExterior
