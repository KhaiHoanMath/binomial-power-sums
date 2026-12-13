import BinomialPowerSums.IteratedDegreeDelay

/-! # Reading an iterated cochain delay in the nonzero degrees

The component of an isomorphism constructed by successive signed shifts
is exactly the original comparison of terms, after transport across the
index equalities. -/

namespace BinomialPowerSums.UniversalExterior
open CategoryTheory Limits
open scoped ZeroObject
noncomputable section
variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C]
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

/-- Forget the w initial zeros, in degree w+q. -/
def iteratedDelayXIso (G : CochainComplex C ℕ) (w q : ℕ) :
    (iteratedDelay G w).X (w+q) ≅ G.X q := by
  induction w generalizing G q with
  | zero => exact G.XIsoOfEq (Nat.zero_add q)
  | succ w ih =>
    exact (iteratedDelay (degreeDelay G) w).XIsoOfEq (Nat.succ_add w q) ≪≫ ih (degreeDelay G) (q+1)

omit [HasZeroObject C] in
private theorem term_transport (F G : CochainComplex C ℕ) (f : F ⟶ G)
    {i j : ℕ} (h : i = j) :
    f.f i ≫ (G.XIsoOfEq h).hom = (F.XIsoOfEq h).hom ≫ f.f j := by
  subst j
  simp

omit [HasZeroObject C] in
private theorem zero_transport (F G : CochainComplex C ℕ) (e : ∀ q, F.X (0+q) ≅ G.X q)
    {i j : ℕ} (h : i = j) :
    (e i).hom ≫ (G.XIsoOfEq h).hom =
      (F.XIsoOfEq (congrArg (0+·) h)).hom ≫ (e j).hom := by
  subst j
  simp

private def oneShift (F G : CochainComplex C ℕ) (w : ℕ)
    (hz : ∀ n < w+1, IsZero (F.X n))
    (e : ∀ q, F.X (w+1+q) ≅ G.X q) :
    ∀ q, F.X (w+q) ≅ (degreeDelay G).X q
  | 0 => (hz w (Nat.lt_succ_self _)).iso (isZero_zero _)
  | q+1 => (F.XIsoOfEq (Nat.succ_add w q).symm) ≪≫ e q

/-- Construction of the delayed comparison recovers the prescribed
maps in every degree, including the first possibly nonzero degree. -/
theorem isoIteratedDelay_hom_f (F G : CochainComplex C ℕ) (w : ℕ)
    (hz : ∀ n < w, IsZero (F.X n))
    (e : ∀ q, F.X (w+q) ≅ G.X q)
    (hd : ∀ q, (e q).hom ≫ ((-1:ℤ)^w • G.d q (q+1)) = F.d (w+q) (w+(q+1)) ≫ (e (q+1)).hom)
    (q : ℕ) :
    (isoIteratedDelay F G w hz e hd).hom.f (w+q) ≫ (iteratedDelayXIso G w q).hom =
      (e q).hom := by
  induction w generalizing G q with
  | zero =>
    change ((F.XIsoOfEq (Nat.zero_add (0+q)).symm).hom ≫ (e (0+q)).hom) ≫
      (G.XIsoOfEq (Nat.zero_add q)).hom = _
    rw [Category.assoc,zero_transport]
    simp
  | succ w ih =>
    let a := oneShift F G w hz e
    have hd' : ∀ i, (a i).hom ≫ ((-1:ℤ)^w • (degreeDelay G).d i (i+1)) =
        F.d (w+i) (w+(i+1)) ≫ (a (i+1)).hom := by
      intro i
      cases i with
      | zero => exact (hz w (Nat.lt_succ_self _)).eq_of_src _ _
      | succ i =>
        have h := hd i
        rw [pow_succ,mul_neg_one,neg_smul] at h
        rw [degreeDelay_succ_d,smul_neg]
        simp only [a,oneShift,Iso.trans_hom,Category.assoc,h,
          HomologicalComplex.XIsoOfEq_hom_comp_d_assoc,HomologicalComplex.d_comp_XIsoOfEq_hom_assoc]
    let hz' := fun n h => hz n (Nat.lt_succ_of_lt h)
    let f := (isoIteratedDelay F (degreeDelay G) w hz' a hd').hom
    change f.f (w+1+q) ≫ ((iteratedDelay (degreeDelay G) w).XIsoOfEq (Nat.succ_add w q)).hom ≫
      (iteratedDelayXIso (degreeDelay G) w (q+1)).hom = _
    rw [← Category.assoc,term_transport,Category.assoc]
    have h := ih (degreeDelay G) hz' a hd' (q+1)
    change f.f _ ≫ _ = _ at h
    erw [h]
    simp [a,oneShift]

end
end BinomialPowerSums.UniversalExterior
