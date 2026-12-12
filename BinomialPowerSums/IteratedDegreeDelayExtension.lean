import BinomialPowerSums.IteratedDegreeDelayTerms

/-! # Comparing delayed terms after extension to integer degrees

On each nonnegative target degree the shift isomorphism on the extended
complex has the same components as forgetting the initial zero terms. -/

namespace BinomialPowerSums.UniversalExterior
open CategoryTheory Limits
open scoped ZeroObject
noncomputable section
variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C]
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
private abbrev emb := ComplexShape.embeddingUpNat

private theorem extend_transport (G : CochainComplex C ℕ) {n m : ℕ} {i j : ℤ}
    (hn : emb.f n = i) (hm : emb.f m = j) (h : n = m) (k : i = j) :
    ((G.extend emb).XIsoOfEq k).hom ≫ (G.extendXIso emb hm).hom =
      (G.extendXIso emb hn).hom ≫ (G.XIsoOfEq h).hom := by
  subst m
  subst j
  simp

/-- The component in nonnegative degree q of the comparison with the
usual cohomological shift, after undoing the extension by zero. -/
theorem shiftIteratedDelayIso_hom_f (G : CochainComplex C ℕ) (w q : ℕ) :
    (shiftIteratedDelayIso G w).hom.f (q:ℤ) ≫ (G.extendXIso emb (i:=q) rfl).hom =
      ((iteratedDelay G w).extendXIso emb (i:=w+q) (i':=(q:ℤ)+(w:ℤ)) (by
        change ((w+q:ℕ):ℤ) = (q:ℤ)+(w:ℤ)
        omega)).hom ≫ (iteratedDelayXIso G w q).hom := by
  induction w generalizing G q with
  | zero =>
    change ((shiftFunctorZero _ ℤ).hom.app (G.extend emb)).f (q:ℤ) ≫ _ = _
    rw [CochainComplex.shiftFunctorZero_hom_app_f]
    exact extend_transport G (n:=0+q) (by change ((0+q:ℕ):ℤ) = (q:ℤ)+0; omega)
      (m:=q) rfl (Nat.zero_add q) (add_zero (q:ℤ))
  | succ w ih =>
    let D := degreeDelay G
    let L := iteratedDelay D w
    have hs : (shiftDelayIso G).hom.f (q:ℤ) =
        (D.extendXIso emb (i:=q+1) rfl).hom ≫ (G.extendXIso emb (i:=q) rfl).inv := rfl
    change (((shiftFunctorAdd _ (w:ℤ) 1).hom.app (L.extend emb)).f (q:ℤ) ≫
      ((shiftFunctor _ (1:ℤ)).map (shiftIteratedDelayIso D w).hom).f (q:ℤ) ≫
      (shiftDelayIso G).hom.f (q:ℤ)) ≫ _ = _
    rw [CochainComplex.shiftFunctorAdd_hom_app_f, CochainComplex.shiftFunctor_map_f', hs]
    simp only [Category.assoc,Iso.inv_hom_id,Category.comp_id]
    erw [ih D (q+1)]
    rw [← Category.assoc]
    have hn : emb.f (w+1+q) = (q:ℤ)+((w:ℤ)+1) := by
      change ((w+1+q:ℕ):ℤ) = _
      omega
    have hm : emb.f (w+(q+1)) = (q:ℤ)+1+(w:ℤ) := by
      change ((w+(q+1):ℕ):ℤ) = _
      omega
    erw [extend_transport L hn hm (Nat.succ_add w q) (by omega)]
    exact Category.assoc _ _ _

end
end BinomialPowerSums.UniversalExterior
