import BinomialPowerSums.IteratedDegreeDelayInsertion
import BinomialPowerSums.IteratedDegreeDelayExtension

/-! # Shifting back the delayed kernel and inclusion

The one-place kernel shift commutes with the w-fold residue shift after
extension to the integers. The sign in the left arrow is retained
explicitly in the identification of the shifted inclusion. -/

namespace BinomialPowerSums.UniversalExterior
noncomputable section
open CategoryTheory Limits HomologicalComplex
open scoped ZeroObject
variable {C : Type*} [Category* C] [Abelian C] {G B : CochainComplex C ℕ}
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
private abbrev emb := ComplexShape.embeddingUpNat

/-- Identify the delayed kernel with the ordinary degree-one delay,
after extending and undoing the w-fold shift. -/
abbrev shiftedDelayKernel (G : CochainComplex C ℕ) (w : ℕ) :=
  (extendMap (iteratedDelayKernelIso G w).hom emb)⟦(w:ℤ)⟧' ≫
    (shiftIteratedDelayIso (degreeDelay G) w).hom

/-- Under extension and shift the delayed inclusion is the original
inclusion, with the explicit kernel sign. -/
theorem iteratedDelayInsert_natural (g : degreeDelay G ⟶ B) (w : ℕ) :
    (extendMap (iteratedDelayInsert g w) emb)⟦(w:ℤ)⟧' ≫ (shiftIteratedDelayIso B w).hom =
      (-1:ℤ)^w • (shiftedDelayKernel G w ≫ extendMap g emb) := by
  let L := emb.extendFunctor C ⋙ shiftFunctor (CochainComplex C ℤ) (w:ℤ)
  change L.map (iteratedDelayInsert g w) ≫ _ = _
  rw [iteratedDelayInsert,L.map_zsmul,L.map_comp,Preadditive.zsmul_comp,Category.assoc]
  erw [iteratedDelayMap_natural g w]
  rw [shiftedDelayKernel,Category.assoc]
  rfl

private theorem kernel_transport (A : CochainComplex C ℕ) {n : ℕ} {i j : ℤ}
    (hi : emb.f n = i) (hj : emb.f n = j) (h : i = j) :
    ((A.extend emb).XIsoOfEq h).hom ≫ (A.extendXIso emb hj).hom =
      (A.extendXIso emb hi).hom := by
  cases h
  simp

private theorem delay_iso_f (A : CochainComplex C ℕ) {n : ℕ} {i : ℤ} (h : emb.f n = i)
    (hs : emb.f (n+1) = i+1) :
    (shiftDelayIso A).hom.f i = ((degreeDelay A).extendXIso emb hs).hom ≫
      (A.extendXIso emb h).inv := by
  subst i
  rfl

/-- The identification of the kernel is compatible with the order
of the shifts. This square carries no sign. -/
theorem shiftedDelayKernel_comm (G : CochainComplex C ℕ) (w : ℕ) :
    (shiftFunctorComm _ 1 (w:ℤ)).inv.app _ ≫ (shiftDelayIso (iteratedDelay G w)).hom⟦(w:ℤ)⟧' ≫
      (shiftIteratedDelayIso G w).hom =
    (shiftedDelayKernel G w)⟦(1:ℤ)⟧' ≫ (shiftDelayIso G).hom := by
  let D := iteratedDelay G w
  let A := degreeDelay D
  let Z := degreeDelay G
  let B := iteratedDelay Z w
  have hc : (shiftFunctorComm _ 1 (w:ℤ)).inv.app (A.extend emb) =
      (shiftFunctorComm _ (w:ℤ) 1).hom.app (A.extend emb) :=
    NatTrans.congr_app (congrArg Iso.hom (shiftFunctorComm_symm _ (1:ℤ) (w:ℤ))) _
  rw [hc]
  apply HomologicalComplex.hom_ext
  intro i
  cases i with
  | negSucc n =>
    exact (G.isZero_extend_X emb _ (fun j => by change (j:ℤ) ≠ _; omega)).eq_of_tgt _ _
  | ofNat q =>
    have h : emb.f (w+q) = (q:ℤ)+(w:ℤ) := by change ((w+q:ℕ):ℤ) = _; omega
    have h₁ : emb.f (w+q+1) = (q:ℤ)+(w:ℤ)+1 := by change ((w+q+1:ℕ):ℤ) = _; omega
    have h₂ : emb.f (w+q+1) = (q:ℤ)+1+(w:ℤ) := by change ((w+q+1:ℕ):ℤ) = _; omega
    apply (cancel_mono (G.extendXIso emb (i:=q) rfl).hom).mp
    simp only [shiftedDelayKernel,HomologicalComplex.comp_f,CochainComplex.shiftFunctor_map_f',
      CochainComplex.shiftFunctorComm_hom_app_f]
    erw [delay_iso_f D h h₁,delay_iso_f G (n:=q) rfl rfl,
      extendMap_f (iteratedDelayKernelIso G w).hom emb h₂]
    simp only [Category.assoc,Iso.inv_hom_id,Category.comp_id]
    erw [shiftIteratedDelayIso_hom_f G w q,shiftIteratedDelayIso_hom_f Z w (q+1)]
    erw [(D.extendXIso emb h).inv_hom_id_assoc, (B.extendXIso emb h₂).inv_hom_id_assoc]
    erw [← Category.assoc,kernel_transport A h₂ h₁,iteratedDelayKernelIso_f G w q]

end
end BinomialPowerSums.UniversalExterior
