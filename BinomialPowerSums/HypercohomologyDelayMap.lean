import BinomialPowerSums.HypercohomologyTransport

/-! # Nonnegative shifted kernels and termwise direct images

For a map to the image of a shifted sequence, the compatibility with
the identification of its shifted kernel is checked in the positive
cochain degrees. No choice of a comparison of zero objects enters.
-/

namespace BinomialPowerSums.BoundaryCone
open CategoryTheory CategoryTheory.Limits CochainComplex HypercohomologyExact UniversalExterior
noncomputable section
variable {C B D : Type*} [Category* C] [Category* B] [Category* D]
  [Abelian C] [Abelian B] [Abelian D]
set_option backward.isDefEq.respectTransparency false
variable (L : C ⥤ B) [L.Additive]
local notation "N" => L.mapHomologicalComplex (ComplexShape.up ℕ)
local notation "M" => L.mapHomologicalComplex (ComplexShape.up ℤ)

/-- Shift compatibility reduces to the equality in degree n+1. -/
theorem mappedShift_naturality {X : CochainComplex B ℕ} {Y : CochainComplex C ℕ}
    (a : degreeDelay X ⟶ (N).obj (degreeDelay Y)) (b : X ⟶ (N).obj Y)
    (h : ∀ n, a.f (n+1) = b.f n) :
    (HomologicalComplex.extendMap a emb)⟦(1:ℤ)⟧' ≫ (mappedShift L (shiftDelayIso Y)).hom =
      (shiftDelayIso X).hom ≫ HomologicalComplex.extendMap b emb := by
  apply (cancel_mono (extensionIso L Y).hom).mp
  simp only [mappedShift, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Iso.app_inv,
    Category.assoc, Iso.inv_hom_id, Category.comp_id]
  apply HomologicalComplex.hom_ext
  intro i
  cases i with
  | negSucc n =>
    exact (L.map_isZero (Y.isZero_extend_X emb _ (fun i => by change (i : ℤ) ≠ _; omega))).eq_of_tgt _ _
  | ofNat n =>
    let A := (degreeDelay Y).extendXIso emb (i := n+1) rfl
    let Z := Y.extendXIso emb (i := n) rfl
    change (HomologicalComplex.extendMap a emb).f (emb.f (n+1)) ≫
        ((((N).obj (degreeDelay Y)).extendXIso emb (i := n+1) rfl).hom ≫ L.map A.inv) ≫
        𝟙 _ ≫ L.map (A.hom ≫ Z.inv) =
      (((degreeDelay X).extendXIso emb (i := n+1) rfl).hom ≫
        (X.extendXIso emb (i := n) rfl).inv) ≫
        (HomologicalComplex.extendMap b emb).f (emb.f n) ≫
        (((N).obj Y).extendXIso emb (i := n) rfl).hom ≫ L.map Z.inv
    rw [HomologicalComplex.extendMap_f a emb (i := n+1) rfl,
      HomologicalComplex.extendMap_f b emb (i := n) rfl]
    simp only [Category.assoc, Category.id_comp, Iso.inv_hom_id_assoc, ← L.map_comp]
    rw [h n]

variable [HasDerivedCategory C] [HasDerivedCategory B] [HasDerivedCategory D]
  [EnoughInjectives C] [EnoughInjectives B]
  (F : C ⥤ D) [F.Additive] (q : ℤ)
  (G : B ⥤ D) [G.Additive] (r : ℤ)
  (α : L.mapCochainComplexPlus ⋙ cohom G r ⟶ cohom F q)

variable {A U : CochainComplex C ℕ} {Z V : CochainComplex B ℕ}
  {f : degreeDelay A ⟶ U} {g : U ⟶ A} {hfg : f ≫ g = 0}
  {i : degreeDelay Z ⟶ V} {p : V ⟶ Z} {hip : i ≫ p = 0}

/-- The boundary on the quotient is compatible with a map into the image
sequence whose kernel component is delayed from its quotient component. -/
theorem compare_delay
    (hS : (ShortComplex.mk f g hfg).ShortExact)
    (hT : (ShortComplex.mk i p hip).ShortExact)
    (hL : ((ShortComplex.mk f g hfg).map N).ShortExact)
    (φ : ShortComplex.mk i p hip ⟶ (ShortComplex.mk f g hfg).map N)
    (h : ∀ n, φ.τ₁.f (n+1) = φ.τ₃.f n) :
    let a := (derivedGroup G r).map φ.τ₃ ≫
      (cohom G r).map ((VectorSheafScalars.mapNonnegativeIso L).hom.app A) ≫ α.app (extend A)
    boundary G r hT (shiftDelayIso Z) ≫ a = a ≫ boundary F q hS (shiftDelayIso A) := by
  have hn := boundary_naturality hT hL φ G r (shiftDelayIso Z) (mappedShift L (shiftDelayIso A))
    (mappedShift_naturality L φ.τ₁ φ.τ₃ h)
  have ht := transport L hS (shiftDelayIso A) F q G r α hL
  dsimp only at ht ⊢
  rw [← Category.assoc, hn, Category.assoc, ht]
  simp only [Category.assoc]

end
end BinomialPowerSums.BoundaryCone
