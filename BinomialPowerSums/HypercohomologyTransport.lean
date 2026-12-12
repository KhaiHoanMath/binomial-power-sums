import BinomialPowerSums.HypercohomologyConeMap
import BinomialPowerSums.VectorSheafHypercohomology

/-! # A comparison for termwise images of short exact sequences

The canonical shifted-kernel identification for a termwise image is
obtained by commuting the additive functor with extension by zero
and with the integer shift by one. This gives compatibility of the
two connecting maps whenever the image sequence is exact.
-/

namespace BinomialPowerSums.BoundaryCone
open CategoryTheory CategoryTheory.Limits CochainComplex HypercohomologyExact VectorSheafScalars
noncomputable section
variable {C B D : Type*} [Category* C] [Category* B] [Category* D]
  [Abelian C] [Abelian B] [Abelian D]
set_option backward.isDefEq.respectTransparency false
variable (L : C ⥤ B) [L.Additive]
local notation "N" => L.mapHomologicalComplex (ComplexShape.up ℕ)
local notation "M" => L.mapHomologicalComplex (ComplexShape.up ℤ)

/-- Extension by zero after applying L agrees with application of L after
extension by zero. -/
def extensionIso (A : CochainComplex C ℕ) :
    (((N).obj A).extend emb) ≅ (M).obj (A.extend emb) :=
  (CochainComplex.Plus.ι B).mapIso ((mapNonnegativeIso L).app A)

/-- The shifted-kernel identification after applying L termwise. -/
def mappedShift {A Z : CochainComplex C ℕ}
    (e : (A.extend emb)⟦(1:ℤ)⟧ ≅ Z.extend emb) :
    (((N).obj A).extend emb)⟦(1:ℤ)⟧ ≅ ((N).obj Z).extend emb :=
  (CategoryTheory.shiftFunctor _ (1:ℤ)).mapIso (extensionIso L A) ≪≫
    (((M).commShiftIso (1:ℤ)).app _).symm ≪≫ (M).mapIso e ≪≫ (extensionIso L Z).symm

variable (S : ShortComplex (CochainComplex C ℕ))

private def extensionMap :
    (S.map N).map (emb.extendFunctor B) ⟶ (S.map (emb.extendFunctor C)).map M :=
  ShortComplex.homMk (extensionIso L S.X₁).hom (extensionIso L S.X₂).hom
    (extensionIso L S.X₃).hom
    (congrArg (CochainComplex.Plus.ι B).map ((mapNonnegativeIso L).hom.naturality S.f)).symm
    (congrArg (CochainComplex.Plus.ι B).map ((mapNonnegativeIso L).hom.naturality S.g)).symm

variable [HasDerivedCategory C] [HasDerivedCategory B] [HasDerivedCategory D]
  [EnoughInjectives C] [EnoughInjectives B]
variable {S} (hS : S.ShortExact)
  (e : (S.X₁.extend emb)⟦(1:ℤ)⟧ ≅ S.X₃.extend emb)
  (F : C ⥤ D) [F.Additive] (q : ℤ)
  (G : B ⥤ D) [G.Additive] (r : ℤ)
  (α : L.mapCochainComplexPlus ⋙ cohom G r ⟶ cohom F q)

/-- An endomorphism induced by a shifted exact sequence is natural
with respect to comparison on the termwise images. -/
theorem transport (hT : (S.map N).ShortExact) :
    let a := (cohom G r).map ((mapNonnegativeIso L).hom.app S.X₃) ≫ α.app (extend S.X₃)
    boundary G r hT (mappedShift L e) ≫ a = a ≫ boundary F q hS e := by
  refine compare_map hS e F q hT (mappedShift L e) G r L α (extensionMap L S) ?_
  change (mappedShift L e).hom ≫ (extensionIso L S.X₃).hom =
    (extensionIso L S.X₁).hom⟦(1:ℤ)⟧' ≫
    ((M).commShiftIso (1:ℤ)).inv.app (S.X₁.extend emb) ≫ (M).map e.hom
  simp only [mappedShift, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Iso.app_inv,
    Category.assoc, Iso.inv_hom_id, Category.comp_id]

end
end BinomialPowerSums.BoundaryCone
