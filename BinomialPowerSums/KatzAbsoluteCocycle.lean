import BinomialPowerSums.VectorSheafBoundedCycles
import BinomialPowerSums.HypercohomologyCone
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# The connecting map on sections, without a global splitting

For a closed relative cochain, lift it to an absolute cochain b. If
d b = f a where a lies in the shifted kernel, the pair (-a,b) is closed
in the mapping cone. Its two projections give the original class and
its derivative. We work directly with the derived-sections unit, so no
hypothesis of acyclicity or global splitting enters this formula.
-/

namespace BinomialPowerSums.KatzAbsolute
open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive
open CochainComplex CochainComplex.mappingCone
open DerivedOpenDirectImage VectorSheafScalars
noncomputable section
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
set_option maxRecDepth 5000

section Modules
variable (M : CochainComplex (ModuleCat.{0} ℚ) ℤ) (q : ℤ)

/-- The categorical cycles identified with the kernel of the displayed
differential. -/
def cyclesIso : ModuleCat.of ℚ (LinearMap.ker (M.d q (q+1)).hom) ≅ M.cycles q :=
  (M.sc' (q-1) q (q+1)).moduleCatCyclesIso.symm ≪≫
    (M.cyclesIsoSc' (q-1) q (q+1) ((ComplexShape.up ℤ).prev_eq' (by
      change q-1+1 = q
      omega)) ((ComplexShape.up ℤ).next_eq' rfl)).symm

theorem cyclesIso_i (x : LinearMap.ker (M.d q (q+1)).hom) :
    M.iCycles q ((cyclesIso M q).hom x) = x.val := by
  let S := M.sc' (q-1) q (q+1)
  have h : (cyclesIso M q).hom ≫ M.iCycles q = S.moduleCatLeftHomologyData.i := by
    rw [cyclesIso, Iso.trans_hom, Iso.symm_hom, Iso.symm_hom, Category.assoc,
      HomologicalComplex.cyclesIsoSc'_inv_iCycles, ShortComplex.moduleCatCyclesIso_inv_iCycles]
  exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h) x

end Modules

variable {T : TopCat.{0}}
abbrev CxQ (T : TopCat.{0}) := CochainComplex (Sh ℚ T) ℤ
abbrev Γ (T : TopCat.{0}) := sections ℚ T
abbrev Γc (T : TopCat.{0}) := (Γ T).mapHomologicalComplex (.up ℤ)
abbrev global (A : CxQ T) := (Γc T).obj A
abbrev input (A : CxQ T) [A.IsStrictlyGE 0] : CochainComplex.Plus (Sh ℚ T) :=
  ⟨A, ⟨0, inferInstance⟩⟩

theorem class_natural {A B : CochainComplex.Plus (Sh ℚ T)} (f : A ⟶ B) (q : ℤ)
    (x : (sectionsZ A).cycles q) (y : (sectionsZ B).cycles q)
    (h : (Γ T).map (f.hom.f q) ((sectionsZ A).iCycles q x) = (sectionsZ B).iCycles q y) :
    (derived ℚ T q).map f (classZ A q x) = classZ B q y := by
  let g := (Γc T).map f.hom
  have hi : HomologicalComplex.cyclesMap g q x = y := by
    apply (ModuleCat.mono_iff_injective ((sectionsZ B).iCycles q)).mp inferInstance
    change (HomologicalComplex.cyclesMap g q ≫ (sectionsZ B).iCycles q) x = _
    rw [HomologicalComplex.cyclesMap_i]
    exact h
  have hn : classZ A q ≫ (derived ℚ T q).map f =
      HomologicalComplex.cyclesMap g q ≫ classZ B q := by
    rw [classZ, classZ, Category.assoc, ← (VectorSheafScalars.comparison ℚ T q).naturality,
      ← Category.assoc]
    exact congrArg (· ≫ (VectorSheafScalars.comparison ℚ T q).app B)
      (HomologicalComplex.homologyπ_naturality _ _)
  change (classZ A q ≫ (derived ℚ T q).map f) x = _
  rw [hn]
  exact congrArg (classZ B q) hi

variable (S : ShortComplex (CxQ T)) (e : S.X₁⟦(1 : ℤ)⟧ ≅ S.X₃) (q : ℤ)
  (a : (global S.X₁).X (q+1)) (b : (global S.X₂).X q)

/-- The ordinary mapping cone cocycle underlying the boundary. -/
def pair : (global (mappingCone S.f)).X q :=
  (Γ T).map ((inr S.f).f q) b - (Γ T).map ((inl S.f).v (q+1) q (by omega)) a

private theorem pair_closed (ha : (global S.X₁).d (q+1) (q+1+1) a = 0)
    (hb : (global S.X₂).d q (q+1) b = (Γ T).map (S.f.f (q+1)) a) :
    (global (mappingCone S.f)).d q (q+1) (pair S q a b) = 0 := by
  change (Γ T).map ((mappingCone S.f).d q (q+1)) _ = 0
  erw [pair, map_sub, ← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply
    ((Γ T).map ((inl S.f).v (q+1) q _)), ← Functor.map_comp, ← Functor.map_comp,
    inr_f_d, inl_v_d S.f _ _ (q+1+1) _ (by omega), Functor.map_comp, Functor.map_sub,
    Functor.map_comp, Functor.map_comp]
  let r := (Γ T).map ((inr S.f).f (q+1))
  let l := (Γ T).map ((inl S.f).v (q+1+1) (q+1) (by omega))
  change r ((global S.X₂).d q (q+1) b) -
    (r ((Γ T).map (S.f.f (q+1)) a) - l ((global S.X₁).d (q+1) (q+1+1) a)) = 0
  rw [ha, hb, map_zero, sub_zero, sub_self]

private theorem pair_proj :
    (Γ T).map ((descShortComplex S).f q) (pair S q a b) = (Γ T).map (S.g.f q) b := by
  erw [pair, map_sub, ← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply
    ((Γ T).map ((inl S.f).v (q+1) q _)), ← Functor.map_comp, ← Functor.map_comp,
    inr_f_descShortComplex_f, inl_v_descShortComplex_f, Functor.map_zero]
  exact sub_zero _

private theorem pair_leg :
    (Γ T).map (((triangle S.f).mor₃ ≫ e.hom).f q) (pair S q a b) =
      (Γ T).map (e.hom.f q) a := by
  have hid : (inl S.f).v (q+1) q (by omega) ≫ (triangle S.f).mor₃.f q =
      -(𝟙 (S.X₁.X (q+1))) := by
    rw [inl_v_triangle_mor₃_f]
    rfl
  rw [HomologicalComplex.comp_f, Functor.map_comp, ConcreteCategory.comp_apply]
  apply congrArg ((Γ T).map (e.hom.f q))
  erw [pair, map_sub, ← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply
    ((Γ T).map ((inl S.f).v (q+1) q _)), ← Functor.map_comp, ← Functor.map_comp,
    inr_f_triangle_mor₃_f, hid, Functor.map_zero, Functor.map_neg, (Γ T).map_id]
  exact (zero_sub (-a)).trans (neg_neg a)

variable [S.X₁.IsStrictlyGE 0] [S.X₂.IsStrictlyGE 0] [S.X₃.IsStrictlyGE 0]

abbrev coneInput : CochainComplex.Plus (Sh ℚ T) :=
  ⟨mappingCone S.f, ⟨-1, isStrictlyGE_mappingCone S.f 0 0 (-1)⟩⟩

def proj : coneInput S ⟶ input S.X₃ := ObjectProperty.homMk (descShortComplex S)
def leg : coneInput S ⟶ input S.X₃ := ObjectProperty.homMk ((triangle S.f).mor₃ ≫ e.hom)

/-- The sign of the boundary is fixed by the negative projection in
the cone triangle. The formula works on any pair of global cycles with
an absolute lift, regardless of whether all cycles admit such lifts. -/
theorem cocycle_formula
    (d : (derived ℚ T q).obj (input S.X₃) ⟶ (derived ℚ T q).obj (input S.X₃))
    (hd : (derived ℚ T q).map (proj S) ≫ d = (derived ℚ T q).map (leg S e))
    (x y : (global S.X₃).cycles q)
    (ha : (global S.X₁).d (q+1) (q+1+1) a = 0)
    (hb : (global S.X₂).d q (q+1) b = (Γ T).map (S.f.f (q+1)) a)
    (hx : (Γ T).map (S.g.f q) b = (global S.X₃).iCycles q x)
    (hy : (Γ T).map (e.hom.f q) a = (global S.X₃).iCycles q y) :
    d (classZ (input S.X₃) q x) = classZ (input S.X₃) q y := by
  let M := global (mappingCone S.f)
  let z := (cyclesIso M q).hom ⟨pair S q a b, pair_closed S q a b ha hb⟩
  have hz : M.iCycles q z = pair S q a b := cyclesIso_i M q _
  have hp : (derived ℚ T q).map (proj S) (classZ (coneInput S) q z) =
      classZ (input S.X₃) q x :=
    class_natural (proj S) q z x (by
      change (Γ T).map ((descShortComplex S).f q) (M.iCycles q z) = _
      rw [hz, pair_proj]
      exact hx)
  rw [← hp]
  change ((derived ℚ T q).map (proj S) ≫ d) _ = _
  rw [hd]
  apply class_natural
  change (Γ T).map (((triangle S.f).mor₃ ≫ e.hom).f q) (M.iCycles q z) = _
  rw [hz, pair_leg]
  exact hy

end
end BinomialPowerSums.KatzAbsolute
