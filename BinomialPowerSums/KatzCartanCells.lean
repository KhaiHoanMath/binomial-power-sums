import BinomialPowerSums.KatzCartanRows

/-! # Local terms in the absolute Čech differential

The spatial lift and the insertion of dz/z act on each integral
coordinate separately. The vertical differential of a spatial lift
contributes the local Lie derivative, and restriction to a face
contributes the change of splitting.
-/

namespace BinomialPowerSums.KatzProjective

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite ProjectivePolynomialChart
open KatzCech (Cell Cx Row Sec entry entry_self degree_eq deg meet mapRows d)
open KatzAbsolute KatzOrder Katz KaehlerLie ParameterCotangent RelativePeriodAlgebra
open KaehlerDifferential UniversalExterior
open KatzTwist (sign)
open scoped Differential
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] rationalParameter ProjectiveAtlas.lower
attribute [local instance 2500] AffineKatzOda.rationalTower
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
set_option maxRecDepth 6500
set_option synthInstance.maxHeartbeats 100000
local notation "K" => RatFunc ℚ

variable {σ : Type} [Fintype σ] [LinearOrder σ] {Y : Scheme.{0}}
  (p : Y ⟶ Spec (.of K)) (e : Y ⟶ projectiveSpace σ K) [IsClosedImmersion e]
  (he : e ≫ structureMap σ K = p) (s : Finset K) (m : ℤ)
  (L : ∀ t : Finset σ, t.Nonempty → Lift K ((topAtlas p e he).A t))
  (O : Operators ((topAtlas p e he).presheaf s))
  (hO : (topAtlas p e he).Formulas L s O)
  (x : Term ((topAtlas p e he).presheaf s) m)
  {t : Finset σ} (ht : t.Nonempty) {n : ℕ}

private def absUnit (n : ℕ) :
    AffineComparison.Abs ((topAtlas p e he).A t) n →+
      Sec (sequence p).X₂ n (⊤ ⊓ region e t) :=
  (absIso p (affine_topRegion e ht) n).hom.hom.toAddMonoidHom

/-- Spatial lift at one face. -/
def spatialCell (n : ℕ) : (topAtlas p e he).lattice s n t →+
    Sec (sequence p).X₂ n (⊤ ⊓ region e t) :=
  (absUnit p e he ht n).comp
    ((spatialSection (A := (topAtlas p e he).A t) (L t ht).P (L t ht).onBase n).toAddMonoidHom.comp
      ((topAtlas p e he).lattice s n t).subtype.toAddMonoidHom)

private def scaleBack (t : Finset σ) (n : ℕ) :
    (topAtlas p e he).lattice s n t →+ AffineComparison.Rel ((topAtlas p e he).A t) n where
  toFun x := (RatFunc.X : K)⁻¹ • x.val
  map_zero' := by rw [Submodule.coe_zero,smul_zero]
  map_add' a b := by rw [Submodule.coe_add,smul_add]

/-- Insertion of the logarithmic parameter form at one face. -/
def dzCell (n : ℕ) : (topAtlas p e he).lattice s n t →+
    Sec (sequence p).X₂ ((n+1:ℕ):ℤ) (⊤ ⊓ region e t) :=
  (absUnit p e he ht (n+1)).comp
    ((canonicalWedgeDz (A := (topAtlas p e he).A t) n).toAddMonoidHom.comp (scaleBack p e he s t n))

theorem spatialCell_entry (hn : (n:ℤ) + t.card = m+1) :
    entry (cover e) (sequence p).X₂ m ⊤ t (n:ℤ) (⊤ ⊓ region e t) (absRow p e he s m L x) =
      spatialCell p e he s L ht n ((x t).val n) :=
  entry_absRow p e he s m L x ht hn

theorem dzCell_entry (hn : (n:ℤ) + t.card = m+1) :
    entry (cover e) (sequence p).X₂ (m+1) ⊤ t ((n+1:ℕ):ℤ) (⊤ ⊓ region e t)
      (mapRows (cover e) (m+1) ⊤ (sequence p).f (kerRow p e he s m x)) =
      ((-1 : ℤ)^depth t) • dzCell p e he s ht n ((x t).val n) := by
  refine (KatzCech.entry_map (cover e) (m+1) ⊤ (sequence p).f t ((n:ℤ)+1) _
    le_rfl (kerRow p e he s m x)).trans ?_
  have h := entry_kerRow p e he s m x ht hn
  refine (congrArg (((sequence p).f.f ((n:ℤ)+1)).hom.app (op (⊤ ⊓ region e t))) h).trans ?_
  refine (KatzAbsolute.insert p (affine_topRegion e ht) n _).trans ?_
  change absUnit p e he ht (n+1) (canonicalWedgeDz (A := (topAtlas p e he).A t) n
    (((-1 : ℤ)^depth t) • scaleBack p e he s t n ((x t).val n))) = _
  rw [map_zsmul,map_zsmul]
  rfl

include hO in
private theorem scaleBack_lie (n : ℕ) (w : (topAtlas p e he).lattice s n t) :
    scaleBack p e he s t n (O.L t n w) = (L t ht).liePower n w.val := by
  change (RatFunc.X : K)⁻¹ • (O.L t n w).val = _
  rw [hO.lie t ht,euler_eq_smul,inv_smul_smul₀ RatFunc.X_ne_zero]
  rfl

include hO in
theorem spatialCell_d (n : ℕ) (w : (topAtlas p e he).lattice s n t) :
    ((sequence p).X₂.d n (n+1)).hom.app (op (⊤ ⊓ region e t)) (spatialCell p e he s L ht n w) =
      spatialCell p e he s L ht (n+1) (O.d t n w) + dzCell p e he s ht n (O.L t n w) := by
  refine (abs_d p (affine_topRegion e ht) n
    (spatialSection (A := (topAtlas p e he).A t) (L t ht).P (L t ht).onBase n w.val)).trans ?_
  let S := spatialSection (A := (topAtlas p e he).A t) (L t ht).P (L t ht).onBase
  change absUnit p e he ht (n+1) (deRhamDifferential (A := ℚ) n (S n w.val)) =
    absUnit p e he ht (n+1) (S (n+1) (O.d t n w).val) +
    absUnit p e he ht (n+1) (canonicalWedgeDz n (scaleBack p e he s t n (O.L t n w)))
  rw [hO.d,scaleBack_lie p e he s L O hO ht,← map_add]
  exact congrArg (absUnit p e he ht (n+1)) (spatial_derivative (L t ht) w.val)

omit [Fintype σ] [IsClosedImmersion e] in
theorem faceLe {i : σ} (t : Finset σ) :
    (⊤ : Y.Opens) ⊓ region e t ≤ ⊤ ⊓ region e (t.erase i) :=
  inf_le_inf_left _ (region_anti e (Finset.erase_subset i t))

theorem spatialCell_res_zero (i : σ) (hi : (t.erase i).Nonempty)
    (w : (topAtlas p e he).lattice s 0 (t.erase i)) :
    ((sequence p).X₂.X 0).obj.map (homOfLE (faceLe e (i := i) t)).op
        (spatialCell p e he s L hi 0 w) =
      spatialCell p e he s L ht 0 ((topAtlas p e he).restrict s 0 (Finset.erase_subset i t) w) := by
  refine (abs_res p (affine_topRegion e hi) (affine_topRegion e ht) (faceLe e (i := i) t) 0
    (spatialSection (A := (topAtlas p e he).A (t.erase i)) (L _ hi).P (L _ hi).onBase 0 w.val)).trans ?_
  exact congrArg (absUnit p e he ht 0)
    (pull_spatial_zero (L _ hi) (L _ ht) ((topAtlas p e he).res (Finset.erase_subset i t)) w.val)

include hO in
private theorem scaleBack_edge (i : σ) (hi : i ∈ t) (h : (t.erase i).Nonempty)
    (n : ℕ) (w : (topAtlas p e he).lattice s (n+1) (t.erase i)) :
    scaleBack p e he s t n (O.edge t i hi n w) =
      edge (L _ h) (L t ⟨i,hi⟩) ((topAtlas p e he).res (Finset.erase_subset i t)) n w.val := by
  change (RatFunc.X : K)⁻¹ • (O.edge t i hi n w).val = _
  rw [hO.edge t i hi h,inv_smul_smul₀ RatFunc.X_ne_zero]

include hO in
theorem spatialCell_res_succ (i : σ) (hi : i ∈ t) (h : (t.erase i).Nonempty)
    (n : ℕ) (w : (topAtlas p e he).lattice s (n+1) (t.erase i)) :
    ((sequence p).X₂.X ((n+1:ℕ):ℤ)).obj.map (homOfLE (faceLe e (i := i) t)).op
        (spatialCell p e he s L h (n+1) w) =
      spatialCell p e he s L ht (n+1)
        ((topAtlas p e he).restrict s (n+1) (Finset.erase_subset i t) w) +
      dzCell p e he s ht n (O.edge t i hi n w) := by
  let f := (topAtlas p e he).res (Finset.erase_subset i t)
  let S := spatialSection (A := (topAtlas p e he).A (t.erase i)) (L _ h).P (L _ h).onBase
  refine (abs_res p (affine_topRegion e h) (affine_topRegion e ht) (faceLe e (i := i) t)
    (n+1) (S (n+1) w.val)).trans ?_
  change absUnit p e he ht (n+1) (pullForm (f.restrictScalars ℚ) (n+1) (S (n+1) w.val)) =
    absUnit p e he ht (n+1) (spatialSection (L t ht).P (L t ht).onBase (n+1)
      (pullForm f (n+1) w.val)) +
    absUnit p e he ht (n+1) (canonicalWedgeDz n (scaleBack p e he s t n (O.edge t i hi n w)))
  rw [scaleBack_edge p e he s L O hO i hi h,← map_add]
  exact congrArg (absUnit p e he ht (n+1)) (pull_spatial_succ (L _ h) (L _ ht) f w.val)

end
end BinomialPowerSums.KatzProjective
