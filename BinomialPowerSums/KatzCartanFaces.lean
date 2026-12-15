import BinomialPowerSums.KatzCartanCells
import BinomialPowerSums.KatzCechEntries

/-! # The horizontal term of the differential of a spatial lift

Each face restriction contributes its relative restriction and one
coefficient of dz. The empty face has zero source lattice, including
for the correction term.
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

private theorem read_face (hn : (n:ℤ) + t.card = m+1+1)
    (i : t) (h : (t.erase i.val).Nonempty) :
    entry (cover e) (sequence p).X₂ m ⊤ (t.erase i.val) n (⊤ ⊓ region e t)
        (absRow p e he s m L x) =
      ((sequence p).X₂.X n).obj.map (homOfLE (faceLe e (i := i.val) t)).op
        (spatialCell p e he s L h n ((x (t.erase i.val)).val n)) := by
  have hc := Finset.card_erase_add_one i.prop
  have hk : (n:ℤ) + (t.erase i.val).card = m+1 := by omega
  rw [← spatialCell_entry p e he s m L x h hk]
  exact (KatzCech.entry_restrict (cover e) (sequence p).X₂ m ⊤ (t.erase i.val) n
    le_rfl (faceLe e (i := i.val) t) (absRow p e he s m L x)).symm

private theorem empty_face (n : ℕ) (i : t) (h : ¬ (t.erase i.val).Nonempty) :
    entry (cover e) (sequence p).X₂ m ⊤ (t.erase i.val) n (⊤ ⊓ region e t)
      (absRow p e he s m L x) = 0 := by
  rw [Finset.not_nonempty_iff_eq_empty.mp h,KatzCech.entry_empty]

private theorem empty_value (n : ℕ) (i : t) (h : ¬ (t.erase i.val).Nonempty) :
    (x (t.erase i.val)).val n = 0 :=
  Subtype.ext ((topAtlas p e he).empty_eq_zero h ((x (t.erase i.val)).val n))

theorem face_zero (hn : (0:ℤ) + t.card = m+1+1) (i : t) :
    entry (cover e) (sequence p).X₂ m ⊤ (t.erase i.val) (0:ℕ) (⊤ ⊓ region e t)
        (absRow p e he s m L x) =
      spatialCell p e he s L ht 0 (((topAtlas p e he).presheaf s 0).res
        (Finset.erase_subset i.val t) ((x (t.erase i.val)).val 0)) := by
  by_cases h : (t.erase i.val).Nonempty
  · exact (read_face p e he s m L x (n := 0) hn i h).trans
      (spatialCell_res_zero p e he s L ht i.val h _)
  · rw [empty_face p e he s m L x 0 i h, empty_value p e he s m x 0 i h,map_zero,map_zero]

include hO in
theorem face_succ (hn : ((n+1:ℕ):ℤ) + t.card = m+1+1) (i : t) :
    entry (cover e) (sequence p).X₂ m ⊤ (t.erase i.val) ((n+1:ℕ):ℤ) (⊤ ⊓ region e t)
        (absRow p e he s m L x) =
      spatialCell p e he s L ht (n+1) (((topAtlas p e he).presheaf s (n+1)).res
        (Finset.erase_subset i.val t) ((x (t.erase i.val)).val (n+1))) +
      dzCell p e he s ht n (O.edge t i.val i.prop n ((x (t.erase i.val)).val (n+1))) := by
  by_cases h : (t.erase i.val).Nonempty
  · exact (read_face p e he s m L x hn i h).trans
      (spatialCell_res_succ p e he s L O hO ht i.val i.prop h n _)
  · rw [empty_face p e he s m L x (n+1) i h,empty_value p e he s m x (n+1) i h,
      map_zero,map_zero,map_zero,map_zero,add_zero]

theorem horizontal_zero (hn : (0:ℤ) + t.card = m+1+1) :
    entry (cover e) (sequence p).X₂ (m+1) ⊤ t (0:ℕ) (⊤ ⊓ region e t)
        (KatzCech.horizontal (cover e) (sequence p).X₂ m ⊤ (absRow p e he s m L x)) =
      spatialCell p e he s L ht 0 ((Operators.hor _ m x t).val 0) := by
  refine (KatzCech.entry_hor_attach (cover e) (sequence p).X₂ m ⊤ t (⊤ ⊓ region e t)
    le_rfl 0 hn _).trans ?_
  rw [Operators.hor_apply x (n := 0) hn,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [face_zero p e he s m L x ht hn i,map_zsmul]

def edgeSum (t : Finset σ) (n : ℕ) : (topAtlas p e he).lattice s n t :=
  ∑ i ∈ t.attach, sign t i.val • O.edge t i.val i.prop n ((x (t.erase i.val)).val (n+1))

include hO in
theorem horizontal_succ (hn : ((n+1:ℕ):ℤ) + t.card = m+1+1) :
    entry (cover e) (sequence p).X₂ (m+1) ⊤ t ((n+1:ℕ):ℤ) (⊤ ⊓ region e t)
        (KatzCech.horizontal (cover e) (sequence p).X₂ m ⊤ (absRow p e he s m L x)) =
      spatialCell p e he s L ht (n+1) ((Operators.hor _ m x t).val (n+1)) +
        dzCell p e he s ht n (edgeSum p e he s m O x t n) := by
  refine (KatzCech.entry_hor_attach (cover e) (sequence p).X₂ m ⊤ t (⊤ ⊓ region e t)
    le_rfl (n+1) hn _).trans ?_
  rw [Operators.hor_apply x hn,map_sum,edgeSum,map_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [face_succ p e he s m L O hO x ht hn i,smul_add,map_zsmul]
  exact congrArg (_ + ·) (map_zsmul (dzCell p e he s ht n) (sign t i.val) _).symm

end
end BinomialPowerSums.KatzProjective
