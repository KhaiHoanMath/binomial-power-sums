import BinomialPowerSums.KatzIntegralRelative
import BinomialPowerSums.KatzCechEntries
import BinomialPowerSums.KatzOrderOperators

/-!
# Compatibility of the integral and rational total differentials

The affine identifications send every integral face restriction to the
corresponding sheaf restriction, including the zero source at the empty
face. They also preserve the exterior differential and scalar action.
-/

namespace BinomialPowerSums.KatzProjective
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Filter
open ProjectivePolynomialChart KatzAbsolute KatzCech Katz
open GeometricObstruction.Ramified.Arithmetic PeriodSubquotient RelativePeriodAlgebra

attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] rationalParameter
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 6000

local notation "K" => RatFunc ℚ
variable {σ : Type} [Fintype σ] [LinearOrder σ]
    {Y : Scheme.{0}} (p : Y ⟶ Spec (.of K)) (e : Y ⟶ projectiveSpace σ K)
    [IsClosedImmersion e] (he : e ≫ structureMap σ K = p)

variable (s : Finset K) (m : ℤ)

private instance : CochainComplex.IsStrictlyGE (sequence p).X₃ 0 :=
  inferInstanceAs (CochainComplex.IsStrictlyGE
    ((KO p).X₃.extend ComplexShape.embeddingUpNat) 0)

def liftRelative {t : Finset σ} (ht : t.Nonempty) (n : ℕ) :
    (((topAtlas p e he).presheaf s n).M t) →+
      Sec (sequence p).X₃ (n:ℤ) (⊤ ⊓ region e t) where
  toFun x := (relIso p (affine_topRegion e ht) n).hom x.val
  map_zero' := map_zero (relIso p (affine_topRegion e ht) n).hom.hom
  map_add' := fun x y => map_add (relIso p (affine_topRegion e ht) n).hom.hom x.val y.val

private abbrev smulTerm {T : Type} [CommRing T] {τ : Type} (F : ℕ → KatzCoherent.Presheaf τ T) (m : ℤ) :
    SMul T (Term F m) := inferInstance

private instance : SMul (orderRing s) (Term ((topAtlas p e he).presheaf s) m) :=
  smulTerm _ _

theorem toRow_smul (c : orderRing s) (x : Term ((topAtlas p e he).presheaf s) m) :
    toRow p e he s m (c • x) =
      mapRows (cover e) m ⊤ (KatzAbsolute.scalar p c.val) (toRow p e he s m x) := by
  apply row_ext (cover e) (sequence p).X₃ m ⊤
  intro t ht n hn
  erw [entry_toRow p e he s m _ ht hn,
    entry_map (cover e) m ⊤ (KatzAbsolute.scalar p c.val) t n (⊤ ⊓ region e t) le_rfl,
    entry_toRow p e he s m _ ht hn]
  exact (rel_scalar p (affine_topRegion e ht) c.val n ((x t).val n).val).symm

theorem entry_toRow_res (x : Term ((topAtlas p e he).presheaf s) m) {u t : Finset σ}
    (ht : t.Nonempty) (h : u ⊆ t) {n : ℕ} (hn : (n:ℤ) + u.card = m+1) :
    entry (cover e) (sequence p).X₃ m ⊤ u n (⊤ ⊓ region e t) (toRow p e he s m x) =
      liftRelative p e he s ht n
        (((topAtlas p e he).presheaf s n).res h ((x u).val n)) := by
  by_cases hu : u.Nonempty
  · rw [← entry_restrict (cover e) (sequence p).X₃ m ⊤ u n
      (W:=⊤ ⊓ region e u) le_rfl (inf_le_inf_left _ (region_anti e h)),
      entry_toRow p e he s m x hu hn]
    exact rel_res p (affine_topRegion e hu) (affine_topRegion e ht)
      (inf_le_inf_left _ (region_anti e h)) n ((x u).val n).val
  · have hx : (x u).val n = 0 :=
      Subtype.ext ((topAtlas p e he).empty_eq_zero hu _)
    rw [hx,map_zero,map_zero,Finset.not_nonempty_iff_eq_empty.mp hu,entry_empty]

theorem toRow_hor (x : Term ((topAtlas p e he).presheaf s) m) :
    toRow p e he s (m+1) (Operators.hor ((topAtlas p e he).presheaf s) m x) =
      horizontal (cover e) (sequence p).X₃ m ⊤ (toRow p e he s m x) := by
  apply row_ext (cover e) (sequence p).X₃ (m+1) ⊤
  intro t ht n hn
  erw [entry_toRow p e he s (m+1) _ ht hn,
    entry_hor_attach (cover e) (sequence p).X₃ m ⊤ t (⊤ ⊓ region e t) le_rfl n hn]
  change liftRelative p e he s ht n
    ((Operators.hor ((topAtlas p e he).presheaf s) m x t).val n) = _
  rw [Operators.hor_apply x hn,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hi := Finset.card_erase_add_one i.prop
  rw [map_zsmul,entry_toRow_res p e he s m x ht (Finset.erase_subset i.val t) (by omega)]

variable (L : ∀ t : Finset σ, t.Nonempty → KaehlerLie.Lift K ((topAtlas p e he).A t))
  (O : Operators ((topAtlas p e he).presheaf s)) (hO : (topAtlas p e he).Formulas L s O)

include hO in
theorem liftRelative_d {t : Finset σ} (ht : t.Nonempty) (n : ℕ)
    (x : ((topAtlas p e he).presheaf s n).M t) :
    liftRelative p e he s ht (n+1) (O.d t n x) =
      ((sequence p).X₃.d n ((n+1:ℕ):ℤ)).hom.app (op (⊤ ⊓ region e t))
        (liftRelative p e he s ht n x) := by
  change (relIso p (affine_topRegion e ht) (n+1)).hom (O.d t n x).val = _
  rw [hO.d]
  exact (rel_d p (affine_topRegion e ht) n x.val).symm

include hO in
theorem toRow_vert (x : Term ((topAtlas p e he).presheaf s) m) :
    toRow p e he s (m+1) (fun t => O.vert m t (x t)) =
      vertical (cover e) (sequence p).X₃ m ⊤ (toRow p e he s m x) := by
  apply row_ext (cover e) (sequence p).X₃ (m+1) ⊤
  intro t ht n hn
  erw [entry_toRow p e he s (m+1) _ ht hn]
  change liftRelative p e he s ht n ((O.vert m t (x t)).val n) = _
  cases n with
  | zero =>
    erw [O.vert_zero (x t) (by omega), map_zero,
      entry_vert_zero (cover e) (sequence p).X₃ m ⊤ t (⊤ ⊓ region e t) le_rfl (by omega)]
  | succ n =>
    erw [O.vert_succ (n:=n) (x t) (by omega),map_zsmul,
      liftRelative_d p e he s L O hO ht n,
      entry_vert_succ (cover e) (sequence p).X₃ m ⊤ t (⊤ ⊓ region e t) le_rfl n (by omega),
      entry_toRow p e he s m x ht (n:=n) (by omega)]
    rfl

include hO in
theorem toRow_diff (x : Term ((topAtlas p e he).presheaf s) m) :
    toRow p e he s (m+1) (O.diff m x) =
      d (cover e) (sequence p).X₃ m ⊤ (toRow p e he s m x) := by
  change toRow p e he s (m+1)
    (Operators.hor ((topAtlas p e he).presheaf s) m x + fun t => O.vert m t (x t)) = _
  rw [map_add,toRow_hor,toRow_vert p e he s m L O hO x]
  rfl

end
end BinomialPowerSums.KatzProjective
