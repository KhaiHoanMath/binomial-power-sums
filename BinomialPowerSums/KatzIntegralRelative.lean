import BinomialPowerSums.KatzCechQuasiIso
import BinomialPowerSums.KatzAbsoluteFormula
import BinomialPowerSums.KatzOrderPresheaf
import BinomialPowerSums.KatzIntegralTotal
import BinomialPowerSums.KatzTwistAtlas

/-!
# Integral cochains inside the relative Čech total

For the projective atlas the integral lattice consists of actual relative
forms. Its inclusion in the Čech resolution is the genuine sheafification
map on the affine intersections of the standard cover.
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

omit [Fintype σ] [LinearOrder σ] in
theorem affine_topRegion {t : Finset σ} (ht : t.Nonempty) :
    IsAffineOpen ((⊤ : Y.Opens) ⊓ region e t) := by
  rw [top_inf_eq]
  exact isAffine_region e t ht


variable (s : Finset K) (m : ℤ)

/-- On a nonempty face, the homogeneous part of nonnegative degree maps
to sections by the relative unit of sheafification. -/
def relativeAt {t : Finset σ} (ht : t.Nonempty) (x : Fiber ((topAtlas p e he).presheaf s) m t) :
    ∀ k : ℤ, Sec (sequence p).X₃ k (⊤ ⊓ region e t)
  | .ofNat n => (relIso p (affine_topRegion e ht) n).hom (x.val n).val
  | .negSucc _ => 0

theorem relativeAt_zero {t : Finset σ} (ht : t.Nonempty) (k : ℤ) :
    relativeAt p e he s m ht 0 k = 0 := by
  cases k with
  | ofNat n => exact map_zero (relIso p (affine_topRegion e ht) n).hom.hom
  | negSucc n => rfl

theorem relativeAt_add {t : Finset σ} (ht : t.Nonempty)
    (x y : Fiber ((topAtlas p e he).presheaf s) m t) (k : ℤ) :
    relativeAt p e he s m ht (x+y) k = relativeAt p e he s m ht x k +
        relativeAt p e he s m ht y k := by
  cases k with
  | ofNat n => exact map_add (relIso p (affine_topRegion e ht) n).hom.hom (x.val n).val (y.val n).val
  | negSucc n => exact (zero_add _).symm

def toRow : Term ((topAtlas p e he).presheaf s) m →+ Row (X:=TopCat.of Y) (cover e) (sequence p).X₃ m ⊤ where
  toFun x t := relativeAt p e he s m t.prop (x t.val) (m - deg t)
  map_zero' := funext fun t => relativeAt_zero p e he s m t.prop _
  map_add' x y := funext fun t => relativeAt_add p e he s m t.prop (x t.val) (y t.val) _

theorem entry_toRow_int (x : Term ((topAtlas p e he).presheaf s) m) (t : Cell σ)
    {k : ℤ} (hk : m - deg t = k) :
    entry (cover e) (sequence p).X₃ m ⊤ t.val k (⊤ ⊓ region e t.val) (toRow p e he s m x) =
      relativeAt p e he s m t.prop (x t.val) k := by
  subst k
  exact entry_self (cover e) (sequence p).X₃ m ⊤ t _

theorem entry_toRow (x : Term ((topAtlas p e he).presheaf s) m) {t : Finset σ} (ht : t.Nonempty)
    {n : ℕ} (hn : (n:ℤ) + t.card = m+1) :
    entry (cover e) (sequence p).X₃ m ⊤ t (n:ℤ) (⊤ ⊓ region e t) (toRow p e he s m x) =
      (relIso p (affine_topRegion e ht) n).hom ((x t).val n).val := by
  exact entry_toRow_int p e he s m x ⟨t,ht⟩ (k:=n)
    ((degree_eq m ⟨t,ht⟩).trans (by dsimp; omega))

theorem toRow_injective : Function.Injective (toRow p e he s m) := by
  intro x y h
  apply term_ext
  intro t n hn
  apply Subtype.ext
  by_cases ht : t.Nonempty
  · have heq := entry_toRow p e he s m x ht hn
    rw [h,entry_toRow p e he s m y ht hn] at heq
    exact (ModuleCat.mono_iff_injective (relIso p (affine_topRegion e ht) n).hom).mp
      inferInstance heq.symm
  · exact ((topAtlas p e he).empty_eq_zero ht ((x t).val n)).trans ((topAtlas p e he).empty_eq_zero ht ((y t).val n)).symm

end
end BinomialPowerSums.KatzProjective
