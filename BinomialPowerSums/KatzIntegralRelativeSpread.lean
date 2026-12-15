import BinomialPowerSums.KatzIntegralRelative

/-!
# Spreading a relative cochain to the integral lattice

For each nonnegative component the affine isomorphism gives an algebraic
form, which is expressible in coordinate differentials over some finite
type order. A single order suffices because the cover has finitely many
faces. Negative components are zero.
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
    [IsClosedImmersion e] (he : e ≫ structureMap σ K = p) (m : ℤ)

private theorem eventually_relativeAt (t : Cell σ) (k : ℤ) (hk : m - deg t = k)
    (x : Sec (sequence p).X₃ k (⊤ ⊓ region e t.val)) :
    ∀ᶠ s : Finset K in atTop, ∃ y, relativeAt p e he s m t.prop y k = x := by
  cases k with
  | negSucc n =>
    have : Subsingleton (Sec (sequence p).X₃ (.negSucc n) (⊤ ⊓ region e t.val)) :=
      neg_sections (U := ⊤ ⊓ region e t.val) (KO p).X₃ (n := .negSucc n) (by omega)
    exact Eventually.of_forall fun _ => ⟨0,Subsingleton.elim _ _⟩
  | ofNat n =>
    have hn : (n:ℤ) + t.val.card = m+1 := by
      rw [degree_eq] at hk
      change m+1-t.val.card = (n:ℤ) at hk
      omega
    let P := topAtlas p e he
    let f := relIso p (affine_topRegion e t.prop) n
    have hw := KatzOrder.defined_form (n := n) (P.generate_coordinates t.prop) (f.inv x)
    filter_upwards [hw] with s hs
    let w : P.lattice s n t.val := ⟨f.inv x,(P.mem_lattice t.prop).mpr hs⟩
    refine ⟨Katz.single (F := P.presheaf s) (s := t.val) (n := n) m w,?_⟩
    change f.hom (((Katz.single (F := P.presheaf s) (s := t.val) (n := n) m w).val n :
      P.lattice s n t.val).val) = x
    rw [Katz.single_eq _ hn]
    exact ConcreteCategory.congr_hom f.inv_hom_id x

theorem eventually_toRow (x : Row (X:=TopCat.of Y) (cover e) (sequence p).X₃ m ⊤) :
    ∀ᶠ s : Finset K in atTop, ∃ y, toRow p e he s m y = x := by
  classical
  filter_upwards [eventually_all.mpr (fun t =>
    eventually_relativeAt p e he m t _ rfl (x t))] with s hs
  choose y hy using hs
  let z : Term ((topAtlas p e he).presheaf s) m :=
    fun t => if h : t.Nonempty then y ⟨t,h⟩ else 0
  refine ⟨z,funext fun t => ?_⟩
  change relativeAt p e he s m t.prop (z t.val) (m - deg t) = _
  dsimp only [z]
  rw [dif_pos t.prop]
  exact hy t

end
end BinomialPowerSums.KatzProjective
