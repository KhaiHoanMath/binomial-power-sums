import BinomialPowerSums.KatzIntegralRelativeSpread
import BinomialPowerSums.KatzOrderDenominators
import BinomialPowerSums.KatzIntegralRelativeDiff

/-!
# Clearing denominators on a fixed Čech lattice

Assume that the order contains the rational parameter. A rational form
on each affine intersection has a denominator in this same order. Every
multiple of that denominator also works. Multiplication over the finitely
many nonempty faces then clears a total cochain without enlarging the order.
-/

namespace BinomialPowerSums.KatzProjective
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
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
    (s : Finset K) (m : ℤ)

variable (hs : RatFunc.X ∈ orderRing s)
include hs

private theorem clear_relativeAt (t : Cell σ) (k : ℤ) (hk : m - deg t = k)
    (x : Sec (sequence p).X₃ k (⊤ ⊓ region e t.val)) :
    ∃ c : orderRing s, c.val ≠ 0 ∧ ∀ d : orderRing s, c ∣ d → ∃ y,
      relativeAt p e he s m t.prop y k =
        ((KatzAbsolute.scalar p d.val).f k).hom.app (op (⊤ ⊓ region e t.val)) x := by
  cases k with
  | negSucc n =>
    have : Subsingleton (Sec (sequence p).X₃ (.negSucc n) (⊤ ⊓ region e t.val)) :=
      neg_sections (U := ⊤ ⊓ region e t.val) (KO p).X₃ (n := .negSucc n) (by omega)
    exact ⟨1,one_ne_zero,fun _ _ => ⟨0,Subsingleton.elim _ _⟩⟩
  | ofNat n =>
    have hn : (n:ℤ) + t.val.card = m+1 := by
      rw [degree_eq] at hk
      change m+1-t.val.card = (n:ℤ) at hk
      omega
    let P := topAtlas p e he
    let f := relIso p (affine_topRegion e t.prop) n
    let w : AffineComparison.Rel (P.A t.val) n := f.inv x
    obtain ⟨c,hc,hw⟩ := P.lattice_denominator hs t.prop w
    refine ⟨c,hc,?_⟩
    intro d hd
    have hdw : d.val • w ∈ P.lattice s n t.val := by
      obtain ⟨b,rfl⟩ := hd
      change (c.val * b.val) • w ∈ P.lattice s n t.val
      rw [mul_comm,mul_smul]
      exact (P.lattice s n t.val).smul_mem b hw
    let y : P.lattice s n t.val := ⟨d.val • w,hdw⟩
    refine ⟨Katz.single (F:=P.presheaf s) (s:=t.val) (n:=n) m y,?_⟩
    change f.hom (((Katz.single (F:=P.presheaf s) (s:=t.val) (n:=n) m y).val n :
      P.lattice s n t.val).val) = _
    rw [Katz.single_eq _ hn]
    have hx : f.hom w = x := ConcreteCategory.congr_hom f.inv_hom_id x
    exact (rel_scalar p (affine_topRegion e t.prop) d.val n w).symm.trans
      (congrArg (((KatzAbsolute.scalar p d.val).f n).hom.app (op (⊤ ⊓ region e t.val))) hx)

/-- The fixed integral cochains span all the rational cochains after
allowing division by nonzero elements of the prescribed order. -/
theorem clear_toRow (x : Row (X:=TopCat.of Y) (cover e) (sequence p).X₃ m ⊤) :
    ∃ c : orderRing s, c.val ≠ 0 ∧ ∃ y,
      toRow p e he s m y = mapRows (cover e) m ⊤ (KatzAbsolute.scalar p c.val) x := by
  classical
  choose c hc hrow using fun t => clear_relativeAt p e he s m hs t _ rfl (x t)
  let d := ∏ t, c t
  have hd : d ≠ 0 := Finset.prod_ne_zero_iff.mpr fun t _ h => hc t (congrArg Subtype.val h)
  have hd' (t : Cell σ) : c t ∣ d := Finset.dvd_prod_of_mem _ (Finset.mem_univ t)
  choose y hy using fun t => hrow t d (hd' t)
  let z : Term ((topAtlas p e he).presheaf s) m :=
    fun t => if h : t.Nonempty then y ⟨t,h⟩ else 0
  refine ⟨d,fun h => hd (Subtype.ext h),z,funext fun t => ?_⟩
  change relativeAt p e he s m t.prop (z t.val) (m - deg t) = _
  dsimp only [z]
  rw [dif_pos t.prop]
  exact hy t

/-- Clearing denominators preserves the cocycle condition since scalar
multiplication is a cochain map and the comparison is injective. -/
theorem clear_cycle
    (L : ∀ t : Finset σ, t.Nonempty → KaehlerLie.Lift K ((topAtlas p e he).A t))
    (O : Operators ((topAtlas p e he).presheaf s)) (hO : (topAtlas p e he).Formulas L s O)
    (x : Row (X:=TopCat.of Y) (cover e) (sequence p).X₃ m ⊤)
    (hx : d (cover e) (sequence p).X₃ m ⊤ x = 0) :
    ∃ c : orderRing s, c.val ≠ 0 ∧ ∃ y, O.diff m y = 0 ∧
      toRow p e he s m y = mapRows (cover e) m ⊤ (KatzAbsolute.scalar p c.val) x := by
  obtain ⟨c,hc,y,hy⟩ := clear_toRow p e he s m hs x
  refine ⟨c,hc,y,?_,hy⟩
  apply toRow_injective p e he s (m+1)
  rw [toRow_diff p e he s m L O hO,hy]
  erw [d_map (cover e) m ⊤ (KatzAbsolute.scalar p c.val) x,hx,map_zero,map_zero]

end
end BinomialPowerSums.KatzProjective
