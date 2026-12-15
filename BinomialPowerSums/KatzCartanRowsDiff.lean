import BinomialPowerSums.KatzCartanFaces

/-! # The absolute connecting cocycle in the ordered Čech model

The differential of a spatial lift minus the lift of the differential
is precisely the image of the signed kernel lift of the Euler action.
This is an identity of cochains, including total degree zero and the
first and last occupied columns of a cochain.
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

private instance : CochainComplex.IsStrictlyGE (sequence p).X₂ 0 :=
  inferInstanceAs (CochainComplex.IsStrictlyGE
    ((KO p).X₂.extend ComplexShape.embeddingUpNat) 0)

include ht in
private theorem insert_zero (hn : (0:ℤ) + t.card = m+1+1) :
    entry (cover e) (sequence p).X₂ (m+1) ⊤ t (0:ℕ) (⊤ ⊓ region e t)
      (mapRows (cover e) (m+1) ⊤ (sequence p).f (kerRow p e he s m x)) = 0 := by
  refine (KatzCech.entry_map (cover e) (m+1) ⊤ (sequence p).f t 0 (⊤ ⊓ region e t)
    le_rfl (kerRow p e he s m x)).trans ?_
  rw [entry_kerRow_zero p e he s m x ht (by omega),map_zero]

include ht in
private theorem diff_zero (hn : (0:ℤ) + t.card = m+1+1) :
    entry (cover e) (sequence p).X₂ (m+1) ⊤ t (0:ℕ) (⊤ ⊓ region e t)
        (d (cover e) (sequence p).X₂ m ⊤ (absRow p e he s m L x)) =
      entry (cover e) (sequence p).X₂ (m+1) ⊤ t (0:ℕ) (⊤ ⊓ region e t)
        (absRow p e he s (m+1) L (O.diff m x) +
          mapRows (cover e) (m+1) ⊤ (sequence p).f (kerRow p e he s m (O.action m x))) := by
  rw [d,LinearMap.add_apply,map_add,map_add,horizontal_zero p e he s m L x ht hn,
    insert_zero p e he s m (O.action m x) ht hn,add_zero,
    spatialCell_entry p e he s (m+1) L (O.diff m x) ht (n:=0) hn]
  have hz := KatzCech.entry_vert_zero (cover e) (sequence p).X₂ m ⊤ t (⊤ ⊓ region e t)
    le_rfl hn (absRow p e he s m L x)
  erw [hz,add_zero,O.diff_apply,Submodule.coe_add,Pi.add_apply,O.vert_zero (x t) hn,add_zero]

private theorem assemble_sign {B C D : Type} [AddCommGroup B] [AddCommGroup C] [AddCommGroup D]
    (u : B →+ D) (v : C →+ D) (a b : B) (c r : C) (k : ℕ) :
    (u a + v r) + ((-1:ℤ)^k) • (u b + v c) =
      u (a + ((-1:ℤ)^k) • b) + ((-1:ℤ)^k) • v (c + ((-1:ℤ)^k) • r) := by
  have hs : ((-1:ℤ)^k) * ((-1:ℤ)^k) = 1 := by rw [← mul_pow]; simp
  rw [map_add,map_add,map_zsmul,map_zsmul,smul_add,smul_add,← mul_smul,hs,one_smul]
  abel

include hO in
private theorem vertical_succ (hn : ((n+1:ℕ):ℤ) + t.card = m+1+1) :
    entry (cover e) (sequence p).X₂ (m+1) ⊤ t ((n+1:ℕ):ℤ) (⊤ ⊓ region e t)
        (KatzCech.vertical (cover e) (sequence p).X₂ m ⊤ (absRow p e he s m L x)) =
      ((-1 : ℤ)^depth t) •
        (spatialCell p e he s L ht (n+1) (O.d t n ((x t).val n)) +
          dzCell p e he s ht n (O.L t n ((x t).val n))) := by
  refine (KatzCech.entry_vert_succ (cover e) (sequence p).X₂ m ⊤ t (⊤ ⊓ region e t)
    le_rfl n (by omega) _).trans ?_
  rw [spatialCell_entry p e he s m L x ht (n:=n) (by omega)]
  exact congrArg (((-1:ℤ)^depth t) • ·) (spatialCell_d p e he s L O hO ht n _)

include hO ht in
private theorem diff_succ (hn : ((n+1:ℕ):ℤ) + t.card = m+1+1) :
    entry (cover e) (sequence p).X₂ (m+1) ⊤ t ((n+1:ℕ):ℤ) (⊤ ⊓ region e t)
        (d (cover e) (sequence p).X₂ m ⊤ (absRow p e he s m L x)) =
      entry (cover e) (sequence p).X₂ (m+1) ⊤ t ((n+1:ℕ):ℤ) (⊤ ⊓ region e t)
        (absRow p e he s (m+1) L (O.diff m x) +
          mapRows (cover e) (m+1) ⊤ (sequence p).f (kerRow p e he s m (O.action m x))) := by
  have hk : (n:ℤ) + t.card = m+1 := by omega
  rw [d,LinearMap.add_apply,map_add,map_add,horizontal_succ p e he s m L O hO x ht hn,
    vertical_succ p e he s m L O hO x ht hn,spatialCell_entry p e he s (m+1) L (O.diff m x) ht hn,
    dzCell_entry p e he s m (O.action m x) ht hk]
  rw [O.diff_apply,Submodule.coe_add,Pi.add_apply,O.vert_succ (x t) (n:=n) (by omega),
    O.action_apply x hk]
  exact assemble_sign (spatialCell p e he s L ht (n+1)) (dzCell p e he s ht n)
    _ _ _ (edgeSum p e he s m O x t n) (depth t)

include hO in
/-- Connecting identity for an arbitrary integral cochain. -/
theorem absRow_diff :
    d (cover e) (sequence p).X₂ m ⊤ (absRow p e he s m L x) =
      absRow p e he s (m+1) L (O.diff m x) +
        mapRows (cover e) (m+1) ⊤ (sequence p).f (kerRow p e he s m (O.action m x)) := by
  apply KatzCech.row_ext (cover e) (sequence p).X₂ (m+1) ⊤
  intro t ht n hn
  cases n with
  | zero => exact diff_zero p e he s m L O x ht hn
  | succ n => exact diff_succ p e he s m L O hO x ht hn

end
end BinomialPowerSums.KatzProjective
