import BinomialPowerSums.KatzCartanRows
import BinomialPowerSums.KatzCechShift
import BinomialPowerSums.KatzCechEntries
import BinomialPowerSums.KatzIntegralDiagonal

/-!
# Projection of the spatial lift and identification of the kernel term

The two signs cancel on passage through the shifted complex. Multiplication
by z converts the connecting map for d/dz into the Euler operator.
-/

namespace BinomialPowerSums.KatzProjective

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite ProjectivePolynomialChart
open KatzCech KatzAbsolute KatzOrder Katz KaehlerLie ParameterCotangent RelativePeriodAlgebra
open GeometricObstruction.Ramified.Arithmetic PeriodSubquotient DivisorialLog Filter
open scoped Differential
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] rationalParameter ProjectiveAtlas.lower HasDerivedCategory.standard
attribute [local instance 2500] AffineKatzOda.rationalTower
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6500
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 450
local notation "K" => RatFunc ℚ
local notation "z₀" => (RatFunc.X : K)

variable {σ : Type} [Fintype σ] [LinearOrder σ] {Y : Scheme.{0}}
  (p : Y ⟶ Spec (.of K)) (e : Y ⟶ projectiveSpace σ K) [IsClosedImmersion e]
  (he : e ≫ ProjectivePolynomialChart.structureMap σ K = p)
  (s : Finset K) (m : ℤ)
  (L : ∀ t : Finset σ, t.Nonempty → Lift K ((topAtlas p e he).A t))

local notation "F₀" => ProjectiveAtlas.presheaf (topAtlas p e he) s
local notation "U₀" => cover e

private instance : CochainComplex.IsStrictlyGE (sequence p).X₂ 0 :=
  inferInstanceAs (CochainComplex.IsStrictlyGE ((KO p).X₂.extend ComplexShape.embeddingUpNat) 0)

private instance : CochainComplex.IsStrictlyGE (sequence p).X₃ 0 :=
  inferInstanceAs (CochainComplex.IsStrictlyGE ((KO p).X₃.extend ComplexShape.embeddingUpNat) 0)

theorem zero_absRow : absRow p e he s m L 0 = 0 := by
  apply row_ext U₀ (sequence p).X₂ m ⊤
  intro t ht n hn
  erw [entry_absRow p e he s m L _ ht hn,map_zero,map_zero,map_zero]

theorem project_absRow (x : Term F₀ m) :
    mapRows U₀ m ⊤ (sequence p).g (absRow p e he s m L x) = toRow p e he s m x := by
  apply row_ext U₀ (sequence p).X₃ m ⊤
  intro t ht n hn
  erw [entry_map _ _ _ _ _ _ _ le_rfl,entry_absRow p e he s m L x ht hn,
    entry_toRow p e he s m x ht hn,project p (affine_topRegion e ht)]
  exact congrArg (relIso p (affine_topRegion e ht) n).hom
    (projection_spatialSection (L t ht).P (L t ht).onBase _)


theorem recover_kerRow (x : Term F₀ m) :
    mapRows U₀ m ⊤ (KatzAbsolute.scalar p z₀)
      (mapRows U₀ m ⊤ (delay p).hom
        (shiftRows U₀ (sequence p).X₁ m ⊤ (kerRow p e he s m x))) = toRow p e he s m x := by
  apply row_ext U₀ (sequence p).X₃ m ⊤
  intro t ht n hn
  erw [entry_map _ _ _ _ _ _ _ le_rfl,entry_map _ _ _ _ _ _ _ le_rfl,
    entry_shiftRows _ _ _ _ _ _ _ le_rfl (by omega),entry_kerRow p e he s m x ht hn,
    entry_toRow p e he s m x ht hn]
  erw [map_zsmul,delay_hom p (affine_topRegion e ht),← map_zsmul]
  change ((KatzAbsolute.scalar p z₀).f n).hom.app _ ((relIso p (affine_topRegion e ht) n).hom
    (show AffineComparison.Rel ((topAtlas p e he).A t) n from
      ((-1:ℤ)^depth t) • (((-1:ℤ)^depth t) • (z₀⁻¹ • ((x t).val n).val)))) = _
  rw [Operators.sign_sign,rel_scalar p (affine_topRegion e ht),smul_smul,
    mul_inv_cancel₀ RatFunc.X_ne_zero,one_smul]

end
end BinomialPowerSums.KatzProjective
