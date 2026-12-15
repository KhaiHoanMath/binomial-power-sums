import BinomialPowerSums.KatzIntegralLift
import BinomialPowerSums.KatzCartanRowsDiff
import BinomialPowerSums.KatzIntegralRelativePrev
import BinomialPowerSums.KatzOrderRealized

/-!
# Integral projective cycles and their actual Gauss–Manin classes

The differential out of an absolute lift gives a closed kernel term.
Projection gives the original cycle, while the shift followed by
multiplication by z gives exactly the integral Euler action.
-/

namespace BinomialPowerSums.KatzProjective

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite ProjectivePolynomialChart
open KatzCech KatzAbsolute KatzOrder Katz KaehlerLie ParameterCotangent RelativePeriodAlgebra
open GeometricObstruction.Ramified.Arithmetic PeriodSubquotient DivisorialLog Filter
open UniversalExterior
open scoped Differential
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] rationalParameter ProjectiveAtlas.lower HasDerivedCategory.standard
attribute [local instance 2500] AffineKatzOda.rationalTower
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 950000
set_option maxRecDepth 6500
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 450

local notation "K" => RatFunc ℚ
variable {σ : Type} [Fintype σ] [LinearOrder σ] {Y : Scheme.{0}}
  (p : Y ⟶ Spec (.of K)) (e : Y ⟶ projectiveSpace σ K) [IsClosedImmersion e]
  (he : e ≫ ProjectivePolynomialChart.structureMap σ K = p)
  (s : Finset K) (j : ℕ)
  (L : ∀ t : Finset σ, t.Nonempty → Lift K ((topAtlas p e he).A t))

variable (O : Operators ((topAtlas p e he).presheaf s)) (hO : (topAtlas p e he).Formulas L s O)

omit [Fintype σ] [LinearOrder σ] in
theorem affine_cells (t : Cell σ) : IsAffineOpen (X:=Y) (meet (cover e) t) :=
  isAffine_region e t.val t.prop

include hO

theorem closed_toRow {x : Term ((topAtlas p e he).presheaf s) j} (hx : O.diff j x = 0) :
    d (cover e) (sequence p).X₃ j ⊤ (toRow p e he s j x) = 0 := by
  rw [← toRow_diff p e he s j L O hO,hx,map_zero]

theorem closed_absRow {x : Term ((topAtlas p e he).presheaf s) j} (hx : O.diff j x = 0) :
    d (cover e) (sequence p).X₂ j ⊤ (absRow p e he s j L x) =
      mapRows (cover e) ((j:ℤ)+1) ⊤ (sequence p).f (kerRow p e he s j (O.action j x)) := by
  rw [absRow_diff p e he s j L O hO x,hx,zero_absRow,zero_add]

variable [Smooth p]

theorem valid : O.Valid j := by
  refine ⟨diff_prev_zero p e he s j L O hO,?_⟩
  intro x hx
  have hc := closed_shifted p (cover e) j (affine_cells e)
    (kerRow p e he s j (O.action j x)) (absRow p e he s j L x)
    (closed_absRow p e he s j L O hO hx)
  apply toRow_injective p e he s ((j:ℤ)+1)
  rw [map_zero,toRow_diff p e he s j L O hO,← recover_kerRow p e he s j]
  exact hc

variable [IsSeparated p]

local notation "π₀" => KatzAbsolute.value p (cover e) j (iSup_cover e) (affine_cells e)

private abbrev termGroup {R τ : Type} [CommRing R] (F : ℕ → KatzCoherent.Presheaf τ R)
    (m : ℤ) : AddCommGroup (Term F m) := inferInstance

private instance (m : ℤ) : AddCommGroup (Term ((topAtlas p e he).presheaf s) m) :=
  termGroup _ _

private abbrev termAction {R τ : Type} [CommRing R] (F : ℕ → KatzCoherent.Presheaf τ R)
    (m : ℤ) : SMul R (Term F m) := inferInstance

private instance (m : ℤ) : SMul (orderRing s) (Term ((topAtlas p e he).presheaf s) m) :=
  termAction _ _

/-- Class of an integral cochain. Only the restriction to cycles is canonical. -/
def projectClasses (hO : (topAtlas p e he).Formulas L s O) :
    Classes (Operators.band (valid p e he s j L O hO)) (euler (gaussManinConnection p j)) where
  π := AddMonoidHom.comp π₀ (toRow p e he s j)
  exact_zero := by
    intro x
    change π₀ (toRow p e he s j (O.prev j x)) = 0
    rw [toRow_prev p e he s j L O hO]
    exact value_exact p (cover e) j (iSup_cover e) (affine_cells e) _ _
  horizontal := by
    intro x hx
    change π₀ (toRow p e he s j (O.action j x)) =
      euler (gaussManinConnection p j) (π₀ (toRow p e he s j x))
    rw [← recover_kerRow p e he s j (O.action j x)]
    exact value_euler p (cover e) j (iSup_cover e) (affine_cells e) _
      (closed_toRow p e he s j L O hO hx) _ _ (closed_absRow p e he s j L O hO hx)
      (project_absRow p e he s j L x)

theorem represents (x : Term ((topAtlas p e he).presheaf s) j)
    (hx : d (cover e) (sequence p).X₃ j ⊤ (toRow p e he s j x) = 0) :
    ProjectiveAtlas.Represents (gaussManinConnection p j) j (π₀ (toRow p e he s j x)) x O := by
  refine ⟨_,projectClasses p e he s j L O hO,?_,?_,rfl⟩
  · intro y hy a
    change π₀ (toRow p e he s j (a • y)) = a.val • π₀ (toRow p e he s j y)
    rw [toRow_smul]
    exact value_smul p (cover e) j (iSup_cover e) (affine_cells e) a.val _
      (closed_toRow p e he s j L O hO hy)
  · apply toRow_injective p e he s ((j:ℤ)+1)
    rw [toRow_diff p e he s j L O hO,hx,map_zero]

end
end BinomialPowerSums.KatzProjective
