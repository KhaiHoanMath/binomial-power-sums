import BinomialPowerSums.UniversalAffineStructure
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.AlgebraicGeometry.Modules.Tilde

/-! # Exterior Kähler forms on localized affine charts

The canonical pullback of the exterior powers of Ω is a module localization
in every degree. The unrestricted de Rham differential commutes with these
maps, even when no local coordinates have been chosen.
-/

namespace BinomialPowerSums.UniversalExterior
open KaehlerDifferential ProductLogResidue.SplitLaurent AffineRegular
open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace
noncomputable section
universe u
variable {K A B : Type u} [Field K] [CommRing A] [CommRing B]
  [Algebra K A] [Algebra K B] [Algebra A B] [IsScalarTower K A B]
set_option backward.isDefEq.respectTransparency false
attribute [local instance] AffineRegular.sectionsAlgebra

/-- Exterior differentiation in the algebra tower is the pullback used by
the unrestricted sheaf complex. -/
theorem pullForm_algebraMap (q : ℕ) :
    pullForm (IsScalarTower.toAlgHom K A B) q = (exteriorPullback K A B q).restrictScalars K := by
  unfold pullForm
  have h : (IsScalarTower.toAlgHom K A B).toRingHom.toAlgebra = ‹Algebra A B› := toAlgebra_algebraMap
  simp only [h]

/-- All exterior powers of Kähler differentials commute with localizing the
coordinate ring, with their actual wedge pullback as localization map. -/
theorem isLocalizedModule_exteriorPullback (M : Submonoid A) [IsLocalization M B] (q : ℕ) :
    IsLocalizedModule M (exteriorPullback K A B q) := by
  apply (isLocalizedModule_iff_isBaseChange M B _).mpr
  exact DeRhamBaseChange.isBaseChange_exteriorPower
    (IsLocalizedModule.isBaseChange M B (KaehlerDifferential.map K K A B)) _
    (exteriorPullback_wedge K A B)

/-- The universal differential on a localization extends the differential
on the chart through the same degreewise localization maps. -/
theorem exteriorPullback_universal_differential (q : ℕ) (w : ⋀[A]^q Ω[A⁄K]) :
    exteriorPullback K A B (q+1) (deRhamDifferential (A := K) q w) =
      deRhamDifferential (A := K) q (exteriorPullback K A B q w) := by
  have h := LinearMap.congr_fun (pullForm_d (IsScalarTower.toAlgHom K A B) q) w
  simpa only [pullForm_algebraMap, LinearMap.comp_apply,LinearMap.restrictScalars_apply] using h

variable (K A) in
/-- At a principal open, and at a prime of the affine scheme, the Kähler
powers with coefficients in the actual local ring are the localizations
of the exterior cotangent module of the original algebra. -/
theorem affineExterior_localizations (q : ℕ) (s : A) (x : PrimeSpectrum A) :
    IsLocalizedModule.Away s (exteriorPullback K A (Sections (PrimeSpectrum.basicOpen s)) q) ∧
    IsLocalizedModule x.asIdeal.primeCompl (exteriorPullback K A (Localization.AtPrime x.asIdeal) q) := by
  exact ⟨isLocalizedModule_exteriorPullback _ q,isLocalizedModule_exteriorPullback _ q⟩

end
end BinomialPowerSums.UniversalExterior
