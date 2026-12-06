import BinomialPowerSums.AffineRelativeSheafComplex
import BinomialPowerSums.FaceStratumPullback

/-! # Intrinsic description of the global relative forms

Taking all cube-facet pullbacks on exterior powers of Kähler differentials
cuts out precisely the global sections of the affine relative form sheaf.
-/

namespace BinomialPowerSums.AffineRegular

open RelativeTopDeRham FaceStratumDeRham KaehlerDifferential
noncomputable section
universe u
variable {K : Type u} [Field K] {t c : ℕ} (B : MvPolynomial (Index t c) K)

/-- Exterior Kähler forms whose restrictions to both endpoints of every
cube direction vanish. -/
def vanishingKaehlerForms (k : ℕ) : Submodule K (⋀[OpenRing B]^k Ω[OpenRing B⁄K]) :=
  ⨅ j : Fin c, ⨅ b : Bool, LinearMap.ker (kaehlerPullback B {(j,b)} k)

private theorem mem_vanishingKaehlerForms {k : ℕ} (v : ⋀[OpenRing B]^k Ω[OpenRing B⁄K]) :
    v ∈ vanishingKaehlerForms B k ↔ kaehlerFormEquiv B k v ∈ AffineRelativeForms B k := by
  simp only [vanishingKaehlerForms, Submodule.mem_iInf, LinearMap.mem_ker,
    mem_relative_iff_kaehlerPullback_facets]

/-- Actual global sections of the relative sheaf identify with the kernel of
all facet pullbacks on the exterior powers of the universal differential module. -/
def intrinsicGlobalEquiv (k : ℕ) :
    vanishingKaehlerForms B k ≃ₗ[K]
      sectionModule K (fun j : Fin c => (finSumFinEquiv : Index t c ≃ _) (.inr j))
        (fun j => coordinate B (.inr j)) k ⊤ := by
  let e : vanishingKaehlerForms B k ≃ₗ[K] AffineRelativeForms B k :=
    { toFun := fun v => ⟨kaehlerFormEquiv B k v.1, (mem_vanishingKaehlerForms B v.1).mp v.2⟩
      invFun := fun w => ⟨(kaehlerFormEquiv B k).symm w.1, (mem_vanishingKaehlerForms B _).mpr
        (by rw [LinearEquiv.apply_symm_apply]; exact w.2)⟩
      left_inv := fun v => Subtype.ext ((kaehlerFormEquiv B k).symm_apply_apply v.1)
      right_inv := fun w => Subtype.ext ((kaehlerFormEquiv B k).apply_symm_apply w.1)
      map_add' := fun u v => Subtype.ext (map_add _ u.1 v.1)
      map_smul' := fun a v => Subtype.ext ((kaehlerFormEquiv B k).restrictScalars K |>.map_smul a v.1) }
  exact e.trans (globalLinearEquiv _ _ k)

end
end BinomialPowerSums.AffineRegular
