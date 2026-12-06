import BinomialPowerSums.FaceStratumSheaf
import BinomialPowerSums.SplitExteriorPullback

/-! # Restriction of the Kähler complex on the basis of a face scheme

The identification with regular differential forms on a distinguished open
is compatible with localization. On overlapping basic opens the sheaf map
is the exterior power of the ordinary pullback of Kähler differentials.
-/

namespace BinomialPowerSums.FaceStratumDeRham

open CategoryTheory AlgebraicGeometry Opposite KaehlerDifferential AffineRegular RelativeTopDeRham
open ProductLogResidue.SplitLaurent
open scoped ExteriorAlgebra

noncomputable section
universe u
variable {K : Type u} [Field K]

private theorem pullback_coordinates {A S : Type u} [CommRing A] [CommRing S]
    [Algebra K A] [Algebra K S] [Algebra A S] [IsScalarTower K A S]
    {d k : ℕ} (b : Module.Basis (Fin d) A Ω[A⁄K]) (b' : Module.Basis (Fin d) S Ω[S⁄K])
    (hb : ∀ i, map K K A S (b i) = b' i) (x : ⋀[A]^k Ω[A⁄K]) (w : Fin k ↪o Fin d) :
    formCoordinates b' k (exteriorPullback K A S k x) w = algebraMap A S (formCoordinates b k x w) := by
  classical
  let c := (b.exteriorPower k).reindex Set.powersetCard.ofFinEmbEquiv.symm
  let c' := (b'.exteriorPower k).reindex Set.powersetCard.ofFinEmbEquiv.symm
  have hp (j : Fin k ↪o Fin d) : exteriorPullback K A S k (c j) = c' j := by
    simp only [c,c',Module.Basis.reindex_apply, Equiv.symm_symm, exteriorPower.basis_apply,
      exteriorPower.ιMulti_family, Equiv.symm_apply_apply, Function.comp_def, exteriorPullback_wedge, hb]
  have h : ((c'.coord w).restrictScalars A).comp (exteriorPullback K A S k) =
      (Algebra.linearMap A S).comp (c.coord w) := by
    apply c.ext
    intro j
    change c'.coord w (exteriorPullback K A S k (c j)) = algebraMap A S (c.coord w (c j))
    rw [hp,Module.Basis.coord_apply,Module.Basis.coord_apply,Module.Basis.repr_self,Module.Basis.repr_self]
    by_cases h : j = w <;> simp [h]
  exact LinearMap.congr_fun h x

variable {t c : ℕ} (B : MvPolynomial (Index t c) K) (E : Set (Fin c × Bool))
variable {a b : FaceRing B E}
set_option backward.isDefEq.respectTransparency false

/-- The exterior Kähler pullback along the restriction of regular functions. -/
def basicKaehlerRestrict (i : PrimeSpectrum.basicOpen b ⟶ PrimeSpectrum.basicOpen a) (q : ℕ) :
    (⋀[Sections (PrimeSpectrum.basicOpen a)]^q Ω[Sections (PrimeSpectrum.basicOpen a)⁄K]) →ₗ[K]
      (⋀[Sections (PrimeSpectrum.basicOpen b)]^q Ω[Sections (PrimeSpectrum.basicOpen b)⁄K]) := by
  let f := restrictAlg (K := K) i
  letI := f.toRingHom.toAlgebra
  letI : IsScalarTower K (Sections (PrimeSpectrum.basicOpen a)) (Sections (PrimeSpectrum.basicOpen b)) :=
    IsScalarTower.of_algebraMap_eq (R := K) (S := Sections (PrimeSpectrum.basicOpen a))
      (A := Sections (PrimeSpectrum.basicOpen b)) fun k => (f.commutes k).symm
  exact (exteriorPullback K _ _ q).restrictScalars K

/-- Under the Kähler coordinates on the two basic opens, sheaf restriction
is the canonical pullback of exterior forms. -/
theorem basicKaehlerForms_restrict (i : PrimeSpectrum.basicOpen b ⟶ PrimeSpectrum.basicOpen a) (q : ℕ)
    (x : ⋀[Sections (PrimeSpectrum.basicOpen a)]^q Ω[Sections (PrimeSpectrum.basicOpen a)⁄K]) :
    basicKaehlerForms B E b q (basicKaehlerRestrict B E i q x) =
      (((stratumSheafComplex B E).X q).obj.map i.op) (basicKaehlerForms B E a q x) := by
  let f := restrictAlg (K := K) i
  let := f.toRingHom.toAlgebra
  let : IsScalarTower K (Sections (PrimeSpectrum.basicOpen a)) (Sections (PrimeSpectrum.basicOpen b)) :=
    IsScalarTower.of_algebraMap_eq (R := K) (S := Sections (PrimeSpectrum.basicOpen a))
      (A := Sections (PrimeSpectrum.basicOpen b)) fun k => (f.commutes k).symm
  have hb (j) : map K K (Sections (PrimeSpectrum.basicOpen a)) (Sections (PrimeSpectrum.basicOpen b))
      (basicCotangentBasis B E a j) = basicCotangentBasis B E b j := by
    rw [basicCotangentBasis_apply,basicCotangentBasis_apply,map_D]
    rfl
  apply Subtype.ext
  funext w
  exact pullback_coordinates (basicCotangentBasis B E a) (basicCotangentBasis B E b) hb x w

end
end BinomialPowerSums.FaceStratumDeRham
