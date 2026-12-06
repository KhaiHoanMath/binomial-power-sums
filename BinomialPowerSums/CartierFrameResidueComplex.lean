import BinomialPowerSums.CartierFrameResidue
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-! # The single-divisor residue sequence as a short exact sequence of complexes -/

namespace BinomialPowerSums.CartierFrameResidue
noncomputable section
open CategoryTheory CategoryTheory.Limits
open scoped ExteriorAlgebra
open KaehlerDifferential ProductLogResidue.SplitLaurent RelativeTopDeRham
universe u
variable {K A : Type u} [Field K] [CommRing A] [Algebra K A]
variable {d : ℕ} {t : A} (F : Frame K A t d)

private theorem regularD_sq (n : ℕ) (a : ⋀[A]^n Ω[A⁄K]) :
    frameExteriorD F.ambient (n+1) (frameExteriorD F.ambient n a) = 0 := by
  apply (formCoordinates F.ambient _).injective
  rw [frameExteriorD_coords,frameExteriorD_coords,coordinateD_squared _ F.closed,map_zero]

/-- The complex of genuine regular ambient forms. -/
def regularComplex : CochainComplex (ModuleCat K) ℕ :=
  CochainComplex.of (fun n => ModuleCat.of K (⋀[A]^n Ω[A⁄K]))
    (fun n => ModuleCat.ofHom (frameExteriorD F.ambient n)) fun n => by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      exact regularD_sq F n

/-- The logarithmic de Rham complex in the adapted coframe. -/
def logComplex : CochainComplex (ModuleCat K) ℕ :=
  CochainComplex.of (fun n => ModuleCat.of K (LogForms A d n)) (fun n => ModuleCat.ofHom (logD F n))
    fun n => by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      exact logD_sq F n

/-- The shift of the actual divisor complex. Its normalizing degree-zero term is zero. -/
def shiftedForms : ℕ → ModuleCat K
  | 0 => ModuleCat.of K PUnit.{u+1}
  | n+1 => ModuleCat.of K (⋀[DivisorRing t]^n Ω[DivisorRing t⁄K])

private def shiftedD : (n : ℕ) → shiftedForms (K:=K) (t:=t) n ⟶ shiftedForms (K:=K) (t:=t) (n+1)
  | 0 => 0
  | n+1 => ModuleCat.ofHom (-(frameExteriorD F.divisor n))

def shiftedDivisorComplex : CochainComplex (ModuleCat K) ℕ :=
  CochainComplex.of (shiftedForms (K:=K) (t:=t)) (shiftedD F) fun n => by
    cases n with
    | zero => exact zero_comp
    | succ n =>
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro a
      change -(frameExteriorD _ _ (-(frameExteriorD _ _ a))) = 0
      rw [map_neg,neg_neg]
      exact divisorD_sq F n a

def inclusionChain : regularComplex F ⟶ logComplex F :=
  CochainComplex.ofHom (fun n => ModuleCat.ofHom (incl F n)) fun n => by
    rw [show (regularComplex F).d n (n+1) = ModuleCat.ofHom (frameExteriorD F.ambient n) by
      apply CochainComplex.of_d, show (logComplex F).d n (n+1) = ModuleCat.ofHom (logD F n) by
      apply CochainComplex.of_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    exact incl_d F n

private def residueAt : (n : ℕ) → (logComplex F).X n ⟶ (shiftedDivisorComplex F).X n
  | 0 => 0
  | n+1 => ModuleCat.ofHom (residue F n)

def residueChain : logComplex F ⟶ shiftedDivisorComplex F :=
  CochainComplex.ofHom (residueAt F) fun n => by
    rw [show (logComplex F).d n (n+1) = ModuleCat.ofHom (logD F n) by apply CochainComplex.of_d,
      show (shiftedDivisorComplex F).d n (n+1) = shiftedD F n by apply CochainComplex.of_d]
    cases n with
    | zero =>
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro a
      exact (residue_logD_zero F a).symm
    | succ n =>
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro a
      exact (residue_d F n a).symm

/-- Kähler forms, logarithmic forms, and the shifted Kähler complex of the divisor. -/
def residueSequence : ShortComplex (CochainComplex (ModuleCat K) ℕ) :=
  ShortComplex.mk (inclusionChain F) (residueChain F) (by
    apply HomologicalComplex.hom_ext
    intro n
    cases n with
    | zero =>
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro a
      rfl
    | succ n =>
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      exact residue_incl F n)

/-- The residue sequence is short exact as a sequence of complexes, in arbitrary
relative dimension and without a global polynomial-product chart. -/
theorem residueSequence_shortExact : (residueSequence F).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro n
  cases n with
  | zero =>
    refine { exact := ?_, mono_f := ?_, epi_g := ?_ }
    · rw [ShortComplex.moduleCat_exact_iff]
      intro z _
      exact incl_zero_surjective F z
    · exact (ModuleCat.mono_iff_injective _).mpr (incl_injective F 0)
    · apply (ModuleCat.epi_iff_surjective _).mpr
      intro z
      exact ⟨0,@Subsingleton.elim PUnit _ _ _⟩
  | succ n =>
    refine { exact := ?_, mono_f := ?_, epi_g := ?_ }
    · rw [ShortComplex.moduleCat_exact_iff_range_eq_ker]
      exact (residue_ker F n).symm
    · exact (ModuleCat.mono_iff_injective _).mpr (incl_injective F (n+1))
    · exact (ModuleCat.epi_iff_surjective _).mpr (residue_surjective F n)

end
end BinomialPowerSums.CartierFrameResidue
