import BinomialPowerSums.SplitExteriorPullback
import BinomialPowerSums.FaceStratumSheaf
import StacksFrontier.RingTheory.DeRham.Basic

/-! # The intrinsic exterior differential on the affine charts

The exterior derivative in any commuting frame equals the de Rham differential
of the ring map, which is defined even in the absence of a frame. In particular
the face sheaf differential agrees with this universal differential on every
distinguished open. -/

namespace BinomialPowerSums.UniversalExterior
noncomputable section
open KaehlerDifferential ProductLogResidue.SplitLaurent
open scoped ExteriorAlgebra
variable {K S : Type*} [Field K] [CommRing S] [Algebra K S]
variable {d : ℕ}

/-- Equality as maps of exterior powers, in every degree. -/
theorem frameExteriorD_eq_universal (b : Module.Basis (Fin d) S Ω[S⁄K])
    (hb : ∀ i j, Function.Commute (frameDerivative b i) (frameDerivative b j)) (q : ℕ) :
    frameExteriorD b q = deRhamDifferential (A := K) (B := S) q := by
  apply deRhamDifferential_unique
  intro f
  rw [frameExteriorD_exact_generator b hb]
  apply congrArg (exteriorPower.ιMulti S (q+1))
  funext i
  exact Fin.cases rfl (fun _ => rfl) i

open CategoryTheory AlgebraicGeometry Opposite AffineRegular RelativeTopDeRham FaceStratumDeRham
set_option backward.isDefEq.respectTransparency false
attribute [local instance] AffineRegular.sectionsAlgebra
universe u
variable {F : Type u} [Field F] {t c : ℕ}
variable (B : MvPolynomial (Index t c) F) (E : Set (Fin c × Bool))

/-- On all principal opens of a face stratum the chart sheaf differential
is the unrestricted ring de Rham differential. -/
theorem basicKaehlerForms_universal (b : FaceRing B E) (q : ℕ)
    (v : ⋀[Sections (PrimeSpectrum.basicOpen b)]^q Ω[Sections (PrimeSpectrum.basicOpen b)⁄F]) :
    basicKaehlerForms B E b (q+1) (deRhamDifferential (A := F) q v) =
      (((stratumSheafComplex B E).d q (q+1)).hom.app (op (PrimeSpectrum.basicOpen b)))
        (basicKaehlerForms B E b q v) := by
  have h := LinearMap.congr_fun
    (frameExteriorD_eq_universal (basicCotangentBasis B E b) (basicFrame_commutes B E b) q) v
  exact (congrArg (basicKaehlerForms B E b (q+1)) h.symm).trans (basicKaehlerForms_d B E b q v)

end
end BinomialPowerSums.UniversalExterior
