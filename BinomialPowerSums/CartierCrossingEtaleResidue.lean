import BinomialPowerSums.CartierCrossingFaceForms
import BinomialPowerSums.EtaleCrossingFrameCoordinates

/-! # Residue on a flat étale coordinate chart

Flatness of the coordinate algebra ensures the residual normal equations
are nonzero divisors, and restriction to the complement embeds the
coefficient ring. Hence an actual adapted cotangent basis suffices. -/

namespace BinomialPowerSums.CartierCrossing
noncomputable section
open KaehlerDifferential CrossingResidue
open scoped ExteriorAlgebra Classical
universe v
variable {K A S J : Type v} [Field K] [CommRing A] [CommRing S] [Fintype J]
variable [Algebra K A] [Algebra K S] [Algebra A S] [IsScalarTower K A S] {d : ℕ}
variable [Algebra (MvPolynomial (Fin d) K) A] [Module.Flat (MvPolynomial (Fin d) K) A]

/-- A boundary equation read in the chart's polynomial coordinates. -/
abbrev flatEquation (normal : J ↪ Fin d) (j:J) : A :=
  algebraMap (MvPolynomial (Fin d) K) A (MvPolynomial.X (normal j))

variable (normal : J ↪ Fin d) [IsLocalization.Away (∏j,flatEquation (K:=K) (A:=A) normal j) S]

/-- The equation is canonically a unit off the product boundary. -/
def flatUnit (j : J) : Sˣ :=
  (IsLocalization.Away.isUnit_of_dvd (S:=S) (∏j,flatEquation (K:=K) (A:=A) normal j)
    (Finset.dvd_prod_of_mem (flatEquation (K:=K) (A:=A) normal) (Finset.mem_univ j))).unit

omit [Algebra K A] [Algebra K S] [IsScalarTower K A S] [Module.Flat (MvPolynomial (Fin d) K) A] in
theorem flatUnit_val (j : J) : (flatUnit (K:=K) (A:=A) (S:=S) normal j:S) =
    algebraMap A S (flatEquation (K:=K) normal j) := IsUnit.unit_spec _

/-- The W_{w+1}/W_w residue module is the product of q-forms on the
(w+1)-fold coordinate intersections. The puncture is exactly the
localization at the product of the given boundary coordinates. -/
def flatGradedFaceForms (b : Module.Basis (Fin d) A Ω[A⁄K])
    (hb : ∀ j,b (normal j) = D K A (flatEquation (K:=K) normal j)) (w q : ℕ) :
    ExteriorGrade (K:=K) A (flatUnit (K:=K) (A:=A) (S:=S) normal) (w+1+q) w ≃ₗ[A]
      ((T : ActiveFace (components normal) (w+1)) →
        ⋀[FaceRing (chartFactor normal (flatEquation (K:=K) (A:=A) normal)) T.1.1]^q
          Ω[FaceRing (chartFactor normal (flatEquation (K:=K) (A:=A) normal)) T.1.1⁄K]) :=
  gradedFaceForms (∏j,flatEquation (K:=K) (A:=A) normal j) normal b (flatEquation (K:=K) normal)
    (flatUnit (K:=K) (A:=A) normal) (fun j => (flatUnit_val (K:=K) normal j).symm) hb
    (injective_chart_localization (k:=K) normal S) w q (fun s => transverse_chartFactor (k:=K) normal s Finset.univ (w+1))

end
end BinomialPowerSums.CartierCrossing
