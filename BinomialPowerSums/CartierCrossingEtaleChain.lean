import BinomialPowerSums.CartierCrossingEtaleResidue
import BinomialPowerSums.CrossingResidueAllFaces
import BinomialPowerSums.CartierFrameFromAmbient
import BinomialPowerSums.UniversalExteriorComparison

/-! # The complete local Poincaré residue comparison in étale coordinates -/
namespace BinomialPowerSums.CartierCrossing
noncomputable section
open KaehlerDifferential ProductLogResidue.SplitLaurent LogBoundary CrossingResidue
open scoped ExteriorAlgebra Classical
universe v
variable {K A S J : Type v} [Field K] [CommRing A] [CommRing S] [Fintype J]
variable [Algebra K A] [Algebra K S] [Algebra A S] [IsScalarTower K A S] {d : ℕ}
variable [Algebra (MvPolynomial (Fin d) K) A] [Module.Flat (MvPolynomial (Fin d) K) A]
variable (normal : J ↪ Fin d) [IsLocalization.Away (∏j,flatEquation (K:=K) (A:=A) normal j) S]
local notation "r" => flatEquation (K:=K) (A:=A) normal
local notation "u" => flatUnit (K:=K) (A:=A) (S:=S) normal
local notation "t" => chartFactor normal r
local notation "p" => ∏j,r j
variable (b : Module.Basis (Fin d) A Ω[A⁄K])
variable (hb : ∀ i,b i=D K A (algebraMap (MvPolynomial (Fin d) K) A (MvPolynomial.X i)))

/-- The localized logarithmic vector fields of an exact coordinate
frame commute. This provides the genuine relative exterior differential. -/
omit [Module.Flat (MvPolynomial (Fin d) K) A] in
theorem flat_log_commutes (i j : Fin d) :
    Function.Commute (frameDerivative (logBasis p normal b u) i) (frameDerivative (logBasis p normal b u) j) :=
  logBasis_closed p normal b r u (fun k => (flatUnit_val (K:=K) normal k).symm) (fun j => hb (normal j))
    (CartierFrameResidue.exactFrame_commutes b _ hb) i j

/-- In étale coordinates, without additional regularity, residue choices
or horizontal maps as inputs, the intrinsic pole-weight comparison
intertwines the exterior differential on every stratum. -/
theorem flatGradedFaceForms_chain {w q:ℕ} (α : ExteriorGrade (K:=K) A u (w+1+q) w)
    (T : ActiveFace (components normal) (w+1)) :
    flatGradedFaceForms (K:=K) (S:=S) normal b (fun j => hb (normal j)) w (q+1)
      (exteriorGradeD (logBasis p normal b u) (flat_log_commutes (S:=S) normal b hb) u (w+1+q) w α) T =
      (-1:ℤ)^(w+1) • frameExteriorD (orderedFaceCoframe t T.1.1 b
        (fun i hi => factor_normal normal b r (fun j => hb (normal j)) i (T.2 hi))) q
        (flatGradedFaceForms (K:=K) (S:=S) normal b (fun j => hb (normal j)) w q α T) :=
  gradedFaceForms_chain p normal b r u (fun j => (flatUnit_val (K:=K) normal j).symm) (fun j => hb (normal j))
    (injective_chart_localization (k:=K) normal S) (flat_log_commutes (S:=S) normal b hb)
    (fun s => transverse_chartFactor (k:=K) normal s Finset.univ (w+1))
    (fun s => transverse_chartFactor (k:=K) normal s Finset.univ (w+1)) α T


/-- On an actual polynomial-coordinate chart the target is the universal
relative de Rham differential on the scheme-theoretic intersection. -/
theorem flatGradedFaceForms_universal_chain {w q:ℕ} (α : ExteriorGrade (K:=K) A u (w+1+q) w)
    (T : ActiveFace (components normal) (w+1)) :
    flatGradedFaceForms (K:=K) (S:=S) normal b (fun j => hb (normal j)) w (q+1)
      (exteriorGradeD (logBasis p normal b u) (flat_log_commutes (S:=S) normal b hb) u (w+1+q) w α) T =
      (-1:ℤ)^(w+1) • deRhamDifferential (A:=K) q
        (flatGradedFaceForms (K:=K) (S:=S) normal b (fun j => hb (normal j)) w q α T) := by
  rw [flatGradedFaceForms_chain (S:=S) normal b hb α T]
  rw [UniversalExterior.frameExteriorD_eq_universal _ (faceFields_commute t T.1.1 b _ _ hb)]

end
end BinomialPowerSums.CartierCrossing
