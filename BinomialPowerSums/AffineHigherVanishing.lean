import BinomialPowerSums.AffineBasisCech
import BinomialPowerSums.AffineCechAcyclicClass
import BinomialPowerSums.AffineDimensionShift
import BinomialPowerSums.InjectiveCech

/-! # Higher sheaf cohomology of the affine relative form sheaves

The principal-open cover criterion applies to the explicit frame of each
relative form sheaf. Injective vector sheaves satisfy the same criterion.
Dimension shifting along an injective resolution then gives vanishing of
the actual higher derived functors, on the spectrum and on each principal open.
-/

namespace BinomialPowerSums.AffineCechLifting

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace AlgebraicGeometry
open AffineRegular RelativeTopDeRham
noncomputable section
universe u
variable {K R : Type u} [Field K] [CommRing R]
set_option backward.isDefEq.respectTransparency false

theorem injective_acyclicOnPrincipalCovers (F : VectorSheaf K R) [Injective F] :
    AcyclicOnPrincipalCovers F := by
  intro b ι _ f cover p a ha
  exact injective_row_exact f F p a ha

theorem chart_acyclicOnPrincipalCovers {t c : ℕ} (B : MvPolynomial (Index t c) K) (q : ℕ) :
    AcyclicOnPrincipalCovers (chartFormTerm B q) := by
  intro b ι _ f cover n a ha
  exact chart_principal_cocycles B q b f cover n a ha

/-- The higher derived functors of evaluation on any principal open vanish
for a sheaf whose positive Čech rows are exact on principal covers. -/
theorem isZero_rightDerived_principal {F : VectorSheaf K R}
    (hF : AcyclicOnPrincipalCovers F) (b : R) (n : ℕ) :
    IsZero (((sectionFunctor (K := K) (PrimeSpectrum.basicOpen b)).rightDerived (n+1)).obj F) := by
  apply isZero_rightDerived_succ_of_acyclicClass (sectionFunctor (K := K) (PrimeSpectrum.basicOpen b))
    (AcyclicOnPrincipalCovers (K := K) (R := R))
    (fun S hS h => epi_principal_sections_of_acyclic S hS h b) _ _ hF n
  intro S hS hI h₁
  exact acyclicOnPrincipalCovers_of_cokernel S hS h₁ (injective_acyclicOnPrincipalCovers _)

/-- Every positive derived functor of global sections vanishes on every
exterior degree of the torus–cube relative form sheaf. -/
theorem chart_isZero_rightDerived_succ {t c : ℕ} (B : MvPolynomial (Index t c) K)
    (q n : ℕ) :
    IsZero (((globalSectionsFunctor K (OpenRing B)).rightDerived (n+1)).obj (chartFormTerm B q)) := by
  have hb := isZero_rightDerived_principal (chart_acyclicOnPrincipalCovers B q) 1 n
  simpa only [PrimeSpectrum.basicOpen_one] using hb

/-- On every distinguished open of the same chart, in every exterior
degree, all positive derived section functors also vanish. -/
theorem chart_isZero_rightDerived_principal {t c : ℕ} (B : MvPolynomial (Index t c) K)
    (q : ℕ) (b : OpenRing B) (n : ℕ) :
    IsZero (((sectionFunctor (K := K) (PrimeSpectrum.basicOpen b)).rightDerived (n+1)).obj
      (chartFormTerm B q)) :=
  isZero_rightDerived_principal (chart_acyclicOnPrincipalCovers B q) b n

end
end BinomialPowerSums.AffineCechLifting
