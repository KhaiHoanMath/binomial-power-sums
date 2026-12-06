import BinomialPowerSums.AffineAcyclicResolution
import BinomialPowerSums.AffineHigherVanishing

/-! # Affine relative de Rham comparison in all degrees

On finite covers of distinguished opens, both the relative form sheaves and
injective sheaves have exact positive Čech rows. The adapted-class argument
therefore identifies ordinary relative de Rham cohomology with sheaf
hypercohomology in every degree. At the dimension of a block the resulting
isomorphism is the canonical comparison from its divergence quotient.
-/

namespace BinomialPowerSums.AffineRegular

open CategoryTheory CategoryTheory.Limits
open RelativeTopDeRham AffineCechLifting
noncomputable section
universe u
variable {K A : Type u} [Field K] [CommRing A]
set_option backward.isDefEq.respectTransparency false
attribute [local instance] HasDerivedCategory.standard

/-- The class defined by Čech exactness on all principal covers computes
derived global sections on the ambient affine scheme. -/
theorem principalCoverClass_adapted :
    AdaptedClass (globalSectionsFunctor K A) AcyclicOnPrincipalCovers where
  ofIso := acyclicOnPrincipalCovers_of_iso
  injectives := fun F _ => injective_acyclicOnPrincipalCovers F
  biprod := acyclicOnPrincipalCovers_biprod
  cokernel := acyclicOnPrincipalCovers_of_cokernel
  epi := epi_sections_of_principal_acyclic

/-- A nonnegative complex of sheaves acyclic on principal covers computes
its own derived global sections. -/
theorem isIso_derivedSectionsComparison_of_principal_acyclic
    (F : CochainComplex (VectorSheaf K A) ℕ) (hF : ∀ n, AcyclicOnPrincipalCovers (F.X n)) :
    IsIso (derivedSectionsComparison F) :=
  isIso_derivedSectionsComparison_of_adapted principalCoverClass_adapted F hF

/-- The comparison on cohomology for any such complex, in every integer degree. -/
theorem isIso_comparisonOnCohomology_of_principal_acyclic
    (F : CochainComplex (VectorSheaf K A) ℕ) (hF : ∀ n, AcyclicOnPrincipalCovers (F.X n))
    (q : ℤ) : IsIso (comparisonOnCohomology F q) := by
  have := isIso_derivedSectionsComparison_of_principal_acyclic F hF
  dsimp only [comparisonOnCohomology]
  infer_instance

/-- Ordinary sections of the standard relative de Rham complex represent
its total right derived global sections. -/
theorem isIso_chartDerivedSectionsComparison {t c : ℕ} (B : MvPolynomial (Index t c) K) :
    IsIso (derivedSectionsComparison (chartSheafComplex B finSumFinEquiv)) :=
  isIso_derivedSectionsComparison_of_adapted principalCoverClass_adapted _
    (fun q ↦ chart_acyclicOnPrincipalCovers B q)

/-- In every exterior degree, the canonical map from affine coordinate
cohomology to relative de Rham sheaf hypercohomology is invertible. -/
theorem isIso_chartCohomologyComparison {t c : ℕ} (B : MvPolynomial (Index t c) K) (q : ℕ) :
    IsIso (chartCohomologyComparison B finSumFinEquiv q) :=
  isIso_chartCohomologyComparison_of_adapted B finSumFinEquiv principalCoverClass_adapted
    (fun k ↦ chart_acyclicOnPrincipalCovers B k) q

/-- Reindexing the standard frame by an equality of dimensions preserves
the canonical comparison. This includes the volume frame of every period block. -/
theorem isIso_chartCohomologyComparison_finCongr {t c d : ℕ}
    (B : MvPolynomial (Index t c) K) (hd : t+c=d) (q : ℕ) :
    IsIso (chartCohomologyComparison B (finSumFinEquiv.trans (finCongr hd)) q) := by
  subst d
  have e : (finSumFinEquiv : Index t c ≃ _).trans (finCongr rfl) = finSumFinEquiv := by
    ext; rfl
  rw [e]
  exact isIso_chartCohomologyComparison B q

/-- In every positive block dimension, the divergence quotient used for
the period class is canonically isomorphic to the top hypercohomology. -/
theorem isIso_openTopComparison {t c n : ℕ} (B : MvPolynomial (Index t c) K)
    (hd : t+c=n+1) :
    IsIso (openTopComparison B (finSumFinEquiv.trans (finCongr hd))) := by
  have := isIso_chartCohomologyComparison_finCongr B hd (n+1)
  dsimp only [openTopComparison]
  infer_instance

/-- The top relative de Rham comparison as an isomorphism of vector spaces. -/
def openTopHypercohomologyIso {t c n : ℕ} (B : MvPolynomial (Index t c) K) (hd : t+c=n+1) :
    ModuleCat.of K (OpenTop B) ≅
      hypercohomology (chartSheafComplex B (finSumFinEquiv.trans (finCongr hd))) (n+1 : ℕ) :=
  letI := isIso_openTopComparison B hd
  asIso (openTopComparison B (finSumFinEquiv.trans (finCongr hd)))

end
end BinomialPowerSums.AffineRegular
