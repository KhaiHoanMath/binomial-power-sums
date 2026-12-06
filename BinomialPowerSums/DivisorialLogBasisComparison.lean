import BinomialPowerSums.BasisQuasiIsomorphism
import BinomialPowerSums.DivisorialChartComplex

/-! # Gluing the logarithmic comparison from ring calculations on a basis -/
namespace BinomialPowerSums.DivisorialLog
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite GeneratedFormSheaf
noncomputable section
universe u
variable {K : Type u} [Field K] {X : Scheme.{u}} (p : X ⟶ Spec (.of K)) (U : Opens X)
set_option backward.isDefEq.respectTransparency false

/-- A basis of ring-level logarithmic comparisons gives the global
quasi-isomorphism into the ordinary direct image of forms. Only the comparison
on the rings of functions of the basis opens occurs in the hypotheses. -/
theorem fullToPunctured_quasiIso_of_basis {ι : Type u} (V : ι → Opens X)
    (basis : Opens.IsBasis (Set.range V))
    (units : ∀ i n, IsIso (puncturedUnit p U n (op (V i))))
    (charts : ∀ i, QuasiIso (localLogInclusion p U (op (V i)))) :
    QuasiIso (fullToPunctured p U) := by
  have h := BasisSheafification.quasiIso_of_basis V basis (preLogInclusion p U)
    (fun i => (localLogComparison_iff p U (op (V i)) (units i)).mp (charts i))
  rw [sheafify_preLogInclusion] at h
  exact (quasiIso_iff_comp_right (logarithmicInclusion p U) (ambientPuncturedIso p U).hom).2 h

end
end BinomialPowerSums.DivisorialLog
