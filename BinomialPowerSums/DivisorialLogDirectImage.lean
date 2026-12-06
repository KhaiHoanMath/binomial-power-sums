import BinomialPowerSums.DivisorialLogSheaf
import BinomialPowerSums.DivisorialLogEquations

/-! # The punctured de Rham target of the logarithmic filtration
The target is the ordinary sheaf direct image of the restricted complex.
On a principal chart the generators are computed by the regular prime
equations of its boundary.
-/
namespace BinomialPowerSums.DivisorialLog
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open UniversalExterior GeneratedFormSheaf LogBoundary
open scoped ExteriorAlgebra
noncomputable section
universe u
variable {K : Type u} [Field K]
set_option backward.isDefEq.respectTransparency false

/-- For the canonical map to the localization, the intrinsic generators
can be computed with the finite prime equations of a chart. -/
theorem ringWeight_prime {A S I : Type u} [CommRing A] [CommRing S]
    [Algebra K A] [Algebra K S] [Algebra A S] [IsScalarTower K A S] [Fintype I]
    (t : I → A) [IsLocalization.Away (∏ i, t i) S]
    (ht : ∀ i, Prime (t i)) (hreg : ∀ i, IsLeftRegular (t i)) (n w : ℕ) :
    ringWeight (IsScalarTower.toAlgHom K A S) n w =
      (weight (K := K) (A := A) (equationUnit (S := S) t) n w).restrictScalars K := by
  unfold ringWeight
  have hAlg : (IsScalarTower.toAlgHom K A S).toRingHom.toAlgebra = (inferInstance : Algebra A S) :=
    toAlgebra_algebraMap
  simp only [hAlg, IsScalarTower.coe_toAlgHom']
  exact congrArg (fun M => Submodule.restrictScalars K M)
    (divisorialWeight_eq_primeEquations_of_regular (K := K) (S := S) t ht hreg n w)

variable {X : Scheme.{u}} (p : X ⟶ Spec (.of K)) (U : Opens X)

private abbrev puncturedFunctor := U.isOpenEmbedding.sheafPullback (ModuleCat.{u} K) ⋙
  TopCat.Sheaf.pushforward (ModuleCat.{u} K) U.inclusion'

private abbrev C := SchemeForms.regularAlgebras p

/-- The ordinary direct image of the restriction of each ambient sheaf
of relative differentials, with its exterior differential. -/
def puncturedComplex : CochainComplex (TopCat.Sheaf (ModuleCat.{u} K) X) ℕ :=
  CochainComplex.of (fun n => (puncturedFunctor (K := K) U).obj (formSheaf (C p) n))
    (fun n => (puncturedFunctor (K := K) U).map (sheafDifferential (C p) n)) (by
      intro n
      rw [← Functor.map_comp]
      have h : sheafDifferential (C p) n ≫ sheafDifferential (C p) (n+1) = 0 := by
        rw [sheafDifferential, sheafDifferential, ← Functor.map_comp, presheafDifferential_squared, Functor.map_zero]
      rw [h]
      rfl)

private theorem puncturedComplex_d (n : ℕ) : (puncturedComplex p U).d n (n+1) =
    (puncturedFunctor (K := K) U).map (sheafDifferential (C p) n) := by
  apply CochainComplex.of_d

/-- Sheafifying forms on the open intersection recovers their ordinary direct image. -/
def ambientPuncturedIso : ambientComplex (onComplement p U) (onComplementD p U) (onComplementD_squared p U) ≅
    puncturedComplex p U := by
  let J := Opens.grothendieckTopology (TopCat.of X)
  let D := ModuleCat.{u} K
  refine HomologicalComplex.Hom.isoOfComponents
    (fun n => asIso ((sheafificationAdjunction J D).counit.app
      ((puncturedFunctor (K := K) U).obj (formSheaf (C p) n)))) ?_
  rintro n j rfl
  change _ ≫ (puncturedComplex p U).d n (n+1) =
    (presheafToSheaf J D).map ((CochainComplex.of _ _ _).d n (n+1)) ≫ _
  rw [puncturedComplex_d, CochainComplex.of_d]
  exact ((sheafificationAdjunction J D).counit.naturality
    ((puncturedFunctor (K := K) U).map (sheafDifferential (C p) n))).symm

/-- The weight filtration maps to the ordinary direct image of forms. -/
def toPunctured (w : ℕ) : weightComplex p U w ⟶ puncturedComplex p U :=
  inclusion p U w ≫ (ambientPuncturedIso p U).hom

theorem toPunctured_mono (w n : ℕ) : Mono ((toPunctured p U w).f n) := by
  change Mono (((inclusion p U w).f n) ≫ ((ambientPuncturedIso p U).hom.f n))
  have := inclusion_mono p U w n
  infer_instance

theorem transition_toPunctured {v w : ℕ} (h : v ≤ w) :
    transition p U h ≫ toPunctured p U w = toPunctured p U v := by
  simp only [toPunctured, ← Category.assoc, transition_inclusion]

end
end BinomialPowerSums.DivisorialLog
