import BinomialPowerSums.KatzLatticeDegree
import BinomialPowerSums.KatzSharpCurvature
import BinomialPowerSums.KatzReductionBasis

/-!
# Nilpotence in projective degree j

The Euler p-curvature is an endomorphism over the reduced coefficient
ring. Its (j+1)st power vanishes. A seed of exponent r in degree r−2
forces the bound to be sharp at all sufficiently large primes, even
when the ambient projective constituent is larger than the seed.
-/

namespace BinomialPowerSums.Katz

open GeometricObstruction.Ramified.Arithmetic PeriodSubquotient RelativePeriodAlgebra
open Filter KatzCoherent KatzOrder
open scoped Differential
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] rationalParameter
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 85000
set_option synthInstance.maxSize 450
local notation "K" => RatFunc ℚ

variable {V : Type} [AddCommGroup V] [Module K V]
    {D : Connection K V} {j : ℕ} {s : Finset K}

open AlgebraicGeometry CategoryTheory UniversalExterior ParameterCotangent
open DifferentialBound DifferentialEquation HarmonicPeriods DivisorialLog
attribute [local instance] HasDerivedCategory.standard

/-- A uniform nilpotence assertion on reductions of a single model of D. -/
def NilpotentOfOrder (D : Connection K V) (b : ℕ) : Prop :=
  ∃ (n : ℕ) (B : Module.Basis (Fin n) K V) (R : Model D B)
    (hr : RestrictedOrder R.generators),
    (RatFunc.X : K)⁻¹ ∈ orderRing R.generators ∧
    (∀ᶠ l : ℕ in atTop, l.Prime → Nontrivial (R.ResidueRing l)) ∧
    ∀ l : ℕ, ∀ hp : l.Prime, (R.pCurvature hr hp)^b = 0

theorem Lattice.nilpotence {M : Submodule (orderRing s) V} (h : Lattice D j M) :
    NilpotentOfOrder D (j+1) := by
  obtain ⟨_,n,B,R,hr,hu,hd⟩ := h.free
  exact ⟨n,B,R,hr,hu,R.residue_eventually,fun l hp => R.pCurvature_pow hr hp (hd l hp)⟩

theorem projective_nilpotence (hd : ProjectiveDegree j D) :
    NilpotentOfOrder D (j+1) := by
  obtain ⟨_,_,_,h⟩ := projective_lattice hd
  exact h.nilpotence

theorem gauss_manin_nilpotence {τ : Type} [Fintype τ] [LinearOrder τ] {Y : Scheme.{0}}
    (p : Y ⟶ Spec (.of K)) [Smooth p]
    (e : Y ⟶ ProjectivePolynomialChart.projectiveSpace τ K) [IsClosedImmersion e]
    (he : e ≫ ProjectivePolynomialChart.structureMap τ K = p) (j : ℕ) :
    NilpotentOfOrder (gaussManinConnection p j) (j+1) := by
  obtain ⟨_,_,h⟩ := KatzProjective.common_lattices p e he
  obtain ⟨_,hM⟩ := h j
  exact hM.nilpotence

variable {r μ : ℕ} {u : ℕ → ℚ} {A : Fin (μ+1) → K}
  (hr : 2 ≤ r)
  (hu : u ∈ ({fun n => (ordinary r n : ℚ), fun n => (alternating r n : ℚ)} :
    Set (ℕ → ℚ)))
  (hμ : IsLeast {i | HasRationalOrderAtMost i (PowerSeries.mk u)} μ)
  (hA : RationalOperatorAnnihilates A (PowerSeries.mk u)) (hl : A (Fin.last μ) ≠ 0)

include hr hu hμ hA hl

/-- A maximal logarithmic block forces the full exponent at almost all primes. -/
theorem sharp_of_seed (hd : ProjectiveDegree (r-2) D)
    (hs : (scalarOperatorConnection (differentialCoefficients A)).IsSubquotientOf D) :
    ExactIndex D (r-1) := by
  obtain ⟨_,_,_,h⟩ := projective_lattice hd
  rw [show r-1 = r-2+1 by omega]
  apply h.exactIndex
  intro hc
  have he : r-1 ≤ r-2 := by
    rcases Set.mem_insert_iff.mp hu with rfl|hu'
    · exact ordinary_curvature_lower hr hμ hA hl hc hs
    · obtain rfl := Set.mem_singleton_iff.mp hu'
      exact alternating_curvature_lower hr hμ hA hl hc hs
  omega

end
end BinomialPowerSums.Katz
