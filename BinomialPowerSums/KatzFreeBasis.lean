import BinomialPowerSums.KatzIntegralBound
import Mathlib.LinearAlgebra.Basis.SMul

/-!
# One basis and one order for all projected integral cycles

An order module that contains a nonzero multiple of every vector spans
the rational space. If this module is finitely generated, choose a finite
basis inside it and enlarge the order once for all coordinate tests.
-/

namespace BinomialPowerSums.Katz

open GeometricObstruction.Ramified.Arithmetic
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 75000
local notation "K" => RatFunc ℚ

variable {V : Type} [AddCommGroup V] [Module K V] {s : Finset K}

/-- Finite generation together with denominator clearing implies finite
dimension over the rational function field. -/
theorem finite_of_multiples (M : Submodule (orderRing s) V) (hM : M.FG)
    (hv : ∀ v : V, ∃ c : orderRing s, c.val ≠ 0 ∧ c • v ∈ M) :
    FiniteDimensional K V := by
  obtain ⟨u,hu⟩ := hM
  let N := Submodule.span K (u : Set V)
  have hN : M ≤ N.restrictScalars (orderRing s) := by
    rw [←hu]
    exact Submodule.span_le.mpr fun _ hx => Submodule.subset_span hx
  apply Module.finite_def.mpr
  refine ⟨u,top_unique ?_⟩
  intro v _
  obtain ⟨c,hc,hcv⟩ := hv v
  have h : c.val • v ∈ N := hN hcv
  simpa only [inv_smul_smul₀ hc] using N.smul_mem c.val⁻¹ h

/-- The lattice of a suitable basis contains the entire integral module
after a single finite enlargement of the coefficient ring. -/
theorem free_basis (M : Submodule (orderRing s) V) (hM : M.FG)
    (hv : ∀ v : V, ∃ c : orderRing s, c.val ≠ 0 ∧ c • v ∈ M) :
    FiniteDimensional K V ∧ ∃ n : ℕ, ∃ B : Module.Basis (Fin n) K V,
      (∀ i, B i ∈ M) ∧ ∃ t : Finset K, ∀ v ∈ M, v ∈ orderLattice B t := by
  classical
  have hfin := finite_of_multiples M hM hv
  let b := Module.finBasis K V
  choose c hc hm using fun i => hv (b i)
  let B := b.unitsSMul fun i => Units.mk0 (c i).val (hc i)
  refine ⟨hfin,_,B,?_,?_⟩
  · intro i
    rw [show B i = _ from Module.Basis.unitsSMul_apply i]
    exact hm i
  · choose t ht using fun i => integral_test hM (B.coord i)
    refine ⟨Finset.univ.biUnion t,?_⟩
    intro v hv i
    have hle : orderRing (t i) ≤ orderRing (Finset.univ.biUnion t) :=
      Algebra.adjoin_mono (Finset.coe_subset.mpr
        (Finset.subset_biUnion_of_mem t (Finset.mem_univ i)))
    exact hle (ht i v hv)

end
end BinomialPowerSums.Katz
