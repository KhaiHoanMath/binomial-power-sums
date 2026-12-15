import BinomialPowerSums.SeedRamifiedParameters
import BinomialPowerSums.SeedRamifiedVariation
import BinomialPowerSums.GeometricObstructionLongBlock
import BinomialPowerSums.SeedPropagationSeeds

/-! # The two unramified alternating exceptions

On a simple module a logarithmic solution with a block as long as the
rank gives a full system by successive variations. The signed equations
at exponents two and three have this property already before pullback.
-/

namespace BinomialPowerSums.GeometricObstruction.Ramified.Unramified

open QuarticJet QuarticJet.Frobenius PrimeJet CompanionJets PeriodSubquotient RelativePeriodAlgebra
open scoped Differential PowerSeries LaurentSeries RatFunc Polynomial
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] rationalParameter baseAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000
local notation "QK" => RatFunc ℚ
local notation "z" => (RatFunc.X : QK)
local instance : Differential L := ⟨laurentD⟩
local instance : CharZero L := charZero_of_injective_algebraMap (algebraMap ℂ L).injective

open Polynomial
local notation "E" => QuarticJet.Frobenius.LogField
local notation "inc" => (@algebraMap (Polynomial L) (RatFunc L)
  (inferInstance : CommSemiring (Polynomial L)) (inferInstance : Semiring (RatFunc L)) inferInstance)

variable {e b n : ℕ} {he : 0 < e} {c : ℂ} {hc : c ≠ 0}

open FrobeniusVariations DifferentialBound SeedSharp
attribute [local instance] logBaseAlgebra
local instance : Differential E := ⟨QuarticJet.Frobenius.logDerivative⟩

variable {V : Type} [AddCommGroup V] [Module QK V] {D : Connection QK V}

/-- No ramification is needed when the single block fills the entire rank. -/
theorem frame_of_long_block {q : ℕ} (hs : D.Simple) (hq : Module.finrank QK V = q+1)
    (hb : D.HasLongBlock monodromy q) : HasFrameAt (by decide : 0 < 1) D (q+1) := by
  obtain ⟨f,hf,v,hz,hn⟩ := hb
  have hv : v ≠ 0 := by
    intro h
    rw [h,map_zero,Function.iterate_fixed (variation_zero _)] at hn
    exact hn rfl
  have hfull : D.cyclic v = ⊤ := by
    rcases hs.2 (D.cyclic v) (fun _ hw => D.cyclic_stable v hw) with h|h
    · have hm : v ∈ D.cyclic v := Submodule.subset_span ⟨0,rfl⟩
      rw [h,Submodule.mem_bot] at hm
      exact (hv hm).elim
    · exact h
  have : FiniteDimensional QK V :=
    FiniteDimensional.of_finrank_pos (by rw [hq]; exact Nat.succ_pos _)
  let B := Module.finBasisOfFinrankEq QK V hq
  let u (i : Fin (q+1)) := (variationFunctional^[i.val]) f
  refine ordinary_cover.hasFrame_of_cyclic B hfull u
    (fun i => variationFunctional_iterate_isSolution hf i.val) ?_ ?_
  · simpa only [u,variationFunctional_iterate] using variation_independent q (f v) hz hn
  · intro i
    apply polynomial_of_variation (σ := monodromy) (by decide : 0 < 1)
      monodromy_coefficient monodromy_logarithm
    rw [pow_one,show u i v = (variation monodromy)^[i.val] (f v) from
      variationFunctional_iterate _ _ _,← Function.iterate_add_apply,add_comm,
      Function.iterate_add_apply,hz,Function.iterate_fixed (variation_zero _)]

theorem small_alternating {r : ℕ} (hr : 2 ≤ r) (hr' : r ≤ 3)
    (hμ : IsLeast {j | HasRationalOrderAtMost j (signedPrimary r)} n)
    {R : Fin (n+1) → QK} (hR : RationalOperatorAnnihilates R (signedPrimary r))
    (hl : R (Fin.last n) ≠ 0) :
    HasFrameAt (by decide : 0 < 1) (scalarOperatorConnection (differentialCoefficients R)) (r-1) := by
  have hn : n = r-2+1 := by
    rw [hμ.unique (alternating_least r hr)]
    interval_cases r <;> decide
  rw [show r-1 = r-2+1 by omega]
  exact frame_of_long_block (SeedPropagation.minimal_operator_simple hμ
    (SeedPropagation.alternating_simple r hr) hR hl)
    ((finrank_minimalOperatorQuotient hμ hR hl).trans hn) (alternating_long_block hr hR)

end
end BinomialPowerSums.GeometricObstruction.Ramified.Unramified
