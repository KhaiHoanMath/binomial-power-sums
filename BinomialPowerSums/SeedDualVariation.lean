import BinomialPowerSums.SeedDualAffine
import BinomialPowerSums.SeedConifoldSimple

/-!
# A simple leading zero and one branched solution imply rank one

The common rational equation may have higher order than the minimal
equation. No independence assumption on additional local solutions is
needed.
-/

namespace BinomialPowerSums.SeedDual

open PeriodSubquotient ComplexSeed SeedGalois
open FifthComplex (K L)
open scoped Differential RatFunc PowerSeries
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] FifthComplex.parameter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000


variable {n d : ℕ} {E F : Type} [Field E] [Field F] [Algebra K E] [Algebra K F]
  [Algebra ℂ E] [Algebra ℂ F] [Differential E] [Differential F] [IsScalarTower ℂ K E]
  [IsScalarTower ℂ K F] [DifferentialAlgebra K E] [DifferentialAlgebra K F]

theorem simple_variation (C : Frame n E) (u : ℕ → ℂ) (hm : Least u n)
    (hC : C.D = connection hm) (hn : 0 < n)
    (hc : ∀ a : F, a′ = 0 ↔ ∃ c : ℂ, a = algebraMap ℂ F c)
    (σ : automorphisms F) (x : F) (hx : σ.val x ≠ x) (hs : LocalSolution u n x)
    (ι : ℂ⟦X⟧ →ₐ[ℂ] F) (hι : ∀ p : ℂ⟦X⟧, ι (PowerSeries.derivative ℂ p) = (ι p)′)
    (hfix : ∀ p, σ.val (ι p) = ι p)
    (P : Fin (d+2) → ℂ⟦X⟧)
    (h0 : PowerSeries.constantCoeff (P (Fin.last (d+1))) = 0)
    (h1 : PowerSeries.coeff 1 (P (Fin.last (d+1))) ≠ 0)
    (R : Fin (d+2) → K) (hR : ∀ j, ι (P j) = algebraMap K F (R j))
    (hu : ∑ i,R i • jet u i.val = 0) :
    RankOneVariation C.image := by
  obtain ⟨y,hi,hy,he⟩ := fixed_solutions d σ ι hι hfix P h0 h1 R hR
  have hr : R (Fin.last (d+1)) ≠ 0 := by
    intro hz
    have hp := hR (Fin.last (d+1))
    rw [hz,map_zero,← map_zero ι] at hp
    exact h1 (by rw [injective_taylor ι hι hp,map_zero])
  exact C.simple_variation u hm hC hn hc σ x hx hs y hi hy R hr hu he

end
end BinomialPowerSums.SeedDual
