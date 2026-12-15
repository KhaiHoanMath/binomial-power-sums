import BinomialPowerSums.SeedClassicalCritical

/-! # A codimension-one condition on Taylor solutions at nonzero points -/

namespace BinomialPowerSums.SeedGalois

open scoped PowerSeries LaurentSeries RatFunc
attribute [local instance 2000] Ring.toIntAlgebra

def ManyTaylor (u : ℕ → ℂ) (d : ℕ) : Prop :=
  ∀ c : ℂ, c ≠ 0 → ∃ y : Fin (d-1) → ℂ⟦X⟧, LinearIndependent ℂ y ∧
    ∀ j, ∀ R : Fin (d+1) → FifthComplex.K, (∑ i, R i • ComplexSeed.jet u i.val) = 0 →
      (∑ i, (FormalLog.translation ℂ c (R i) : LaurentSeries ℂ) *
        PrimeJet.emb ((PowerSeries.derivative ℂ)^[i.val] (y j))) = 0

end BinomialPowerSums.SeedGalois
