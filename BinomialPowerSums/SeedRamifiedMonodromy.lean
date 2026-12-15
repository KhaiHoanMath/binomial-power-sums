import BinomialPowerSums.SeedRamifiedSolutions
import BinomialPowerSums.SeedRamifiedVariation

/-! # Descent from monodromy in a ramified formal solution field

A full solution system in `ℂ((t))(log t)` and a bound on a positive
power of logarithm translation imply a rational residue bound on the
original module. The ramification, the chosen rotation of the parameter,
and the power of translation can all vary with the module.
-/

namespace BinomialPowerSums.GeometricObstruction.Ramified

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
local instance MonodromyDifferentialL : Differential L := ⟨laurentD⟩
local instance MonodromyCharZeroL : CharZero L := charZero_of_injective_algebraMap (algebraMap ℂ L).injective

open Polynomial
local notation "E" => QuarticJet.Frobenius.LogField
local notation "inc" => (@algebraMap (Polynomial L) (RatFunc L)
  (inferInstance : CommSemiring (Polynomial L)) (inferInstance : Semiring (RatFunc L)) inferInstance)

variable {e b n : ℕ} {he : 0 < e} {c : ℂ} {hc : c ≠ 0}

variable [Algebra QK E] [Differential E]
  {V : Type} [AddCommGroup V] [Module QK V] [FiniteDimensional QK V] {D : Connection QK V}

theorem independent_solutions (hf : D.FullSolutions E) :
    ∃ u : Fin (Module.finrank QK V) → V →ₗ[QK] E, (∀ i, D.IsSolution (u i)) ∧
      LinearIndependent E u := by
  classical
  let A := {f : V →ₗ[QK] E | D.IsSolution f}
  let u : A → V →ₗ[QK] E := fun f => f.val
  obtain ⟨ι,f,_,hspan,hi⟩ := exists_linearIndependent' E u
  have htop : ⊤ ≤ Submodule.span E (Set.range (u ∘ f)) := by
    rw [hspan,show Set.range u = A from Subtype.range_val]
    exact fun g _ => hf g
  let B := Module.Basis.mk hi htop
  have : Finite ι := hi.finite
  let := Fintype.ofFinite ι
  have hcard : Fintype.card ι = Module.finrank QK V := by
    rw [← Module.finrank_eq_card_basis B, Module.finrank_linearMap_self]
  let σ := (Fintype.equivFinOfCardEq hcard).symm
  exact ⟨(u ∘ f) ∘ σ,fun i => (f (σ i)).prop,hi.comp σ σ.injective⟩

/-- Local monodromy on the solution field after a finite cover suffices
for descent, even if the assumed bound only holds for a power of the turn. -/
theorem IsCover.hasFrame_of_monodromy (h : IsCover he hc)
    (σ : E ≃ₐ[QK] E) (hfix : ∀ a : L, σ (coefficient a) = coefficient a)
    (hturn : σ logarithm = logarithm + 1)
    (hf : D.FullSolutions E) (hm : D.MonodromyBound σ b) : HasFrameAt he D b := by
  obtain ⟨u,hu,hi⟩ := independent_solutions hf
  obtain ⟨m,hm,hv⟩ := hm
  apply h.hasFrame_of_family (Module.finBasis QK V) u hu hi
  intro i v
  obtain ⟨p,hp,hdeg⟩ := polynomial_of_variation hm (σ := σ) (F := L)
    hfix hturn _ (hv _ (hu i) v)
  rw [hp]
  exact rotate_polynomial hc p hdeg

end
end BinomialPowerSums.GeometricObstruction.Ramified
