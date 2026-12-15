import BinomialPowerSums.KatzOrderOperators
import BinomialPowerSums.KatzIntegralBound

/-!
# Choosing one order for a prescribed class

A cochain representative with the rational comparison identities
eventually defined over the orders can be realized over one restricted
order. Finiteness for the Čech rows and the local Cartan homotopies are
then simultaneous for all primes.
-/

namespace BinomialPowerSums.KatzOrder

open GeometricObstruction.Ramified.Arithmetic PeriodSubquotient RelativePeriodAlgebra
open Filter
open scoped Differential Classical
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] rationalParameter
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 50000
set_option synthInstance.maxSize 450
local notation "K" => RatFunc ℚ

open KaehlerLie Katz KatzCoherent
namespace ProjectiveAtlas

variable {σ : Type} [Fintype σ] [LinearOrder σ] (P : ProjectiveAtlas σ)

variable (L : ∀ U : Finset σ, U.Nonempty → Lift K (P.A U))

/-- A representative and a comparison on integral cycles. -/
abbrev Represents {E R : Type} [AddCommGroup E] [Module K E] [CommRing R] [Module R E]
    {F : ℕ → Presheaf σ R} (D : Connection K E) (j : ℕ) (v : E)
    (x : Term F j) (O : Operators F) : Prop :=
  ∃ (h : O.Valid j) (π : Classes (Operators.band h) (euler D)),
    (∀ y : Term F j, O.diff j y = 0 → ∀ a : R, π.π (a • y) = a • π.π y) ∧
    O.diff j x = 0 ∧ π.π x = v

/-- The rational comparison need only provide an integral representative
and identify the two differentials and connection on cycles. -/
theorem realized {E : Type} [AddCommGroup E] [Module K E] {D : Connection K E}
    {j : ℕ} {v : E}
    (hP : ∀ U : Finset σ, U.Nonempty → Algebra.FormallySmooth K (P.A U))
    (ht : ∀ (n : ℕ) (s : Finset K) (U : Finset σ) (x : (P.presheaf s n).M U),
      ∀ p : ℕ, p.Prime → p • x = 0 → x = 0)
    (hv : ∀ᶠ s : Finset K in atTop, ∃ x : Term (P.presheaf s) j,
      ∀ O : Operators (P.presheaf s), P.Formulas L s O → Represents D j v x O) :
    Realized σ D j v := by
  obtain ⟨w,hw⟩ := eventually_atTop.mp ((P.operators L hP).and (P.small.and hv))
  obtain ⟨s,hs,hr⟩ := restricted_order w
  obtain ⟨hop,hsm,x,hx⟩ := hw s hs
  obtain ⟨O,hf,hc⟩ := hop hr
  obtain ⟨h,π,hπ,hclosed,he⟩ := hx O hf
  exact ⟨s,P.presheaf s,O,h,π,hπ,fun n _ => hsm n (j-n),
    fun p hp U n y => ht n s U y p hp,hc,x,hclosed,he⟩

end ProjectiveAtlas
end
end BinomialPowerSums.KatzOrder
