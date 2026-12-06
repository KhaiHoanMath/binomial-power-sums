import BinomialPowerSums.AffineRelativeKatzOda
import BinomialPowerSums.DerivedCyclicPeriods

/-! # The Katz–Oda action on the derived period classes

On the relative affine torus–cube chart, lift a relative volume form to
an absolute form and differentiate. The coefficient of dz is the connection
on genuine top sheaf hypercohomology. The formula holds for every absolute
lift and applies componentwise to the period quotients of both recurrences.
-/

namespace BinomialPowerSums.HarmonicPeriods
open CategoryTheory RelativeTopDeRham RelativePeriodAlgebra AffineRegular
open AffineKatzOda PeriodSubquotient SignedBlockCoordinates
open Companions FactorCriterion MinimalSolutionTransfer CompanionBasis
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 6000
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] rationalParameter HasDerivedCategory.standard
attribute [local instance 2500] AffineKatzOda.rationalTower
local notation "K" => RatFunc ℚ
variable {s c q : ℕ} (hs : 0 < s)

private abbrev frame (c : ℕ) := positiveBlockFrame (c := c) hs

/-- The actual top sheaf hypercohomology class of a volume form on a period block. -/
def derivedFormClass (B : MvPolynomial (Index s c) K)
    (v : FrameForms B (frame hs c) (s+c-1+1)) : DerivedBlockTop hs B :=
  derivedBlockEquiv hs B (affineTopCohomologyEquiv B (frame hs c) (Submodule.Quotient.mk v))

theorem derivedFormClass_surjective (B : MvPolynomial (Index s c) K) :
    Function.Surjective (derivedFormClass hs B) :=
  (derivedBlockEquiv hs B).surjective.comp ((affineTopCohomologyEquiv B (frame hs c)).surjective.comp
    (Submodule.Quotient.mk_surjective _))

/-- Differentiation of an arbitrary absolute lift, followed by extraction of
its dz coefficient, gives the connection on its relative hypercohomology class. -/
theorem derivedBlock_connectingClass (B : MvPolynomial (Index s c) K)
    (w : AbsoluteRelativeForms B (frame hs c) (s+c-1+1)) :
    derivedFormClass hs B (normalForm B (frame hs c) (absoluteRelativeD B (frame hs c) _ w)) =
      (derivedBlockConnection hs B).deriv (derivedFormClass hs B (tangentForm B (frame hs c) w)) := by
  exact (congrArg (derivedBlockEquiv hs B) (openTop_connectingClass B (frame hs c) w)).trans
    (Connection.transport_horizontal (rationalConnection B) (derivedBlockEquiv hs B)
      (affineTopCohomologyEquiv B (frame hs c) (Submodule.Quotient.mk (tangentForm B (frame hs c) w))))

variable (P : Fin q → MvPolynomial (Bool × ℕ) ℚ)
variable (B : Fin q → (e : (Bool × ℕ) →₀ ℕ) → BlockPolynomial e)

/-- At any component represented by a lift, the derivative of a period tuple
is represented by the dz coefficient of its absolute differential. -/
def HasKatzOdaAction : Prop := ∀ (j : Fin q) (e : (P j).support),
  let C := clearedPole s e.val (B j e.val)
  ∀ (w : AbsoluteRelativeForms C (frame hs _) _) (y : DerivedPeriodSum hs P B),
    y.2 j e = derivedFormClass hs C (tangentForm C (frame hs _) w) →
    ((derivedSumConnection hs P B).deriv y).2 j e =
      derivedFormClass hs C (normalForm C (frame hs _) (absoluteRelativeD C (frame hs _) _ w))

theorem derivedSum_katzOda : HasKatzOdaAction hs P B := by
  intro j e C w y hy
  change (derivedBlockConnection hs C).deriv (y.2 j e) = _
  rw [hy]
  exact (derivedBlock_connectingClass hs C w).symm

/-- The cyclic germ quotient, with Katz–Oda's representative formula on
all components of its source connection. -/
def HasKatzOdaDerivedPeriodQuotient {q : ℕ} (u : ℕ → ℚ) (growth : ℝ) : Prop :=
  ∃ (P : Fin q → MvPolynomial (Bool × ℕ) ℚ)
    (A B : Fin q → (e : (Bool × ℕ) →₀ ℕ) → BlockPolynomial e) (p : Polynomial ℚ),
    HasKatzOdaAction hs P B ∧ ∀ z : ℂ, growth * ‖z‖ < 1 →
      HasCyclicJetQuotient (derivedSumConnection hs P B)
        (derivedSumEquiv hs P B (affineSumClass s P A B p)) (representativeJetMap u z)

theorem HasDerivedPeriodQuotient.katzOda {q : ℕ} {u : ℕ → ℚ} {growth : ℝ}
    (h : HasDerivedPeriodQuotient (q := q) hs u growth) :
    HasKatzOdaDerivedPeriodQuotient (q := q) hs u growth := by
  obtain ⟨P,A,B,p,hu⟩ := h
  exact ⟨P,A,B,p,derivedSum_katzOda hs P B,hu⟩

theorem ordinary_minimal_katzOda_derived_period_quotient {d : ℕ} (hexp : 1 < s)
    (Q : Fin (d+1) → RatFunc ℂ) (hl : Q (Fin.last d) ≠ 0)
    (hm : HasLeastRecurrenceOrder (fun n ↦ (ordinary (s+1) n : ℂ)) d)
    (hf : Ann Q (fun n ↦ (ordinary (s+1) n : ℂ)))
    (u : ℕ → ℚ) (hu : Ann Q (fun n ↦ (u n : ℂ))) :
    HasKatzOdaDerivedPeriodQuotient (q := ((s+1)+1)/2) (Nat.lt_trans Nat.zero_lt_one hexp) u ((2:ℝ)^(s+1)) :=
  HasDerivedPeriodQuotient.katzOda (Nat.lt_trans Nat.zero_lt_one hexp)
    (ordinary_minimal_derived_period_quotient hexp Q hl hm hf u hu)

theorem alternating_minimal_katzOda_derived_period_quotient {d : ℕ} (hexp : 1 < s)
    (Q : Fin (d+1) → RatFunc ℂ) (hl : Q (Fin.last d) ≠ 0)
    (hm : HasLeastRecurrenceOrder (fun n ↦ (alternating (s+1) n : ℂ)) d)
    (hf : Ann Q (fun n ↦ (alternating (s+1) n : ℂ)))
    (u : ℕ → ℚ) (hu : Ann Q (fun n ↦ (u n : ℂ))) :
    HasKatzOdaDerivedPeriodQuotient (q := (s+1)/2) (Nat.lt_trans Nat.zero_lt_one hexp) u (((2:ℝ)^(s+1))^2) :=
  HasDerivedPeriodQuotient.katzOda (Nat.lt_trans Nat.zero_lt_one hexp)
    (alternating_minimal_derived_period_quotient hexp Q hl hm hf u hu)
end
end BinomialPowerSums.HarmonicPeriods
