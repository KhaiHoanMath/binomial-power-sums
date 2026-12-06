import BinomialPowerSums.AffineHypercohomologyAll
import BinomialPowerSums.SheafCyclicPeriods

/-! # Period quotients from derived global sections

The period class on each torus–cube block lies in the actual top
hypercohomology of its complex of relative differential sheaves. We use
the affine comparison isomorphism to transport the coefficientwise
parameter connection. With this connection the tuple of the derived
classes, together with its finite polynomial correction, maps horizontally
onto the cyclic differential module of every ordinary or alternating
rational representative.
-/

namespace BinomialPowerSums.PeriodSubquotient
open scoped Differential
noncomputable section

variable {k V W : Type*} [Field k] [Differential k] [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W]

/-- The connection transported through a linear isomorphism. -/
def Connection.transport (D : Connection k V) (e : V ≃ₗ[k] W) : Connection k W where
  deriv := e.toAddEquiv.toAddMonoidHom.comp (D.deriv.comp e.symm.toAddEquiv.toAddMonoidHom)
  leibniz a y := by
    change e (D.deriv (e.symm (a • y))) = _ + _
    rw [map_smul, D.leibniz, map_add, map_smul, map_smul, e.apply_symm_apply]
    rfl

theorem Connection.transport_horizontal (D : Connection k V) (e : V ≃ₗ[k] W) :
    D.Horizontal (D.transport e) e.toLinearMap := by
  intro x
  change e (D.deriv x) = e (D.deriv (e.symm (e x)))
  rw [e.symm_apply_apply]

end
end BinomialPowerSums.PeriodSubquotient

namespace BinomialPowerSums.HarmonicPeriods

open Filter PeriodSubquotient SignedBlockCoordinates RelativeTopDeRham RelativePeriodAlgebra
open AffineRegular Companions FactorCriterion MinimalSolutionTransfer CompanionBasis
open scoped Topology
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] rationalParameter
attribute [local instance] HasDerivedCategory.standard
local notation "K" => RatFunc ℚ

variable {s c q : ℕ}

/-- The actual top sheaf hypercohomology of a period block. -/
abbrev DerivedBlockTop (hs : 0 < s) (B : MvPolynomial (Index s c) K) :=
  hypercohomology (chartSheafComplex B (positiveBlockFrame hs)) (s+c-1+1 : ℕ)

/-- The canonical map from the affine period module to derived cohomology,
as a linear equivalence. -/
def derivedBlockEquiv (hs : 0 < s) (B : MvPolynomial (Index s c) K) :
    OpenTop B ≃ₗ[K] DerivedBlockTop hs B :=
  (openTopHypercohomologyIso B (n := s+c-1) (by omega)).toLinearEquiv

/-- On one block the parameter connection is induced from the lift fixing the
torus and cube coordinates, using the canonical top comparison. -/
def derivedBlockConnection (hs : 0 < s) (B : MvPolynomial (Index s c) K) :
    Connection K (DerivedBlockTop hs B) :=
  (rationalConnection B).transport (derivedBlockEquiv hs B)

variable (hs : 0 < s) (P : Fin q → MvPolynomial (Bool × ℕ) ℚ)
variable (B : Fin q → (e : (Bool × ℕ) →₀ ℕ) → BlockPolynomial e)

/-- Finite sum of top hypercohomology groups, including the scalar correction. -/
abbrev DerivedPeriodSum := K × ((j : Fin q) → (e : (P j).support) →
  DerivedBlockTop hs (clearedPole s e.val (B j e.val)))

instance derivedPeriodSumModule : Module K (DerivedPeriodSum hs P B) := by
  unfold DerivedPeriodSum
  infer_instance

/-- The canonical isomorphism applied to each component of the period tuple. -/
def derivedSumEquiv : AffinePeriodSum s P B ≃ₗ[K] DerivedPeriodSum hs P B :=
  (LinearEquiv.refl K K).prodCongr (LinearEquiv.piCongrRight fun j =>
    LinearEquiv.piCongrRight fun e : (P j).support =>
      derivedBlockEquiv hs (clearedPole s e.val (B j e.val)))

/-- Transport the total affine connection by the componentwise comparison. -/
def derivedSumConnection : Connection K (DerivedPeriodSum hs P B) :=
  (affineSumConnection s P B).transport (derivedSumEquiv hs P B)

theorem derivedSumEquiv_horizontal : (affineSumConnection s P B).Horizontal
    (derivedSumConnection hs P B) (derivedSumEquiv hs P B).toLinearMap :=
  Connection.transport_horizontal _ _

/-- A generating germ is the horizontal cyclic quotient determined by the
derived period classes in one finite expansion. -/
def HasDerivedPeriodQuotient {q : ℕ} (u : ℕ → ℚ) (growth : ℝ) : Prop :=
  ∃ (P : Fin q → MvPolynomial (Bool × ℕ) ℚ)
    (A B : Fin q → (e : (Bool × ℕ) →₀ ℕ) → BlockPolynomial e) (p : Polynomial ℚ),
    ∀ z : ℂ, growth * ‖z‖ < 1 → HasCyclicJetQuotient (derivedSumConnection hs P B)
      (derivedSumEquiv hs P B (affineSumClass s P A B p)) (representativeJetMap u z)

set_option maxHeartbeats 1500000 in
theorem HasAffinePeriodQuotientOn.derived_quotient {b : Fin q → ℚ} {u : ℕ → ℚ}
    {growth : ℝ} (h : HasAffinePeriodQuotientOn s b u growth) :
    HasDerivedPeriodQuotient (q := q) hs u growth := by
  obtain ⟨P,A,B,p,_,hP⟩ := h
  refine ⟨P,A,B,p, fun z hz ↦ ?_⟩
  let e := derivedSumEquiv hs P B
  apply (hP z hz).2.2.pullback e.symm.toLinearMap _ (e.symm_apply_apply _)
  intro y
  change e.symm (e ((affineSumConnection s P B).deriv (e.symm y))) = _
  rw [e.symm_apply_apply]
  rfl

/-- Derived relative period quotient for every rational representative of an
ordinary minimal-recurrence solution of exponent at least three. -/
theorem ordinary_minimal_derived_period_quotient {d : ℕ} (hexp : 1 < s)
    (Q : Fin (d+1) → RatFunc ℂ) (hl : Q (Fin.last d) ≠ 0)
    (hm : HasLeastRecurrenceOrder (fun n ↦ (ordinary (s+1) n : ℂ)) d)
    (hf : Ann Q (fun n ↦ (ordinary (s+1) n : ℂ)))
    (u : ℕ → ℚ) (hu : Ann Q (fun n ↦ (u n : ℂ))) :
    HasDerivedPeriodQuotient (q := ((s+1)+1)/2) (Nat.lt_trans Nat.zero_lt_one hexp) u ((2:ℝ)^(s+1)) := by
  obtain ⟨_, _, H⟩ := ordinary_minimal_affine_quotient Q hl hm hf u hu
  exact H.derived_quotient (Nat.lt_trans Nat.zero_lt_one hexp)

/-- The same derived quotient in the normalized alternating variable. -/
theorem alternating_minimal_derived_period_quotient {d : ℕ} (hexp : 1 < s)
    (Q : Fin (d+1) → RatFunc ℂ) (hl : Q (Fin.last d) ≠ 0)
    (hm : HasLeastRecurrenceOrder (fun n ↦ (alternating (s+1) n : ℂ)) d)
    (hf : Ann Q (fun n ↦ (alternating (s+1) n : ℂ)))
    (u : ℕ → ℚ) (hu : Ann Q (fun n ↦ (u n : ℂ))) :
    HasDerivedPeriodQuotient (q := (s+1)/2) (Nat.lt_trans Nat.zero_lt_one hexp) u (((2:ℝ)^(s+1))^2) := by
  obtain ⟨_, _, H⟩ := alternating_minimal_affine_quotient (Nat.lt_trans Nat.zero_lt_one hexp) Q hl hm hf u hu
  exact H.derived_quotient (Nat.lt_trans Nat.zero_lt_one hexp)

end
end BinomialPowerSums.HarmonicPeriods
