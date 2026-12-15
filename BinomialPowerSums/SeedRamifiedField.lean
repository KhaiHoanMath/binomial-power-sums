import BinomialPowerSums.SeedRamifiedMonodromy

/-! # The standard ramified differential field

For each positive integer `e`, use `ℂ((t))(log t)` with `z = t^e` and
derivative `(t/(e z)) ∂_t`, fixing the ordinary derivative on `ℚ(z)`.
Translation by one of `log t` is an automorphism over this base.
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
local instance FieldDifferentialL : Differential L := ⟨laurentD⟩
local instance FieldCharZeroL : CharZero L := charZero_of_injective_algebraMap (algebraMap ℂ L).injective

open Polynomial
local notation "E" => QuarticJet.Frobenius.LogField
local notation "inc" => (@algebraMap (Polynomial L) (RatFunc L)
  (inferInstance : CommSemiring (Polynomial L)) (inferInstance : Semiring (RatFunc L)) inferInstance)

variable {e b n : ℕ} {he : 0 < e} {c : ℂ} {hc : c ≠ 0}

namespace Standard

/-- Scalar extension by `z = t^e`. -/
@[instance_reducible] def algebra (he : 0 < e) : Algebra QK E :=
  (coefficient.comp ((pull he).comp baseMap)).toAlgebra

/-- The rescaling factor for differentiation with respect to `z`. -/
def scale (he : 0 < e) : E :=
  ((e : E) * coefficient (pull he (baseMap z)))⁻¹ * coefficient x

@[instance_reducible] def differential (he : 0 < e) : Differential E :=
  ⟨scale he • QuarticJet.Frobenius.logDerivative⟩

variable (he : 0 < e)

theorem denominator_ne : (e : E) * coefficient (pull he (baseMap z)) ≠ 0 :=
  mul_ne_zero (by exact_mod_cast he.ne') ((map_ne_zero_iff _ coefficient.injective).mpr
    ((map_ne_zero_iff _ (pull he).injective).mpr
      ((map_ne_zero_iff _ baseMap.injective).mpr RatFunc.X_ne_zero)))

theorem cover :
    letI := algebra he
    letI := differential he
    IsCover he (one_ne_zero : (1 : ℂ) ≠ 0) := by
  let := algebra he
  let := differential he
  constructor
  · intro a
    rw [evaluate_C]
    change coefficient (pull he (baseMap a)) = _
    apply congrArg coefficient
    apply (rotate _).eq_symm_apply.mpr
    ext m
    rw [rotate_coeff,one_zpow,one_mul]
  · intro y
    change (e : E) * (coefficient (pull he (baseMap z)) *
      (scale he • QuarticJet.Frobenius.logDerivative) y) = _
    rw [Derivation.smul_apply,smul_eq_mul,scale,← mul_assoc (e : E),
      mul_assoc _ _ (QuarticJet.Frobenius.logDerivative y),
      mul_inv_cancel_left₀ (denominator_ne he)]

theorem differentialAlgebra :
    letI := algebra he
    letI := differential he
    DifferentialAlgebra QK E := by
  let := algebra he
  let := differential he
  constructor
  intro a
  change (scale he • QuarticJet.Frobenius.logDerivative) (coefficient (pull he (baseMap a))) =
    coefficient (pull he (baseMap a′))
  rw [Derivation.smul_apply,smul_eq_mul,scale,QuarticJet.Frobenius.logDerivative,
    FormalLog.derivative_coefficient,mul_assoc,← map_mul,pull_base_euler he,
    map_mul baseMap,map_mul (pull he),map_mul,map_natCast,map_mul,
    ← mul_assoc (e : E),inv_mul_cancel_left₀ (denominator_ne he)]

/-- One normalized logarithm turn on the ramified field. -/
def turn :
    letI := algebra he
    E ≃ₐ[QK] E :=
  letI := algebra he
  { (FormalLog.turn L).toRingEquiv with
    commutes' := fun a => FormalLog.turn_coefficient L (pull he (baseMap a)) }

theorem turn_differential :
    letI := algebra he
    letI := differential he
    ∀ a : E, (turn he a)′ = turn he a′ := by
  let := algebra he
  let := differential he
  intro a
  change (scale he • QuarticJet.Frobenius.logDerivative) (FormalLog.turn L a) =
    FormalLog.turn L ((scale he • QuarticJet.Frobenius.logDerivative) a)
  have hh (a : L) : FormalLog.turn L (coefficient a) = coefficient a :=
    FormalLog.turn_coefficient L a
  simp only [Derivation.smul_apply,smul_eq_mul,scale,QuarticJet.Frobenius.logDerivative,
    FormalLog.derivative_turn,map_mul,map_inv₀,map_natCast,hh]

end Standard

variable {V : Type} [AddCommGroup V] [Module QK V] {D : Connection QK V}

/-- A full logarithmic solution field and variation bound for the chosen cover. -/
def LocalMonodromyAt (he : 0 < e) (D : Connection QK V) (b : ℕ) : Prop :=
  letI := Standard.algebra he
  letI := Standard.differential he
  D.FullSolutions E ∧ D.MonodromyBound (Standard.turn he) b

/-- A bound after some finite cyclic pullback. No simultaneous field
for different modules is required. -/
def LocalMonodromy (D : Connection QK V) (b : ℕ) : Prop :=
  ∃ (e : ℕ) (he : 0 < e), LocalMonodromyAt he D b

theorem LocalMonodromyAt.hasFrameAt [FiniteDimensional QK V] (h : LocalMonodromyAt he D b) :
    HasFrameAt he D b := by
  let := Standard.algebra he
  let := Standard.differential he
  exact (Standard.cover he).hasFrame_of_monodromy (Standard.turn he)
    (FormalLog.turn_coefficient L) (FormalLog.turn_log L) h.1 h.2

theorem LocalMonodromy.hasFrame [FiniteDimensional QK V] (h : LocalMonodromy D b) :
    HasFrame D b := by
  obtain ⟨_,_,hm⟩ := h
  exact hm.hasFrameAt.hasFrame

end
end BinomialPowerSums.GeometricObstruction.Ramified
