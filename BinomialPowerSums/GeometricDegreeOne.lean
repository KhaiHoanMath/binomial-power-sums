import BinomialPowerSums.GeometricDegreeFiltered
import BinomialPowerSums.KaehlerLieCartan
import BinomialPowerSums.SmoothParameterLift

/-! # Curvature on actual Kähler differentials in characteristic p

The vertical discrepancy P−P^p of a lifted Euler derivation induces a
contraction on relative one-forms by the universal property. When the
cotangent module is cyclic the curvature of the Lie derivative is exact
on all relative one-forms.
-/

namespace BinomialPowerSums.GeometricObstruction.Ramified.Arithmetic

open QuarticJet QuarticJet.Frobenius PrimeJet CompanionJets PeriodSubquotient RelativePeriodAlgebra
open Filter
open scoped Differential PowerSeries LaurentSeries RatFunc Polynomial
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] rationalParameter baseAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000
local notation "QK" => RatFunc ℚ

open KaehlerLie KaehlerDifferential
open scoped KaehlerDifferential

variable {p : ℕ} {K A : Type} [Field K] [Differential K] [CommRing A] [Algebra K A]

/-- Restricted Euler derivation in characteristic p. -/
structure Restricted (K : Type) [Field K] [Differential K] (p : ℕ) : Prop where
  prime : p.Prime
  char : (p : K) = 0
  restricted : ∀ x : K, Differential.deriv^[p] x = x′

namespace Restricted

variable (h : Restricted K p) (P : Lift K A)

include h in
theorem kills (M : Type) [AddCommGroup M] [Module K M] (x : M) : p • x = 0 := by
  rw [← Nat.cast_smul_eq_nsmul K,h.char,zero_smul]

include h in
theorem product (a b : A) :
    curvature P.functions.deriv p (a*b) = a * curvature P.functions.deriv p b +
      b * curvature P.functions.deriv p a := by
  have ht (x y : A) : P.functions.deriv (x*y) =
      P.functions.deriv x * y + x * P.functions.deriv y := by
    change P.P (x*y) = P.P x * y + x * P.P y
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,mul_comm y,add_comm]
  simp only [curvature_apply,ht,prime_action _ _ (· * ·) ht h.prime (h.kills A),mul_sub]
  rw [mul_comm b,mul_comm b]
  abel

include h in
theorem on_base (a : K) : curvature P.functions.deriv p (algebraMap K A a) = 0 := by
  have hh : Function.Semiconj (algebraMap K A) Differential.deriv P.functions.deriv :=
    fun x => (P.onBase x).symm
  rw [curvature_apply,← hh.iterate_right p a,h.restricted,hh a,sub_self]

/-- The p-curvature on functions is a genuine relative vector field. -/
def vertical (h : Restricted K p) (P : Lift K A) : Derivation K A A := by
  refine Derivation.mk'
    { toFun := curvature P.functions.deriv p
      map_add' := map_add _
      map_smul' := ?_ } ?_
  · intro c x
    change curvature P.functions.deriv p (c • x) = c • curvature P.functions.deriv p x
    rw [Algebra.smul_def,Algebra.smul_def,h.product P,h.on_base P,mul_zero,add_zero]
  · exact h.product P

/-- Contraction on the actual module of Kähler differentials. -/
def contract (h : Restricted K p) (P : Lift K A) : Ω[A⁄K] →ₗ[A] A :=
  (h.vertical P).liftKaehlerDifferential

theorem contract_D (h : Restricted K p) (P : Lift K A) (a : A) :
    h.contract P (D K A a) = curvature P.functions.deriv p a :=
  Derivation.liftKaehlerDifferential_comp_D (h.vertical P) a

include h in
theorem lie_smul (a : A) (w : Ω[A⁄K]) :
    curvature P.lie p (a • w) =
      curvature P.functions.deriv p a • w + a • curvature P.lie p w := by
  have ht (a : A) (w : Ω[A⁄K]) : P.lie (a • w) = P.functions.deriv a • w + a • P.lie w :=
    (P.lie_smul a w).trans (add_comm ..)
  rw [curvature_apply,curvature_apply,curvature_apply,ht,
    prime_action P.functions.deriv P.lie (· • ·) ht h.prime (h.kills _),sub_smul,smul_sub]
  abel

theorem lie_exact (h : Restricted K p) (P : Lift K A)
    (u : Ω[A⁄K]) (hu : Submodule.span A {u} = ⊤) (w : Ω[A⁄K]) :
    curvature P.lie p w = D K A (h.contract P w) := by
  have hswap (v w : Ω[A⁄K]) : h.contract P v • w = h.contract P w • v := by
    have hd (a : Ω[A⁄K]) : ∃ c : A, c • u = a :=
      Submodule.mem_span_singleton.mp (hu ▸ (Submodule.mem_top : a ∈ (⊤ : Submodule A Ω[A⁄K])))
    obtain ⟨a,rfl⟩ := hd v
    obtain ⟨b,rfl⟩ := hd w
    rw [map_smul,map_smul,smul_smul,smul_smul,smul_eq_mul,smul_eq_mul]
    congr 1
    ring
  have hw : w ∈ Submodule.span A (Set.range (D K A)) :=
    (span_range_derivation K A) ▸ Submodule.mem_top
  refine Submodule.span_induction
    (p := fun v _ => curvature P.lie p v = D K A (h.contract P v)) ?_ (by simp) ?_ ?_ hw
  · rintro _ ⟨a,rfl⟩
    have hh : Function.Semiconj (D K A) P.functions.deriv P.lie :=
      fun x => (P.lie_D x).symm
    rw [h.contract_D,curvature_apply,curvature_apply,map_sub,hh a,hh.iterate_right p a]
  · intro x y _ _ hx hy
    rw [map_add,map_add,map_add,hx,hy]
  · intro a v _ hv
    have he := hswap (D K A a) v
    rw [h.contract_D] at he
    rw [h.lie_smul,hv,map_smul,smul_eq_mul,Derivation.leibniz,he,add_comm]

end Restricted

end
end BinomialPowerSums.GeometricObstruction.Ramified.Arithmetic
