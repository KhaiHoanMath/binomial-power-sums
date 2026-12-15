import BinomialPowerSums.OrdinaryCompleteDirections

/-!
# A separate Euler rule on the field of ordinary companion quotients

A presentation of a field element only uses finitely many exponents.
Record its tangent on all sufficiently large finite sets of exponents.
Clearing a denominator then gives the quotient rule without requiring a
nonzero constant term. The tangent at a label kills every other label
and all seed derivatives.
-/

namespace BinomialPowerSums.Coincident.DigitTangent

open Finset PrimeJet HarmonicDigits AperyConstants
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section

local notation "L" => LaurentSeries ℂ
local notation "K" => field seeds

def PolynomialTangent (r : Exponent) (x u : L) : Prop :=
  ∃ S : Finset Exponent, ∀ T : Finset Exponent, S ⊆ T → ∀ h : r ∈ T,
    Lifted (fun j : T ↦ j.val.val) ⟨r,h⟩ x u

variable {r : Exponent} {x y u v : L}

theorem PolynomialTangent.zero_tangent (hx : PolynomialTangent r 0 u) : u = 0 := by
  obtain ⟨S,h⟩ := hx
  exact (h (insert r S) (subset_insert _ _) (mem_insert_self ..)).zero_tangent
    (fun _ _ he ↦ Subtype.ext (Subtype.ext he)) (fun j ↦ j.val.property)

theorem PolynomialTangent.scalar (a : K) : PolynomialTangent r a.val 0 :=
  ⟨∅, fun _ _ _ ↦ Lifted.scalar a⟩

theorem PolynomialTangent.add (hx : PolynomialTangent r x u) (hy : PolynomialTangent r y v) :
    PolynomialTangent r (x+y) (u+v) := by
  obtain ⟨S,h⟩ := hx
  obtain ⟨U,k⟩ := hy
  exact ⟨S ∪ U, fun T hT hr ↦ (h T (subset_union_left.trans hT) hr).add
    (k T (subset_union_right.trans hT) hr)⟩

theorem PolynomialTangent.mul (hx : PolynomialTangent r x u) (hy : PolynomialTangent r y v) :
    PolynomialTangent r (x*y) (u*y+x*v) := by
  obtain ⟨S,h⟩ := hx
  obtain ⟨U,k⟩ := hy
  exact ⟨S ∪ U, fun T hT hr ↦ (h T (subset_union_left.trans hT) hr).mul
    (k T (subset_union_right.trans hT) hr)⟩

theorem PolynomialTangent.individual (s : Exponent) {f : ℚ⟦X⟧}
    (hf : f ∈ Algebra.adjoin ℚ (Set.range (ratio s.val))) :
    PolynomialTangent r (rationalLift f) (if r=s then rationalLift (euler f) else 0) := by
  refine ⟨{s}, fun T hT hr ↦ ?_⟩
  have hs : s ∈ T := hT (mem_singleton_self _)
  let j : T := ⟨s,hs⟩
  have h := DigitTangent.individual (e := fun k : T ↦ k.val.val) j
    (le_trans (by decide : 2 ≤ 3) s.property) hf
  simpa only [j, Subtype.mk.injEq, apply_ite rationalLift, map_zero] using
    Lifted.of_combined (i := (⟨r,hr⟩ : T)) h

/-- The tangent of the fraction is encoded by a common denominator
and the tangent of that denominator. -/
def Tangent (r : Exponent) (x u : L) : Prop :=
  ∃ d a : L, d ≠ 0 ∧ PolynomialTangent r d a ∧ PolynomialTangent r (x*d) (u*d+x*a)

theorem PolynomialTangent.tangent (h : PolynomialTangent r x u) : Tangent r x u :=
  ⟨1,0,one_ne_zero,PolynomialTangent.scalar 1,by simpa using h⟩

theorem Tangent.zero_tangent (hx : Tangent r 0 u) : u = 0 := by
  obtain ⟨d,a,hd,_,h⟩ := hx
  rw [zero_mul,zero_mul,add_zero] at h
  exact (mul_eq_zero.mp h.zero_tangent).resolve_right hd

theorem Tangent.scalar (a : K) : Tangent r a.val 0 :=
  (PolynomialTangent.scalar a).tangent

theorem Tangent.add (hx : Tangent r x u) (hy : Tangent r y v) :
    Tangent r (x+y) (u+v) := by
  obtain ⟨d,a,hd,ha,h⟩ := hx
  obtain ⟨c,b,hc,hb,k⟩ := hy
  refine ⟨_,_,mul_ne_zero hd hc,ha.mul hb,?_⟩
  convert (h.mul hb).add (ha.mul k) using 1 <;> ring

theorem Tangent.mul (hx : Tangent r x u) (hy : Tangent r y v) :
    Tangent r (x*y) (u*y+x*v) := by
  obtain ⟨d,a,hd,ha,h⟩ := hx
  obtain ⟨c,b,hc,hb,k⟩ := hy
  refine ⟨_,_,mul_ne_zero hd hc,ha.mul hb,?_⟩
  convert h.mul k using 1 <;> ring

theorem Tangent.inv (hx : Tangent r x u) (hx0 : x ≠ 0) :
    Tangent r x⁻¹ (-u/x^2) := by
  obtain ⟨d,a,hd,ha,h⟩ := hx
  refine ⟨_,_,mul_ne_zero hx0 hd,h,?_⟩
  convert ha using 1 <;> field_simp
  ring

theorem Tangent.div (hx : Tangent r x u) (hy : Tangent r y v) (hy0 : y ≠ 0) :
    Tangent r (x/y) ((u*y-x*v)/y^2) := by
  rw [div_eq_mul_inv]
  convert hx.mul (hy.inv hy0) using 1
  field_simp
  ring

/-- The field on which the chosen direction vanishes. -/
def constants (r : Exponent) : IntermediateField K L where
  carrier := {x | Tangent r x 0}
  algebraMap_mem' := Tangent.scalar
  zero_mem' := Tangent.scalar 0
  one_mem' := Tangent.scalar 1
  add_mem' hx hy := by simpa using Tangent.add hx hy
  mul_mem' hx hy := by simpa using Tangent.mul hx hy
  inv_mem' := by
    intro x hx
    by_cases hz : x = 0
    · subst x
      rw [inv_zero]
      exact hx
    · simpa using Tangent.inv hx hz

open Polynomial

private theorem polynomial_tangent (hx : Tangent r x u) (P : (constants r)[X]) :
    Tangent r (aeval x P) (aeval x (derivative P) * u) := by
  induction P using Polynomial.induction_on with
  | C a =>
    rw [aeval_C,derivative_C,map_zero,zero_mul]
    exact a.property
  | add p q hp hq =>
    rw [map_add,map_add,map_add,add_mul]
    exact hp.add hq
  | monomial n a ih =>
    rw [pow_succ,← mul_assoc,derivative_mul,derivative_X,mul_one]
    simp only [map_add,map_mul,aeval_X] at ih ⊢
    convert ih.mul hx using 1
    ring

/-- A moving element is transcendental even over the entire field
annihilated by its direction. -/
theorem Tangent.transcendental (hx : Tangent r x u) (hu : u ≠ 0) :
    Transcendental (constants r) x := by
  rw [transcendental_iff]
  intro P
  induction P using WellFounded.induction (measure (fun P : (constants r)[X] ↦ P.natDegree)).wf with
  | h P ih =>
    intro hP
    have hd : derivative P = 0 := by
      by_cases hz : P.natDegree = 0
      · exact derivative_eq_zero.mpr hz
      apply ih (derivative P) (natDegree_derivative_lt hz)
      have h := polynomial_tangent hx P
      rw [hP] at h
      exact (mul_eq_zero.mp h.zero_tangent).resolve_right hu
    rw [eq_C_of_derivative_eq_zero hd] at hP ⊢
    rw [aeval_C] at hP
    have hz : P.coeff 0 = 0 := Subtype.ext hP
    rw [hz,map_zero]

end
end BinomialPowerSums.Coincident.DigitTangent
