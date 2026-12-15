import BinomialPowerSums.KatzIntegralRows
import BinomialPowerSums.KatzIntegralDiagonal
import BinomialPowerSums.GeometricDegreeModel

/-!
# Integral cochains give the Euler curvature bound

The order and complex may depend on the chosen cohomology class.
All primes use the same order for that class. Finiteness by the
form-degree filtration bounds the denominators of the quotients
obtained from the Čech-degree filtration.
-/

namespace BinomialPowerSums.Katz

open GeometricObstruction.Ramified.Arithmetic PeriodSubquotient RelativePeriodAlgebra
open Filter KatzCoherent
open scoped Differential
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] rationalParameter
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 75000
local notation "K" => RatFunc ℚ

variable {σ V : Type} [LinearOrder σ] [AddCommGroup V] [Module K V]
    {D : Connection K V} {j : ℕ} {v : V}

/-- A single scalar test on the projected cycles is integral after adjoining
the values of the test on finitely many generators to the order. -/
theorem integral_test {s : Finset K} {M : Submodule (orderRing s) V}
    (hM : M.FG) (f : V →ₗ[K] K) : ∃ t : Finset K, ∀ w ∈ M, f w ∈ orderRing t := by
  classical
  obtain ⟨u,hu⟩ := hM
  refine ⟨s ∪ u.image f,?_⟩
  have ht : orderRing s ≤ orderRing (s ∪ u.image f) :=
    Algebra.adjoin_mono (Finset.coe_subset.mpr Finset.subset_union_left)
  rw [←hu]
  intro w hw
  induction hw using Submodule.span_induction with
  | mem x hx => exact Algebra.subset_adjoin (Finset.mem_union_right _ (Finset.mem_image_of_mem f hx))
  | zero => rw [map_zero]; exact zero_mem _
  | add _ _ _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul a x _ hx =>
    change f (a.val • x) ∈ _
    rw [map_smul,smul_eq_mul]
    exact mul_mem (ht a.prop) hx

/-- The arithmetic step uses the same sequence of primes for all
vectors and functionals, without choosing a basis of the ambient space. -/
theorem curvature_of_integral
    (h : ∀ v : V, ∃ s : Finset K, ∃ M : Submodule (orderRing s) V,
      M.FG ∧ ∀ p : ℕ, p.Prime → ∃ w ∈ M,
        (diffPower (euler D) p)^[j+1] v = p • w) : CurvatureBound D (j+1) := by
  choose P hP hp using Nat.exists_infinite_primes
  have hpr : Primes P := ⟨hp,tendsto_atTop_mono hP tendsto_id⟩
  refine ⟨P,hpr,?_⟩
  intro v f m
  obtain ⟨s,M,hM,hd⟩ := h v
  obtain ⟨t,ht⟩ := integral_test hM f
  apply small_of_adjoin hpr t _ m
  apply Eventually.of_forall
  intro i
  obtain ⟨w,hw,he⟩ := hd _ (hp i)
  refine ⟨f w,ht w hw,?_⟩
  change f ((diffPower (euler D) (P i))^[j+1] v) = P i • f w
  rw [he,map_nsmul]

/-- An integral cochain representative for a single vector. The same
finite type order carries the two adjacent differentials and the
connection, with the required local Cartan identities for all primes. -/
def Realized (σ : Type) [LinearOrder σ] (D : Connection K V) (j : ℕ) (v : V) : Prop :=
  ∃ (s : Finset K) (F : ℕ → Presheaf σ (orderRing s)) (O : Operators F)
    (h : O.Valid j) (P : Classes (Operators.band h) (euler D)),
    (∀ x : Term F j, O.diff j x = 0 → ∀ a : orderRing s, P.π (a • x : Term F j) = a • P.π x) ∧
    (∀ n ≤ j, (F n).Small (j-n)) ∧
    (∀ p : ℕ, p.Prime → ∀ U n (x : (F n).M U), p • x = 0 → x = 0) ∧
    (∀ p : ℕ, p.Prime → O.Cartan p) ∧
    ∃ x : Term F j, O.diff j x = 0 ∧ P.π x = v

/-- Finitely generated integral witnesses to divisibility, uniformly
in the prime. -/
theorem Realized.integral (hv : Realized σ D j v) :
    ∃ s : Finset K, ∃ M : Submodule (orderRing s) V,
      M.FG ∧ ∀ p : ℕ, p.Prime → ∃ w ∈ M,
        (diffPower (euler D) p)^[j+1] v = p • w := by
  obtain ⟨s,F,O,h,P,hπ,hf,ht,hc,x,hx,rfl⟩ := hv
  have : Algebra.FiniteType ℤ (orderRing s) := Algebra.FiniteType.adjoin_of_finite s.finite_toSet
  have : IsNoetherianRing (orderRing s) := Algebra.FiniteType.isNoetherianRing ℤ _
  obtain ⟨M,hM,hproj⟩ := O.finite_image j P.π hπ P.exact_zero h.square hf
  refine ⟨s,M,hM,?_⟩
  intro p hp
  obtain ⟨z,hz,he⟩ := Operators.divisible h P (hc p hp) (ht p hp) x hx
  exact ⟨_,hproj z hz,he⟩

/-- Sharp curvature exponent for the total cohomology. -/
theorem Realized.bound (h : ∀ v : V, Realized σ D j v) : CurvatureBound D (j+1) :=
  curvature_of_integral (fun v => (h v).integral)

end
end BinomialPowerSums.Katz
