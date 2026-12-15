import BinomialPowerSums.KatzIntegralBound
import BinomialPowerSums.KatzIntegralEuler

/-!
# A single module for all curvature iterates in a fixed degree

Take the image of the integral cycles. Finiteness follows by filtering
by form degree and passing to a submodule over the Noetherian order.
The Čech filtration then gives divisibility inside this same module,
even when the cohomology of the integral complex has torsion.
-/

namespace BinomialPowerSums.Katz

open GeometricObstruction.Ramified.Arithmetic PeriodSubquotient RelativePeriodAlgebra
open Filter KatzCoherent KatzOrder
open scoped Differential
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] rationalParameter
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 85000
set_option synthInstance.maxSize 450
local notation "K" => RatFunc ℚ

variable {V : Type} [AddCommGroup V] [Module K V]
    {D : Connection K V} {j : ℕ} {s : Finset K}

/-- The Euler operator preserves a finite module spanning the space,
and its curvature power lands in p times that module at every prime. -/
structure Lattice (D : Connection K V) (j : ℕ) {s : Finset K}
    (M : Submodule (orderRing s) V) : Prop where
  finite : M.FG
  spans : ∀ v : V, ∃ c : orderRing s, c.val ≠ 0 ∧ c • v ∈ M
  euler_mem : ∀ v ∈ M, euler D v ∈ M
  divisible : ∀ p : ℕ, p.Prime → ∀ v ∈ M, ∃ w ∈ M, (psi D p)^[j+1] v = p • w

variable {σ : Type} [LinearOrder σ] {F : ℕ → Presheaf σ (orderRing s)}
    {O : Operators F}

/-- A single choice of integral operators suffices if some scalar
multiple of every class has an integral representative. -/
theorem lattice_of_cycles (h : O.Valid j)
    (P : Classes (Operators.band h) (euler D))
    (hπ : ∀ x : Term F j, O.diff j x = 0 → ∀ a : orderRing s, P.π (a • x) = a • P.π x)
    (hf : ∀ n ≤ j, (F n).Small (j-n))
    (ht : ∀ p : ℕ, p.Prime → ∀ U n (x : (F n).M U), p • x = 0 → x = 0)
    (hc : ∀ p : ℕ, p.Prime → O.Cartan p)
    (hv : ∀ v : V, ∃ c : orderRing s, c.val ≠ 0 ∧
      ∃ x : Term F j, O.diff j x = 0 ∧ P.π x = c • v) :
    ∃ M : Submodule (orderRing s) V, Lattice D j M := by
  have : Algebra.FiniteType ℤ (orderRing s) := Algebra.FiniteType.adjoin_of_finite s.finite_toSet
  have : IsNoetherianRing (orderRing s) := Algebra.FiniteType.isNoetherianRing ℤ _
  let f : LinearMap.ker (O.diff j) →ₗ[orderRing s] V :=
    { toFun := fun x => P.π x.val
      map_add' := fun x y => map_add P.π x.val y.val
      map_smul' := fun c x => hπ x.val x.prop c }
  let M := LinearMap.range f
  have mem (x : Term F j) (hx : O.diff j x = 0) : P.π x ∈ M :=
    ⟨⟨x,hx⟩,rfl⟩
  refine ⟨M,?_,?_,?_,?_⟩
  · obtain ⟨N,hN,hn⟩ := O.finite_image j P.π hπ P.exact_zero h.square hf
    have : Module.Finite (orderRing s) N := Module.Finite.of_fg hN
    have hle : M ≤ N := by
      rintro _ ⟨x,rfl⟩
      exact hn x.val x.prop
    exact Module.Finite.iff_fg.mp (Module.Finite.of_injective (Submodule.inclusion hle)
      (Submodule.inclusion_injective hle))
  · intro v
    obtain ⟨c,hc',x,hx,he⟩ := hv v
    exact ⟨c,hc',he ▸ mem x hx⟩
  · rintro _ ⟨x,rfl⟩
    change euler D (P.π x.val) ∈ M
    rw [← P.horizontal x.val x.prop]
    exact mem _ (h.closed _ x.prop)
  · rintro p hp _ ⟨x,rfl⟩
    obtain ⟨z,hz,he⟩ := Operators.divisible h P (hc p hp) (ht p hp) x.val x.prop
    exact ⟨_,mem z hz,he⟩

end
end BinomialPowerSums.Katz
