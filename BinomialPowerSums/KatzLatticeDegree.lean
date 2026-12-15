import BinomialPowerSums.KatzLatticeSubquotient
import BinomialPowerSums.KatzProjectiveLattice

/-!
# Lattices for projective constituents

Horizontal subquotients inherit the same integral exponent. Enlarging
the cohomological bound also preserves divisibility, since the Euler
operator stabilizes the lattice.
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

open AlgebraicGeometry CategoryTheory ParameterCotangent
attribute [local instance] HasDerivedCategory.standard

theorem Lattice.mono {M : Submodule (orderRing s) V}
    (h : Lattice D j M) {k : ℕ} (hjk : j ≤ k) : Lattice D k M := by
  refine ⟨h.finite,h.spans,h.euler_mem,?_⟩
  intro p hp v hv
  induction hjk with
  | refl => exact h.divisible p hp v hv
  | @step k _ ih =>
    obtain ⟨w,hw,he⟩ := ih
    have it (n : ℕ) : (euler D)^[n] w ∈ M := by
      induction n with
      | zero => exact hw
      | succ n ih' => rw [Function.iterate_succ_apply']; exact h.euler_mem _ ih'
    refine ⟨_,M.sub_mem (h.euler_mem _ hw) (it p),?_⟩
    rw [Function.iterate_succ_apply',he]
    exact map_nsmul (curvature (euler D) p) p w

theorem projective_lattice (hd : ProjectiveDegree j D) :
    ∃ s : Finset K, RestrictedOrder s ∧ ∃ M : Submodule (orderRing s) V, Lattice D j M := by
  obtain ⟨Y,p,hp,n,e,hi,he,hsub⟩ := hd
  let b := Fintype.equivFin (Option (Fin n))
  let : LinearOrder (Option (Fin n)) := LinearOrder.lift' b b.injective
  obtain ⟨s,hs,h⟩ := KatzProjective.common_lattices p e he
  obtain ⟨_,hM⟩ := h j
  exact ⟨s,hs,hM.subquotient hsub⟩

end
end BinomialPowerSums.Katz
