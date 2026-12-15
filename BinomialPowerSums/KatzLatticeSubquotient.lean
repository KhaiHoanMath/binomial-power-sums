import BinomialPowerSums.KatzCommonLattice
import BinomialPowerSums.GeometricDegreeArithmetic

/-!
# Euler lattices on horizontal subquotients

The intersection with a stable subspace is finite over the same
Noetherian order. If a curvature power on this intersection is a multiple
of a prime in the original lattice, its quotient belongs to the subspace
because division takes place over the characteristic-zero field.
The image of the resulting lattice under a horizontal surjection then
retains the same exponent and the same order for every prime.
-/

namespace BinomialPowerSums.Katz.Lattice

open GeometricObstruction.Ramified.Arithmetic PeriodSubquotient RelativePeriodAlgebra
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] rationalParameter
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 750000
local notation "K" => RatFunc ℚ

variable {V W : Type} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    {D : Connection K V} {E : Connection K W} {j : ℕ} {s : Finset K}
    {M : Submodule (orderRing s) V}

private theorem euler_apply {f : V →ₗ[K] W} (hf : D.Horizontal E f) (v : V) :
    f (euler D v) = euler E (f v) := by
  change f (GeometricObstruction.shift D 0 v) = GeometricObstruction.shift E 0 (f v)
  simp only [GeometricObstruction.shift,map_sub,map_smul,hf _]

/-- Restriction along an injective horizontal map. -/
theorem comap (h : Lattice D j M) {f : W →ₗ[K] V} (hf : E.Horizontal D f)
    (hin : Function.Injective f) :
    Lattice E j (M.comap (f.restrictScalars (orderRing s))) := by
  let g := f.restrictScalars (orderRing s)
  constructor
  · have : Algebra.FiniteType ℤ (orderRing s) := Algebra.FiniteType.adjoin_of_finite s.finite_toSet
    have : IsNoetherianRing (orderRing s) := Algebra.FiniteType.isNoetherianRing ℤ _
    have : Module.Finite (orderRing s) M := Module.Finite.of_fg h.finite
    let i : M.comap g →ₗ[orderRing s] M :=
      (g.comp (M.comap g).subtype).codRestrict M (fun x => x.prop)
    exact Module.Finite.iff_fg.mp (Module.Finite.of_injective i (fun _ _ he =>
      Subtype.ext (hin (congrArg Subtype.val he))))
  · intro w
    obtain ⟨c,hc,hw⟩ := h.spans (f w)
    refine ⟨c,hc,?_⟩
    change g (c • w) ∈ M
    rw [map_smul]
    exact hw
  · intro w hw
    change f (euler E w) ∈ M
    rw [euler_apply hf]
    exact h.euler_mem _ hw

  · intro p hp w hw
    obtain ⟨x,hx,he⟩ := h.divisible p hp (f w) hw
    have hp' : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    refine ⟨(p : K)⁻¹ • (psi E p)^[j+1] w,?_,?_⟩
    · change f ((p : K)⁻¹ • (psi E p)^[j+1] w) ∈ M
      rw [map_smul,(psi_horizontal hf p).iterate_right (j+1) w,he,
        ← Nat.cast_smul_eq_nsmul K,inv_smul_smul₀ hp']
      exact hx
    · rw [← Nat.cast_smul_eq_nsmul K,smul_inv_smul₀ hp']

/-- Image under a surjective horizontal map. -/
theorem map (h : Lattice D j M) {f : V →ₗ[K] W} (hf : D.Horizontal E f)
    (hsur : Function.Surjective f) :
    Lattice E j (M.map (f.restrictScalars (orderRing s))) := by
  let g := f.restrictScalars (orderRing s)
  constructor
  · exact h.finite.map _
  · intro w
    obtain ⟨v,rfl⟩ := hsur w
    obtain ⟨c,hc,hv⟩ := h.spans v
    exact ⟨c,hc,c • v,hv,map_smul g c v⟩
  · rintro _ ⟨v,hv,rfl⟩
    exact ⟨euler D v,h.euler_mem v hv,euler_apply hf v⟩
  · rintro p hp _ ⟨v,hv,rfl⟩
    obtain ⟨x,hx,he⟩ := h.divisible p hp v hv
    refine ⟨f x,⟨x,hx,rfl⟩,?_⟩
    change (psi E p)^[j+1] (f v) = p • f x
    rw [← (psi_horizontal hf p).iterate_right (j+1) v,he,map_nsmul]

/-- Passage to any horizontal subquotient preserves integral divisibility. -/
theorem subquotient (h : Lattice D j M) (hE : E.IsSubquotientOf D) :
    ∃ N : Submodule (orderRing s) W, Lattice E j N := by
  obtain ⟨S,hS,f,hf,hsur⟩ := hE
  have hi : (D.restrict S hS).Horizontal D S.subtype := fun _ => rfl
  exact ⟨_,(h.comap hi S.subtype_injective).map hf hsur⟩

end
end BinomialPowerSums.Katz.Lattice
