import BinomialPowerSums.KatzCommonLattice
import BinomialPowerSums.KatzFreeBasis
import BinomialPowerSums.GeometricDegreeMatrix

/-!
# Free integral models with a uniform bound on the Euler curvature

Choose one rational basis inside the image of the integral cycles.
Enlarge the coefficient order to contain the coordinates of a fixed
finite generating family and to make the scalar Euler action restricted.
The curvature is linear modulo p, so the divisibility test on this
basis extends to the entire enlarged lattice, for every prime.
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

namespace Free

variable {ι : Type} [Fintype ι] {B : Module.Basis ι K V} (R : Model D B)
    {p : ℕ} (hr : RestrictedOrder R.generators)
local notation "T" => euler D
local notation "U" => curvature (euler D) p

theorem euler_iterate {v : V} (hv : v ∈ R.lattice) (n : ℕ) :
    T^[n] v ∈ R.lattice := by
  induction n with
  | zero => exact hv
  | succ n ih => rw [Function.iterate_succ_apply']; exact R.euler_mem ih

theorem psi_mem (p : ℕ) {v : V} (hv : v ∈ R.lattice) :
    psi D p v ∈ R.lattice :=
  R.lattice.sub_mem (R.euler_mem hv) (euler_iterate R hv p)

include hr in
theorem linear (hp : p.Prime) {a : K} (ha : a ∈ orderRing R.generators)
    {v : V} (hv : v ∈ R.lattice) :
    psi D p (a • v) - a • psi D p v ∈ multiples R.lattice p := by
  have hs (n : ℕ) : scalarEuler^[n] a ∈ orderRing R.generators := by
    induction n with
    | zero => exact ha
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact mul_mem R.parameter (R.stable _ ih)
  obtain ⟨w,hw,he⟩ := prime_action_mod scalarEuler T (· • ·) (euler_action D) hp a v
    R.lattice (fun i k => R.smul (hs i) (euler_iterate R hv k))
  obtain ⟨b,hb,h⟩ := hr.all _ ha p hp
  refine ⟨_,R.lattice.sub_mem (R.smul hb hv) hw,?_⟩
  change U (a • v) - a • U v = _
  rw [curvature_apply,curvature_apply,euler_action,he,smul_sub,smul_sub,← smul_assoc,← h,sub_smul]
  abel


include hr in
theorem linear_pow (hp : p.Prime) {a : K} (ha : a ∈ orderRing R.generators)
    {v : V} (hv : v ∈ R.lattice) (b : ℕ) :
    U^[b] (a • v) - a • U^[b] v ∈ multiples R.lattice p := by
  induction b with
  | zero => simp
  | succ b ih =>
    have hU (n : ℕ) : U^[n] v ∈ R.lattice := by
      induction n with
      | zero => exact hv
      | succ n h => rw [Function.iterate_succ_apply']; exact psi_mem R p h
    obtain ⟨w,hw,he⟩ := ih
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply' U _ v,
      sub_eq_iff_eq_add.mp he,map_add,map_nsmul,add_sub_assoc]
    exact (multiples R.lattice p).add_mem ⟨_,psi_mem R p hw,rfl⟩ (linear R hr hp ha (hU b))

include hr in
theorem all_columns (hp : p.Prime) (b : ℕ)
    (h : ∀ i, (psi D p)^[b] (B i) ∈ multiples R.lattice p)
    (v : V) (hv : v ∈ R.lattice) : (psi D p)^[b] v ∈ multiples R.lattice p := by
  have he (n : ℕ) (x : ι → V) : U^[n] (∑ i, x i) = ∑ i, U^[n] (x i) := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [Function.iterate_succ_apply',ih,map_sum]
  change U^[b] v ∈ _
  rw [← B.sum_repr v,he]
  apply AddSubgroup.sum_mem
  intro i _
  have h₁ := linear_pow R hr hp (hv i) (R.basis i) b
  have h₂ : (B.repr v i) • U^[b] (B i) ∈ multiples R.lattice p := by
    obtain ⟨w,hw,he'⟩ := h i
    change _ • (psi D p)^[b] (B i) ∈ _
    rw [he',smul_comm]
    exact ⟨_,R.smul (hv i) hw,rfl⟩
  simpa only [sub_add_cancel] using (multiples R.lattice p).add_mem h₁ h₂

end Free


/-- One free lattice works in all characteristics. The parameter can
also be inverted in the order, so the connection in the coordinate
direction is integral as well. -/
theorem Lattice.free {M : Submodule (orderRing s) V} (h : Lattice D j M) :
    FiniteDimensional K V ∧
    ∃ (n : ℕ) (B : Module.Basis (Fin n) K V) (R : Model D B),
      RestrictedOrder R.generators ∧ (RatFunc.X : K)⁻¹ ∈ orderRing R.generators ∧
      ∀ p : ℕ, p.Prime → ∀ v ∈ R.lattice, (psi D p)^[j+1] v ∈ multiples R.lattice p := by
  classical
  obtain ⟨hf,n,B,hB,t,ht⟩ := free_basis M h.finite h.spans
  obtain ⟨u,hu,hr⟩ := restricted_order (insert (RatFunc.X : K)⁻¹ (s ∪ t))
  have hu' : orderRing t ≤ orderRing u := Algebra.adjoin_mono (Finset.coe_subset.mpr
    (Finset.subset_union_right.trans ((Finset.subset_insert _ _).trans hu)))
  have emb (v : V) (hv : v ∈ M) : v ∈ orderLattice B u := fun k => hu' (ht v hv k)
  let R : Model D B := ⟨u,hr.differential.1,hr.differential.2,
    fun i => emb _ (h.euler_mem _ (hB i))⟩
  refine ⟨hf,n,B,R,hr,Algebra.subset_adjoin (hu (Finset.mem_insert_self ..)),?_⟩
  intro p hp
  apply Free.all_columns R hr hp
  intro i
  obtain ⟨w,hw,e⟩ := h.divisible p hp _ (hB i)
  exact ⟨w,emb w hw,e⟩

end
end BinomialPowerSums.Katz
