import BinomialPowerSums.SeedRamifiedPolynomial

/-! # Detecting full rank on one vector

A family of horizontal functionals linearly independent over the
constant field at one vector is independent over the differential
extension. This supplies the full rank test for a logarithmic solution
matrix without evaluating its Wronskian.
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
local instance : Differential L := ⟨laurentD⟩
local instance : CharZero L := charZero_of_injective_algebraMap (algebraMap ℂ L).injective

variable {K Ω C V ι : Type*} [Field K] [Field Ω] [Field C] [Differential K] [Differential Ω]
  [Algebra K Ω] [Algebra C Ω] [AddCommGroup V] [Module K V]

theorem independent_of_values {D : Connection K V} {u : ι → V →ₗ[K] Ω}
    (hs : ∀ i, D.IsSolution (u i)) (hc : ∀ a : Ω, a′ = 0 → ∃ c : C, a = algebraMap C Ω c)
    (v : V) (hv : LinearIndependent C (fun i => u i v)) : LinearIndependent Ω u := by
  classical
  obtain ⟨κ,σ,hσ,hspan,hi⟩ := exists_linearIndependent' Ω u
  have hsur : Function.Surjective σ := by
    intro i
    by_contra hn
    have hm : u i ∈ Submodule.span Ω (Set.range (u ∘ σ)) := by
      rw [hspan]
      exact Submodule.subset_span (Set.mem_range_self i)
    obtain ⟨a,ha⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hm
    change ∑ j ∈ a.support, a j • u (σ j) = u i at ha
    have hconst := Connection.constants_of_solution_sum a.support a (u ∘ σ)
      (fun j => hs (σ j)) hi (by rw [show ∑ j ∈ a.support, a j • (u ∘ σ) j = u i from ha]; exact hs i)
    apply hv.notMem_span_image (s := Set.range σ) hn
    rw [← ha,LinearMap.sum_apply]
    apply Submodule.sum_mem
    intro j hj
    obtain ⟨c,he⟩ := hc (a j) (hconst j hj)
    rw [LinearMap.smul_apply,smul_eq_mul,he,← Algebra.smul_def]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨σ j,Set.mem_range_self j,rfl⟩)
  let e := Equiv.ofBijective σ ⟨hσ,hsur⟩
  simpa only [show (u ∘ σ) ∘ e.symm = u by
    funext i; exact congrArg u (e.apply_symm_apply i)] using hi.comp e.symm e.symm.injective

omit [Differential K] [Differential Ω] in
/-- A basis of the dual detects every nonzero column of scalars after
extension, through its evaluations on a fixed basis. -/
theorem full_rank {n : ℕ} (B : Module.Basis (Fin n) K V)
    {u : Fin n → V →ₗ[K] Ω} (hi : LinearIndependent Ω u) (c : Fin n → Ω)
    (hc : ∀ i, ∑ j, u i (B j) * c j = 0) : c = 0 := by
  by_cases hn : n = 0
  · subst n; exact Subsingleton.elim _ _
  have : NeZero n := ⟨hn⟩
  have := B.finiteDimensional_of_finite
  have htop : Submodule.span Ω (Set.range u) = ⊤ :=
    hi.span_eq_top_of_card_eq_finrank (by
      rw [Module.finrank_linearMap_self,Module.finrank_eq_card_basis B])
  have hsum (f : V →ₗ[K] Ω) : ∑ j, f (B j) * c j = 0 := by
    have hm : f ∈ Submodule.span Ω (Set.range u) := htop ▸ Submodule.mem_top
    induction hm using Submodule.span_induction with
    | mem _ h => obtain ⟨i,rfl⟩ := h; exact hc i
    | zero => simp
    | add _ _ _ _ ha hb => simp only [LinearMap.add_apply,add_mul,Finset.sum_add_distrib,ha,hb,add_zero]
    | smul a _ _ h =>
      simp only [LinearMap.smul_apply,smul_eq_mul,mul_assoc,← Finset.mul_sum,h,mul_zero]
  funext i
  simpa [Module.Basis.coord_apply,Finsupp.single_apply,ite_mul] using
    hsum ((Algebra.linearMap K Ω).comp (B.coord i))

end
end BinomialPowerSums.GeometricObstruction.Ramified
