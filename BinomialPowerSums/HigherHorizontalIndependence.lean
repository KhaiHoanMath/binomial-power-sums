import BinomialPowerSums.MiddleConstituent

/-!
# Independence of horizontal functionals over the solution field

A finite family of horizontal functionals independent over the constants
remains independent over the entire differential field. The proof
normalizes a hypothetical dependence by one vector and differentiates
its coordinates in an independent tail.
-/

namespace BinomialPowerSums.PeriodSubquotient.Connection

open scoped Differential
noncomputable section

variable {K C L V : Type*} [Field K] [Field C] [Field L]
  [Differential K] [Differential L] [Algebra K L] [Algebra C L]
  [AddCommGroup V] [Module K V]

theorem independent_over_solution_field (D : Connection K V)
    (hconstants : ∀ a : L, a′ = 0 → ∃ c : C, a = algebraMap C L c)
    {n : ℕ} (u : Fin n → V →ₗ[K] L) (hu : ∀ i, D.IsSolution (u i))
    (hi : LinearIndependent C (fun i => (u i : V → L))) : LinearIndependent L u := by
  induction n with
  | zero => exact linearIndependent_empty_type
  | succ n ih =>
    have hit : LinearIndependent C (fun i : Fin n => (u i.succ : V → L)) :=
      (linearIndependent_finSucc.mp hi).1
    have htail : LinearIndependent L (fun i : Fin n => u i.succ) :=
      ih (fun i => u i.succ) (fun i => hu i.succ) hit
    apply linearIndependent_finSucc.mpr
    refine ⟨htail,?_⟩
    intro hm
    obtain ⟨a,ha⟩ := (Submodule.mem_span_range_iff_exists_fun L).mp hm
    change (∑ i, a i • u i.succ) = u 0 at ha
    have hc := constants_of_solution_sum Finset.univ a (fun i : Fin n => u i.succ)
      (fun i => hu i.succ) htail (by rw [ha]; exact hu 0)
    have hb (i : Fin n) : ∃ b : C, a i = algebraMap C L b :=
      hconstants (a i) (hc i (Finset.mem_univ i))
    choose b hb using hb
    apply (linearIndependent_finSucc.mp hi).2
    apply (Submodule.mem_span_range_iff_exists_fun C).mpr
    refine ⟨b,?_⟩
    change (∑ i, b i • (u i.succ : V → L)) = (u 0 : V → L)
    funext x
    simp only [Finset.sum_apply,Pi.smul_apply]
    simp only [Algebra.smul_def]
    have hx := congrArg (fun f : V →ₗ[K] L => f x) ha
    simpa only [LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,hb] using hx

end
end BinomialPowerSums.PeriodSubquotient.Connection
