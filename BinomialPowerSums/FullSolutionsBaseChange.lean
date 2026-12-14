import BinomialPowerSums.LocalBlockTransport

/-!
# Scalar extension of a full solution system

For a finite-dimensional connection, a full system of scalar solutions
remains full after any differential embedding of its solution field.
The proof transports the spanning expressions of a rational dual basis;
it does not require the target field to have the same constants.
-/

namespace BinomialPowerSums.PeriodSubquotient.Connection

open scoped Differential
noncomputable section

variable {K L Ω V : Type*} [Field K] [Field L] [Field Ω]
  [Differential K] [Differential L] [Differential Ω]
  [Algebra K L] [Algebra K Ω]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  {D : Connection K V}

omit [Differential Ω] in
/-- The images of the original solutions already span the entire scalar
dual in an overfield. -/
theorem FullSolutions.mapped_solutions_span (hD : D.FullSolutions L)
    (ι : L →ₐ[K] Ω) :
    Submodule.span Ω (Set.range (fun f : {f : V →ₗ[K] L // D.IsSolution f} =>
      ι.toLinearMap.comp f.val)) = ⊤ := by
  classical
  let T := Submodule.span Ω (Set.range (fun f : {f : V →ₗ[K] L // D.IsSolution f} =>
      ι.toLinearMap.comp f.val))
  have hmap (g : V →ₗ[K] L) : ι.toLinearMap.comp g ∈ T := by
    have hg := hD g
    induction hg using Submodule.span_induction with
    | mem f hf => exact Submodule.subset_span ⟨⟨f,hf⟩,rfl⟩
    | zero => simpa only [LinearMap.comp_zero] using T.zero_mem
    | add f g _ _ hf hg =>
      simpa only [LinearMap.comp_add] using T.add_mem hf hg
    | smul a f _ hf =>
      have he : ι.toLinearMap.comp (a • f) = ι a • ι.toLinearMap.comp f := by
        ext x
        simp only [LinearMap.comp_apply,LinearMap.smul_apply,smul_eq_mul,
          AlgHom.toLinearMap_apply,map_mul]
      rw [he]
      exact T.smul_mem _ hf
  let b := Module.finBasis K V
  apply top_unique
  intro f _
  have he : f = ∑ i, f (b i) • (Algebra.linearMap K Ω).comp (b.coord i) := by
    ext x
    conv_lhs => rw [← b.sum_repr x, map_sum]
    rw [LinearMap.sum_apply]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul, Algebra.smul_def, mul_comm]
    rfl
  rw [he]
  apply T.sum_mem
  intro i _
  apply T.smul_mem
  have h := hmap ((Algebra.linearMap K L).comp (b.coord i))
  have he' : ι.toLinearMap.comp ((Algebra.linearMap K L).comp (b.coord i)) =
      (Algebra.linearMap K Ω).comp (b.coord i) := by
    ext x
    exact ι.commutes _
  rwa [he'] at h

/-- Full scalar solution systems persist in any differential overfield. -/
theorem FullSolutions.map (hD : D.FullSolutions L)
    (ι : L →ₐ[K] Ω) (hι : ∀ x, (ι x)′ = ι x′) : D.FullSolutions Ω := by
  intro f
  apply Submodule.span_mono (s := Set.range
    (fun g : {g : V →ₗ[K] L // D.IsSolution g} => ι.toLinearMap.comp g.val)) ?_
    (show f ∈ Submodule.span Ω _ by
      rw [hD.mapped_solutions_span ι]
      exact Submodule.mem_top)
  rintro _ ⟨g,rfl⟩
  exact g.property.map ι hι

end
end BinomialPowerSums.PeriodSubquotient.Connection
