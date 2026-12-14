import BinomialPowerSums.FullSolutionsBaseChange

/-!
# Transporting upper monodromy bounds

A compatible differential embedding preserves a monodromy bound when the
source has a full solution system and the target turn fixes differential
constants. The target solutions are proved to be constant combinations of
mapped source solutions. No surjectivity on the target solution space is
assumed.
-/

namespace BinomialPowerSums.PeriodSubquotient

open scoped Differential
noncomputable section

variable {K L Ω : Type*} [Field K] [Field L] [Field Ω]
  [Algebra K L] [Algebra K Ω]

theorem map_automorphism_pow (ι : L →ₐ[K] Ω) (σ : L ≃ₐ[K] L) (τ : Ω ≃ₐ[K] Ω)
    (hσ : ∀ x, ι (σ x) = τ (ι x)) (m : ℕ) (x : L) :
    ι ((σ^m) x) = (τ^m) (ι x) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ',pow_succ',AlgEquiv.mul_apply,AlgEquiv.mul_apply,hσ,ih]

/-- Iterated variation is additive. -/
theorem variation_iterate_sum (τ : Ω ≃ₐ[K] Ω) (n : ℕ)
    {ι : Type*} (s : Finset ι) (f : ι → Ω) :
    (variation τ)^[n] (∑ i ∈ s, f i) = ∑ i ∈ s, (variation τ)^[n] (f i) := by
  let T : Ω →ₗ[K] Ω := τ.toLinearMap-LinearMap.id
  have he : (T : Ω → Ω) = variation τ := rfl
  simpa only [Module.End.pow_apply,he] using map_sum (T^n) f s

/-- A scalar fixed by the turn factors out of every iterated variation. -/
theorem variation_iterate_mul_of_fixed (τ : Ω ≃ₐ[K] Ω) {a : Ω}
    (ha : τ a = a) (n : ℕ) (x : Ω) :
    (variation τ)^[n] (a*x) = a*(variation τ)^[n] x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih,variation,map_mul,ha]
    rw [Function.iterate_succ_apply',variation,mul_sub]

namespace Connection

variable [Differential K] [Differential L] [Differential Ω]
  {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  {D : Connection K V} {σ : L ≃ₐ[K] L} {τ : Ω ≃ₐ[K] Ω} {b : ℕ}

omit [Differential L] [FiniteDimensional K V] in
/-- A nilpotence bound on a full independent horizontal basis is a bound
on every solution, since its coordinates are differential constants. -/
theorem monodromyBound_of_solution_basis {I : Type*}
    (τ : Ω ≃ₐ[K] Ω) (b : ℕ) (u : I → V →ₗ[K] Ω)
    (hu : ∀ i, D.IsSolution (u i)) (hi : LinearIndependent Ω u)
    (hspan : Submodule.span Ω (Set.range u) = ⊤)
    (hkill : ∀ i x, (variation τ)^[b] (u i x) = 0)
    (hfix : ∀ c : Ω, c′ = 0 → τ c = c) : D.MonodromyBound τ b := by
  classical
  refine ⟨1,by decide,fun f hf x => ?_⟩
  rw [pow_one]
  have hs : f ∈ Submodule.span Ω (Set.range u) := by
    rw [hspan]
    exact Submodule.mem_top
  obtain ⟨a,ha⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hs
  change ∑ i ∈ a.support, a i • u i = f at ha
  have hc := constants_of_solution_sum a.support a u hu hi (ha.symm ▸ hf)
  rw [← ha,LinearMap.sum_apply]
  simp only [LinearMap.smul_apply,smul_eq_mul]
  rw [variation_iterate_sum]
  apply Finset.sum_eq_zero
  intro i hi
  rw [variation_iterate_mul_of_fixed _ (hfix _ (hc i hi)),hkill,mul_zero]

/-- Upper bounds, as well as long blocks, pass to a compatible larger
solution field once its differential constants are fixed by the turn. -/
theorem MonodromyBound.map (h : D.MonodromyBound σ b) (hfull : D.FullSolutions L)
    (ι : L →ₐ[K] Ω) (hι : ∀ x, (ι x)′ = ι x′)
    (hσ : ∀ x, ι (σ x) = τ (ι x))
    (hfix : ∀ c : Ω, c′ = 0 → τ c = c) : D.MonodromyBound τ b := by
  classical
  obtain ⟨m,hm,hbound⟩ := h
  let v := fun f : {f : V →ₗ[K] L // D.IsSolution f} => ι.toLinearMap.comp f.val
  obtain ⟨I,basis,_,hsp,hli⟩ := exists_linearIndependent' Ω v
  let u : I → V →ₗ[K] Ω := fun i => v (basis i)
  have hu (i : I) : D.IsSolution (u i) := (basis i).property.map ι hι
  have hspan : Submodule.span Ω (Set.range u) = ⊤ :=
    hsp.trans (hfull.mapped_solutions_span ι)
  have hkill (i : I) (x : V) : (variation (τ^m))^[b] (u i x) = 0 := by
    change (variation (τ^m))^[b] (ι ((basis i).val x)) = 0
    rw [← map_variation_iterate ι (σ^m) (τ^m)
      (map_automorphism_pow ι σ τ hσ m),hbound _ (basis i).property x,map_zero]
  refine ⟨m,hm,fun f hf x => ?_⟩
  have hs : f ∈ Submodule.span Ω (Set.range u) := by
    rw [hspan]
    exact Submodule.mem_top
  obtain ⟨a,ha⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hs
  change ∑ i ∈ a.support, a i • u i = f at ha
  have hc := constants_of_solution_sum a.support a u hu hli (ha.symm ▸ hf)
  have hfixed (i : I) (hi : i ∈ a.support) : (τ^m) (a i) = a i := by
    rw [AlgEquiv.coe_pow]
    exact Function.iterate_fixed (hfix _ (hc i hi)) m
  rw [← ha,LinearMap.sum_apply]
  simp only [LinearMap.smul_apply,smul_eq_mul]
  rw [variation_iterate_sum]
  apply Finset.sum_eq_zero
  intro i hi
  rw [variation_iterate_mul_of_fixed _ (hfixed i hi),hkill,mul_zero]

end Connection
end
end BinomialPowerSums.PeriodSubquotient
