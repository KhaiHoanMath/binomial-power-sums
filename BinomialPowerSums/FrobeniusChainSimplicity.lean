import BinomialPowerSums.NilpotentChainTop
import BinomialPowerSums.FrobeniusSimplicity
import BinomialPowerSums.HigherHorizontalIndependence
import Mathlib.Tactic.Ring

/-!
# Simplicity from one full logarithmic chain

A full horizontal basis consisting of successive variations has one
common last vector. If that last functional evaluates injectively on the
module, the connection is simple. The proof works for every finite rank.
Its full-system and faithful-evaluation hypotheses remain explicit; they
are discharged for the actual quartic module in `QuarticComplexModule`.
-/

namespace BinomialPowerSums.PeriodSubquotient.Connection

open scoped Differential
noncomputable section

variable {K C L V : Type*} [Field K] [Differential K]
  [Field C] [Field L] [Differential L] [Algebra K L] [Algebra C L]
  [AddCommGroup V] [Module K V]

/-- The variation of a scalar-valued functional is linear over the
specified constant field when the automorphism fixes that field. -/
def constantVariation (σ : L ≃ₐ[K] L)
    (hfix : ∀ c : C, σ (algebraMap C L c) = algebraMap C L c) :
    (V →ₗ[K] L) →ₗ[C] (V →ₗ[K] L) where
  toFun f := σ.toLinearMap.comp f - f
  map_add' f g := by ext x; simp; ring
  map_smul' c f := by
    ext x
    simp only [LinearMap.sub_apply,LinearMap.comp_apply,LinearMap.smul_apply,
      AlgEquiv.toLinearMap_apply,Algebra.smul_def,map_mul,hfix,RingHom.id_apply]
    ring

omit [Differential K] [Differential L] in
@[simp] theorem constantVariation_apply (σ : L ≃ₐ[K] L)
    (hfix : ∀ c : C, σ (algebraMap C L c) = algebraMap C L c)
    (f : V →ₗ[K] L) (x : V) :
    constantVariation σ hfix f x = variation σ (f x) := rfl

omit [Differential K] [Differential L] in
theorem constantVariation_pow_apply (σ : L ≃ₐ[K] L)
    (hfix : ∀ c : C, σ (algebraMap C L c) = algebraMap C L c)
    (n : ℕ) (f : V →ₗ[K] L) (x : V) :
    ((constantVariation σ hfix)^n) f x = (variation σ)^[n] (f x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ',Module.End.mul_apply,constantVariation_apply,
      Function.iterate_succ_apply',ih]

/-- Every horizontal functional has constant coordinates in any full
horizontal basis. Here this is expressed as membership in the span over
the actual constants, rather than the full solution field. -/
theorem solution_mem_constant_span (D : Connection K V)
    (hconstants : ∀ a : L, a′ = 0 → ∃ c : C, a = algebraMap C L c)
    {ι : Type*} [Fintype ι] (u : ι → V →ₗ[K] L)
    (hu : ∀ i, D.IsSolution (u i)) (hi : LinearIndependent L u)
    (hspan : Submodule.span L (Set.range u) = ⊤)
    (f : V →ₗ[K] L) (hf : D.IsSolution f) :
    f ∈ Submodule.span C (Set.range u) := by
  classical
  have hm : f ∈ Submodule.span L (Set.range u) := by
    rw [hspan]
    exact Submodule.mem_top
  obtain ⟨a,ha⟩ := (Submodule.mem_span_range_iff_exists_fun L).mp hm
  have hc := constants_of_solution_sum Finset.univ a u hu hi (by rw [ha]; exact hf)
  have hcoeff (i : ι) : ∃ c : C, a i = algebraMap C L c :=
    hconstants (a i) (hc i (Finset.mem_univ i))
  choose c hcoeff using hcoeff
  apply (Submodule.mem_span_range_iff_exists_fun C).mpr
  refine ⟨c,?_⟩
  ext x
  have hx := LinearMap.congr_fun ha x
  simpa only [LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,Algebra.smul_def,hcoeff] using hx

/-- A full single variation chain whose last functional is injective
proves simplicity in every rank. All local hypotheses are displayed. -/
theorem simple_of_full_variation_chain [Nontrivial V] (D : Connection K V)
    (hconstants : ∀ a : L, a′ = 0 → ∃ c : C, a = algebraMap C L c)
    (σ : L ≃ₐ[K] L)
    (hfix : ∀ c : C, σ (algebraMap C L c) = algebraMap C L c)
    (q : ℕ) (u : V →ₗ[K] L)
    (hu : ∀ i : Fin (q+1), D.IsSolution (((constantVariation σ hfix)^i.val) u))
    (hi : LinearIndependent L (fun i : Fin (q+1) =>
      ((constantVariation σ hfix)^i.val) u))
    (hspan : Submodule.span L (Set.range (fun i : Fin (q+1) =>
      ((constantVariation σ hfix)^i.val) u)) = ⊤)
    (hz : ((constantVariation σ hfix)^(q+1)) u = 0)
    (hinj : Function.Injective (((constantVariation σ hfix)^q) u)) : D.Simple := by
  let T := constantVariation σ hfix (V := V)
  have hfull : D.FullSolutions L := by
    have hle : Submodule.span L (Set.range (fun i : Fin (q+1) => (T^i.val) u)) ≤
        Submodule.span L {f | D.IsSolution f} := by
      apply Submodule.span_mono
      rintro _ ⟨i,rfl⟩
      exact hu i
    rw [hspan] at hle
    intro f
    exact hle Submodule.mem_top
  have htopne : (T^q) u ≠ 0 := by
    intro he
    obtain ⟨v,hv⟩ := exists_ne (0 : V)
    apply hv
    apply hinj
    change ((T^q) u) v = ((T^q) u) 0
    simp only [he,LinearMap.zero_apply]
  apply hfull.simple_of_top_variation σ ((T^q) u) hinj
  intro f hf hne
  have hmem := solution_mem_constant_span D hconstants
    (fun i : Fin (q+1) => (T^i.val) u) hu hi hspan f hf
  obtain ⟨n,c,_,hc,he,_⟩ := NilpotentChain.common_top T q u hz htopne f hmem hne
  refine ⟨n,algebraMap C L c,(map_ne_zero_iff _ (algebraMap C L).injective).mpr hc,?_⟩
  intro x
  have hh := LinearMap.congr_fun he x
  simpa only [T,constantVariation_pow_apply,LinearMap.smul_apply,Algebra.smul_def] using hh

end
end BinomialPowerSums.PeriodSubquotient.Connection
