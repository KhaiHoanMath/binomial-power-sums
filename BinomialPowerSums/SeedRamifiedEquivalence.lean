import BinomialPowerSums.SeedRamifiedSpan

/-! # Equivalence of the ramified frame and solution-field criteria

A regular logarithmic frame with residue killed by `b` yields a full
system on the actual ramified logarithm field, with all variation
operators of index at most `b`. Conversely, a monodromy bound on that
field gives a ramified frame. This is a statement about differential
modules, with no assumptions on their geometric origin.
-/

namespace BinomialPowerSums.GeometricObstruction.Ramified.Comparison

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

open Polynomial
local notation "E" => QuarticJet.Frobenius.LogField
local notation "inc" => (@algebraMap (Polynomial L) (RatFunc L)
  (inferInstance : CommSemiring (Polynomial L)) (inferInstance : Semiring (RatFunc L)) inferInstance)

variable {e b n : ℕ} {he : 0 < e} {c : ℂ} {hc : c ≠ 0}

open Gauge Exponential
variable {d : ℕ} {V : Type} [AddCommGroup V] [Module QK V]
  {D : Connection QK V}
local notation "Mat" => (Matrix (Fin d) (Fin d) ℂ)
local notation "oneC" => (one_ne_zero : (1 : ℂ) ≠ 0)

section HorizontalSpan

variable [Algebra QK E] [Differential E] (h : IsCover he oneC)
    (σ : E ≃ₐ[QK] E) (hfix : ∀ a : L, σ (coefficient a) = coefficient a)
    (ht : σ logarithm = logarithm + 1)

omit [Differential E] in
private theorem variation_sum {ι : Type} (s : Finset ι) (a y : ι → E)
    (ha : ∀ i ∈ s, σ (a i) = a i) (m : ℕ) :
    (variation σ)^[m] (∑ i ∈ s, a i * y i) =
      ∑ i ∈ s, a i * (variation σ)^[m] (y i) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply',ih,variation,map_sum,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    rw [map_mul,ha i hi,Function.iterate_succ_apply',variation,mul_sub]

include h hfix ht in
theorem constant_system (F : Frame he n d V) (N : Matrix (Fin d) (Fin d) ℂ)
    (hs : F.IsLogarithmic D (PowerSeries.C N)) (hn : N^b = 0) :
    D.FullSolutions E ∧ ∀ f : V →ₗ[QK] E, D.IsSolution f →
      ∀ v, (variation σ)^[b] (f v) = 0 := by
  classical
  let A := {f : V →ₗ[QK] E | D.IsSolution f ∧ ∀ v, (variation σ)^[b] (f v) = 0}
  have hspan : ∀ g : V →ₗ[QK] E, g ∈ Submodule.span E A := by
    apply RowSpan.span h F _ hn
    intro i k
    apply Submodule.subset_span
    refine ⟨Rows.horizontal h hs hn i k,fun v => ?_⟩
    exact variation_bound σ hfix ht (fun l => Rows.chain F N (k+l) v i) b
  constructor
  · exact fun g => Submodule.span_mono (s := A) (fun _ hf => hf.1) (hspan g)
  intro f hf v
  let u : A → V →ₗ[QK] E := fun g => g.val
  obtain ⟨ι,j,_,hsp,hi⟩ := exists_linearIndependent' E u
  have hu : ∀ i, D.IsSolution ((u ∘ j) i) := fun i => (j i).prop.1
  have hm : f ∈ Submodule.span E (Set.range (u ∘ j)) := by
    rw [hsp,show Set.range u = A from Subtype.range_val]
    exact hspan f
  obtain ⟨a,ha⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hm
  change ∑ i ∈ a.support, a i • (u ∘ j) i = f at ha
  have hc := Connection.constants_of_solution_sum a.support a (u ∘ j) hu hi (by rw [ha]; exact hf)
  have hfix' (i) (hi : i ∈ a.support) : σ (a i) = a i := by
    obtain ⟨c,hc'⟩ := h.constants _ (hc i hi)
    rw [hc',IsScalarTower.algebraMap_apply ℂ L E]
    exact hfix _
  rw [← ha,LinearMap.sum_apply]
  simp only [LinearMap.smul_apply,smul_eq_mul]
  rw [variation_sum σ a.support a (fun i => (u ∘ j) i v) hfix' b]
  apply Finset.sum_eq_zero
  intro i _
  exact mul_eq_zero_of_right _ ((j i).prop.2 v)

end HorizontalSpan

end
end BinomialPowerSums.GeometricObstruction.Ramified.Comparison

namespace BinomialPowerSums.GeometricObstruction.Ramified

open QuarticJet QuarticJet.Frobenius PrimeJet CompanionJets PeriodSubquotient RelativePeriodAlgebra
open scoped Differential PowerSeries LaurentSeries RatFunc Polynomial
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] rationalParameter
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000
local notation "QK" => RatFunc ℚ
variable {e n d b : ℕ} {he : 0 < e} {V : Type} [AddCommGroup V] [Module QK V]
  {D : Connection QK V}

/-- A full system and the bound for the single turn itself, on the cover
where the given frame is defined. -/
theorem Frame.IsLogarithmic.full_turn {F : Frame he n d V}
    {A : PowerSeries (Matrix (Fin d) (Fin d) ℂ)}
    (h : F.IsLogarithmic D A) (hn : (PowerSeries.coeff 0 A)^b = 0) :
    letI := Standard.algebra he
    letI := Standard.differential he
    D.FullSolutions LogField ∧ ∀ f : V →ₗ[QK] LogField, D.IsSolution f →
      ∀ v, (variation (Standard.turn he))^[b] (f v) = 0 := by
  let := Standard.algebra he
  let := Standard.differential he
  obtain ⟨F',hf⟩ := Gauge.normalize F h ⟨b,hn⟩
  exact Comparison.constant_system (Standard.cover he) (Standard.turn he)
    (FormalLog.turn_coefficient L) (FormalLog.turn_log L) F' (PowerSeries.coeff 0 A) hf hn

theorem HasFrameAt.localMonodromyAt (h : HasFrameAt he D b) : LocalMonodromyAt he D b := by
  obtain ⟨_,_,_,_,h,hn⟩ := h
  let := Standard.algebra he
  let := Standard.differential he
  obtain ⟨hf,hv⟩ := h.full_turn hn
  exact ⟨hf,1,by decide,by rw [pow_one]; exact hv⟩

theorem hasFrameAt_iff :
    HasFrameAt he D b ↔ FiniteDimensional QK V ∧ LocalMonodromyAt he D b := by
  constructor
  · intro h
    refine ⟨?_,h.localMonodromyAt⟩
    obtain ⟨_,_,F,_⟩ := h
    exact F.basis.finiteDimensional_of_finite
  · rintro ⟨_,hm⟩
    exact hm.hasFrameAt

theorem HasFrame.localMonodromy (h : HasFrame D b) : LocalMonodromy D b := by
  obtain ⟨e,he,h⟩ := h
  exact ⟨e,he,(show HasFrameAt he D b from h).localMonodromyAt⟩

theorem hasFrame_iff :
    HasFrame D b ↔ FiniteDimensional QK V ∧ LocalMonodromy D b := by
  constructor
  · intro h
    refine ⟨?_,h.localMonodromy⟩
    obtain ⟨_,_,_,_,F,_⟩ := h
    exact F.basis.finiteDimensional_of_finite
  · rintro ⟨_,hm⟩
    exact hm.hasFrame

end
end BinomialPowerSums.GeometricObstruction.Ramified
