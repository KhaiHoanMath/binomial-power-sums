import BinomialPowerSums.SeedMixtureCriterion
import BinomialPowerSums.SeedSharpTaylor

/-!
# Order formula with a canonical Taylor criterion

For a sum with one nonzero germ per label, put D equal to the sum of
the seed orders. Its least homogeneous order is D exactly when the
complete observed series belongs to the constant span of the low
canonical companions of the participating labels. Otherwise it is
D+1. The equality is over both ℚ(z) and ℂ(z).
-/

namespace BinomialPowerSums.SeedMixture

open PeriodSubquotient CompanionJets DifferentialBound DifferentialEquation Filter
open scoped RatFunc LaurentSeries Differential Classical
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] FifthComplex.parameter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000

local notation "K" => RatFunc ℂ
local notation "L" => LaurentSeries ℂ

theorem homogeneous_le_width (f : Label) : f.homogeneous ≤ f.width := by
  cases f <;> simp only [Label.homogeneous,Label.exponent,Label.width] <;> omega

private theorem low_order (f : Label) (j : Fin f.width) (hj : j.val < f.homogeneous) :
    HasRationalOrderAtMost f.order (PowerSeries.mk (f.companion j)) := by
  have h : ∃ R : Fin (f.order+1) → RatFunc ℚ, (∃ i, R i ≠ 0) ∧
      SeedSolutionSpan f.companion R ((f.exponent-2)/4) := by
    cases f with
    | ordinary s =>
      obtain ⟨R,hR,he⟩ := (SeedSharp.ordinary_least (s+3) (by omega)).1
      exact ⟨R,hR,SeedSharp.ordinary_seedSolutionSpan (r := s+3) (by omega) R hR he rfl⟩
    | alternating s =>
      obtain ⟨R,hR,he⟩ := (SeedSharp.alternating_least (s+3) (by omega)).1
      exact ⟨R,hR,SeedSharp.alternating_seedSolutionSpan (r := s+3) (by omega) R hR he rfl⟩
  obtain ⟨R,hR,he⟩ := h
  refine ⟨R,hR,(he (f.companion j)).mpr ⟨fun i => if i = j then 1 else 0,?_,?_⟩⟩
  · intro i hi
    have hij : i = j := by
      by_contra h
      exact hi (if_neg h)
    subst i
    exact Nat.le_of_lt_succ hj
  · intro n
    simp

/-- Each low companion gives a horizontal evaluation on the simple
seed module in the original Laurent field. -/
theorem low_horizontal (f : Label) (j : Fin f.width) (hj : j.val < f.homogeneous) :
    ∃ φ : block f →ₗ[K] L, (connection f).Horizontal ComplexSeed.ambient φ ∧
      φ (vector f 0) = series (f.companion j) := by
  let g : Unit → Label := fun _ => f
  let U : Unit → ℕ → ℚ := fun _ => f.companion j
  have h0 (a : Unit) : (U a : SequenceGerm) ≠ 0 :=
    fun h => companion_not_eventually_zero f j (Germ.coe_eq.mp h)
  have he : ∑ i, U i = f.companion j := by simp [U]
  have ht := (mixed_order g (fun _ _ _ => Subsingleton.elim ..) U
    (fun _ => f.companion_mem j) h0).2
  have hh : Homogeneous g (∑ i, U i) := by
    by_contra h
    have hle := ht.2 (show HasRationalOrderAtMost f.order (PowerSeries.mk (∑ i, U i)) by
      rw [he]; exact low_order f j hj)
    rw [if_neg h] at hle
    simp [g] at hle
  obtain ⟨φ,hφ,hv⟩ := hh
  refine ⟨φ (),hφ (),?_⟩
  rw [he] at hv
  simpa using hv

/-- Complete constant expansion in the low canonical companions of a label. -/
def lowSeries (f : Label) (a : Fin f.homogeneous → ℂ) : L :=
  ∑ j, RatFunc.C (a j) • series (f.companion (Fin.castLE (homogeneous_le_width f) j))

theorem lowSeries_iff (f : Label) (x : L) :
    (∃ φ : block f →ₗ[K] L, (connection f).Horizontal ComplexSeed.ambient φ ∧
      φ (vector f 0) = x) ↔ ∃ a, lowSeries f a = x := by
  constructor
  · rintro ⟨φ,hφ,rfl⟩
    obtain ⟨q,h,a,hq,he⟩ := horizontal_expansion f φ hφ
    have hh (n : ℕ) (hn : n = f.homogeneous) (hle : n ≤ f.width) (b : Fin n → ℂ) :
        ∃ a, lowSeries f a = ∑ j, RatFunc.C (b j) • series (f.companion (Fin.castLE hle j)) := by
      subst n
      exact ⟨b,rfl⟩
    rw [he]
    exact hh (q+1) hq h a
  · rintro ⟨a,rfl⟩
    let j (i : Fin f.homogeneous) := Fin.castLE (homogeneous_le_width f) i
    choose φ hφ he using fun i : Fin f.homogeneous => low_horizontal f (j i) i.isLt
    refine ⟨∑ i, RatFunc.C (a i) • φ i,?_,?_⟩
    · intro v
      simp only [LinearMap.sum_apply,LinearMap.smul_apply,map_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [hφ,Connection.leibniz,constant_deriv,Algebra.smul_def (0 : K),map_zero,zero_mul,zero_add]
    · simp only [LinearMap.sum_apply,LinearMap.smul_apply,he,lowSeries,j]

variable {ι : Type*} [Fintype ι] (f : ι → Label)

/-- A test of the entire observed series, including its initial terms. -/
def CanonicalSum (u : ℕ → ℚ) : Prop :=
  ∃ a : ∀ i, Fin (f i).homogeneous → ℂ, ∑ i, lowSeries (f i) (a i) = series u

theorem homogeneous_iff (u : ℕ → ℚ) : Homogeneous f u ↔ CanonicalSum f u := by
  constructor
  · rintro ⟨φ,hφ,he⟩
    choose a ha using fun i => (lowSeries_iff (f i) _).mp ⟨φ i,hφ i,rfl⟩
    exact ⟨a,by simp_rw [ha]; exact he⟩
  · rintro ⟨a,ha⟩
    choose φ hφ he using fun i => (lowSeries_iff (f i) _).mpr ⟨a i,rfl⟩
    exact ⟨φ,hφ,by simp_rw [he]; exact ha⟩

theorem exact_mixed_order (hf : Function.Injective f) (U : ι → ℕ → ℚ)
    (hu : ∀ i, (U i : SequenceGerm) ∈ (f i).solutions)
    (hn : ∀ i, (U i : SequenceGerm) ≠ 0) :
    let d := (∑ i, (f i).order) + if CanonicalSum f (∑ i, U i) then 0 else 1
    IsLeast {k | HasComplexOrderAtMost k (PowerSeries.mk (∑ i, U i))} d ∧
    IsLeast {k | HasRationalOrderAtMost k (PowerSeries.mk (∑ i, U i))} d := by
  have h := mixed_order f hf U hu hn
  simp_rw [homogeneous_iff] at h
  exact h

end
end BinomialPowerSums.SeedMixture
