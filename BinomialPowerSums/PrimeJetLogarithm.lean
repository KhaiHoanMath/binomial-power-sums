import BinomialPowerSums.CompanionJetsRepresentatives
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-! # A criterion for transcendence from slow unbounded growth

An algebraic function cannot be unbounded but smaller than every
negative power of the distance to a finite point. This elementary
argument in characteristic zero uses only the absolute convergence
of the given series along the chosen approach to the point.
-/

namespace BinomialPowerSums.PrimeJet

open Filter Topology Finset Polynomial
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section

/-- Absolute convergence holds automatically here since the ambient
space is finite dimensional over the reals. -/
def Value (x : ℂ) (f : ℂ⟦X⟧) (a : ℂ) :=
  HasSum (fun n ↦ PowerSeries.coeff n f * x^n) a

variable {x a b : ℂ} {f g : ℂ⟦X⟧}

theorem Value.mul (hf : Value x f a) (hg : Value x g b) :
    Value x (f*g) (a*b) := by
  unfold Value at *
  have he : (fun n ↦ PowerSeries.coeff n (f*g) * x^n) =
      fun n ↦ ∑ z ∈ antidiagonal n,
        (PowerSeries.coeff z.1 f * x^z.1) * (PowerSeries.coeff z.2 g * x^z.2) := by
    ext n
    rw [PowerSeries.coeff_mul, sum_mul]
    apply sum_congr rfl
    intro z hz
    rw [← mem_antidiagonal.mp hz, pow_add]
    ring
  rw [he, ← hf.tsum_eq, ← hg.tsum_eq,
    tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hf.summable.norm hg.summable.norm]
  exact (summable_norm_sum_mul_antidiagonal_of_summable_norm hf.summable.norm
    hg.summable.norm).of_norm.hasSum

private theorem Value.add (hf : Value x f a) (hg : Value x g b) :
    Value x (f+g) (a+b) := by
  unfold Value at *
  simpa [add_mul] using hf.add hg

theorem value_polynomial (x : ℂ) (p : Polynomial ℂ) :
    Value x (p : ℂ⟦X⟧) (p.eval x) := by
  unfold Value
  simp only [Polynomial.coeff_coe, eval_eq_sum_range]
  apply hasSum_sum_of_ne_finset_zero
  intro n hn
  rw [coeff_eq_zero_of_natDegree_lt (by simp at hn; omega), zero_mul]

private theorem Value.pow (hf : Value x f a) (n : ℕ) :
    Value x (f^n) (a^n) := by
  induction n with
  | zero => simpa using value_polynomial x 1
  | succ n ih => rw [pow_succ, pow_succ]; exact ih.mul hf

private theorem Value.sum (s : Finset ℕ) (u : ℕ → ℂ⟦X⟧) (v : ℕ → ℂ)
    (h : ∀ i, Value x (u i) (v i)) :
    Value x (∑ i ∈ s, u i) (∑ i ∈ s, v i) := by
  induction s using Finset.induction_on with
  | empty => simpa using value_polynomial x 0
  | insert i s hi ih => rw [sum_insert hi, sum_insert hi]; exact (h i).add ih

private theorem polynomial_relation (hf : Value x f a) (P : Polynomial (Polynomial ℂ))
    (hP : aeval (f : LaurentSeries ℂ) P = 0) :
    ∑ i ∈ range (P.natDegree+1), (P.coeff i).eval x * a^i = 0 := by
  have he : ∑ i ∈ range (P.natDegree+1), (P.coeff i : ℂ⟦X⟧) * f^i = 0 := by
    apply IsFractionRing.injective ℂ⟦X⟧ (LaurentSeries ℂ)
    rw [map_zero, map_sum, ← hP, aeval_eq_sum_range]
    apply sum_congr rfl
    intro i _
    rw [map_mul, map_pow, Algebra.smul_def,
      IsScalarTower.algebraMap_apply (Polynomial ℂ) (RatFunc ℂ) (LaurentSeries ℂ)]
    exact congrArg (fun z : LaurentSeries ℂ ↦ z * (f : LaurentSeries ℂ)^i)
      (RatFunc.coe_coe (P.coeff i))
  have hh := Value.sum (range (P.natDegree+1)) _ _
    (fun i ↦ (value_polynomial x (P.coeff i)).mul (hf.pow i))
  rw [he] at hh
  exact HasSum.unique hh (by simp [hasSum_zero])

private theorem primitive_relation (f : LaurentSeries ℂ) (a : ℂ)
    (h : IsAlgebraic (RatFunc ℂ) f) :
    ∃ P : Polynomial (Polynomial ℂ), aeval f P = 0 ∧
      ∃ i, (P.coeff i).eval a ≠ 0 := by
  classical
  have : Algebra.IsAlgebraic (Polynomial ℂ) (RatFunc ℂ) :=
    IsLocalization.isAlgebraic _ (nonZeroDivisors (Polynomial ℂ))
  have hx : IsAlgebraic (Polynomial ℂ) f := h.restrictScalars _
  have he : ∃ n : ℕ, ∃ (P : Polynomial (Polynomial ℂ)) (i : ℕ),
      (P.coeff i).natDegree = n ∧ P.coeff i ≠ 0 ∧ aeval f P = 0 := by
    obtain ⟨P,hne,hp⟩ := hx
    exact ⟨_,P,P.natDegree,rfl,leadingCoeff_ne_zero.mpr hne,hp⟩
  obtain ⟨P,i,hi,hne,hp⟩ := Nat.find_spec he
  refine ⟨P,hp,?_⟩
  by_contra! hz
  have hd : C (X - C a) ∣ P := (C_dvd_iff_dvd_coeff _ _).mpr fun i ↦
    dvd_iff_isRoot.mpr (hz i)
  obtain ⟨Q,hQ⟩ := hd
  rw [hQ, map_mul, aeval_C] at hp
  have hinj := IsFractionRing.injective (Polynomial ℂ) (RatFunc ℂ)
  have hn : algebraMap (Polynomial ℂ) (LaurentSeries ℂ) (X - C a) ≠ 0 := by
    rw [IsScalarTower.algebraMap_apply (Polynomial ℂ) (RatFunc ℂ) (LaurentSeries ℂ)]
    exact (map_ne_zero_iff _ (algebraMap (RatFunc ℂ) (LaurentSeries ℂ)).injective).mpr
      ((map_ne_zero_iff _ hinj).mpr (X_sub_C_ne_zero _))
  rw [hQ, coeff_C_mul] at hne hi
  have hQi := right_ne_zero_of_mul hne
  rw [natDegree_mul (X_sub_C_ne_zero _) hQi, natDegree_X_sub_C] at hi
  exact Nat.find_min he (show (Q.coeff i).natDegree < Nat.find he by omega)
    ⟨Q,i,rfl,hQi,(mul_eq_zero.mp hp).resolve_left hn⟩

private theorem slow_criterion (f : LaurentSeries ℂ) (z w : ℝ → ℂ) (c : ℂ)
    (hv : ∀ P : Polynomial (Polynomial ℂ), aeval f P = 0 →
      ∀ᶠ t in atTop, ∑ i ∈ range (P.natDegree+1), (P.coeff i).eval (z t) * w t^i = 0)
    (hz : Tendsto z atTop (𝓝 c)) (hne : ∀ᶠ t in atTop, w t ≠ 0)
    (hw : Tendsto (fun t ↦ (w t)⁻¹) atTop (𝓝 0))
    (hs : ∀ i : ℕ, Tendsto (fun t ↦ (z t - c)*w t^i) atTop (𝓝 0)) :
    Transcendental (RatFunc ℂ) f := by
  classical
  intro ha
  obtain ⟨P,hp,hx⟩ := primitive_relation f c ha
  let s := (range (P.natDegree+1)).filter (fun i ↦ (P.coeff i).eval c ≠ 0)
  have hs' : s.Nonempty := by
    obtain ⟨i,hi⟩ := hx
    refine ⟨i,mem_filter.mpr ⟨mem_range.mpr ?_,hi⟩⟩
    by_contra! h
    exact hi (by rw [coeff_eq_zero_of_natDegree_lt (by omega), eval_zero])
  let d := s.max' hs'
  obtain ⟨hd,hnd⟩ := mem_filter.mp (max'_mem s hs')
  let lim (i : ℕ) := if i=d then (P.coeff i).eval c else 0
  let h (i : ℕ) (t : ℝ) := ((P.coeff i).eval (z t) * w t^i) / w t^d
  have hh (i : ℕ) (hi : i ∈ range (P.natDegree+1)) : Tendsto (h i) atTop (𝓝 (lim i)) := by
    have hcoeff := ((P.coeff i).continuous.tendsto c).comp hz
    rcases lt_trichotomy i d with hlt | rfl | hgt
    · have hv' := hcoeff.mul (hw.pow (d-i))
      rw [zero_pow (by omega : d-i ≠ 0), mul_zero] at hv'
      rw [show lim i = 0 by simp [lim, hlt.ne]]
      apply hv'.congr'
      filter_upwards [hne] with t ht
      simp only [h, Function.comp_apply, inv_pow]
      rw [show w t^d = w t^i * w t^(d-i) by rw [← pow_add]; congr; omega]
      field_simp
    · rw [show lim d = (P.coeff d).eval c by simp [lim]]
      apply hcoeff.congr'
      filter_upwards [hne] with t ht
      simp [h, ht]
    · have hzero : (P.coeff i).eval c = 0 := by
        by_contra h'
        exact hgt.not_ge (le_max' s i (mem_filter.mpr ⟨hi,h'⟩))
      obtain ⟨Q,hQ⟩ := dvd_iff_isRoot.mpr (show IsRoot (P.coeff i) c from hzero)
      have hv' := (hs (i-d)).mul ((Q.continuous.tendsto c).comp hz)
      rw [zero_mul] at hv'
      rw [show lim i = 0 by simp [lim, hgt.ne']]
      apply hv'.congr'
      filter_upwards [hne] with t ht
      simp only [h, Function.comp_apply, hQ, eval_mul, eval_sub, eval_X, eval_C]
      rw [show w t^i = w t^d * w t^(i-d) by rw [← pow_add]; congr; omega]
      field_simp
  have hsum : Tendsto (fun t ↦ ∑ i ∈ range (P.natDegree+1), h i t) atTop
      (𝓝 (∑ i ∈ range (P.natDegree+1), lim i)) := tendsto_finsetSum _ hh
  have hsum0 : Tendsto (fun t ↦ ∑ i ∈ range (P.natDegree+1), h i t) atTop (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [hv P hp] with t ht
    simp only [h, ← Finset.sum_div, ht,
      zero_div]
  have he := tendsto_nhds_unique hsum hsum0
  exact hnd (by simpa [lim, show d ∈ range (P.natDegree+1) from hd] using he)

/-- The function tends to infinity while every power times the distance
to the boundary tends to zero. -/
theorem slow_growth_transcendental (f : ℂ⟦X⟧) (z w : ℝ → ℂ) (c : ℂ)
    (hv : ∀ᶠ t in atTop, HasSum (fun n ↦ PowerSeries.coeff n f * z t^n) (w t))
    (hz : Tendsto z atTop (𝓝 c)) (hne : ∀ᶠ t in atTop, w t ≠ 0)
    (hw : Tendsto (fun t ↦ (w t)⁻¹) atTop (𝓝 0))
    (hs : ∀ i : ℕ, Tendsto (fun t ↦ (z t - c)*w t^i) atTop (𝓝 0)) :
    Transcendental (RatFunc ℂ) (f : LaurentSeries ℂ) := by
  apply slow_criterion _ z w c _ hz hne hw hs
  intro P hp
  filter_upwards [hv] with t ht
  exact polynomial_relation ht P hp

private theorem quotient_relation (hf : Value x f a) (hg : Value x g b)
    (hb : b ≠ 0) (hgne : (g : LaurentSeries ℂ) ≠ 0) (P : Polynomial (Polynomial ℂ))
    (hP : aeval ((f : LaurentSeries ℂ) / (g : LaurentSeries ℂ)) P = 0) :
    ∑ i ∈ range (P.natDegree+1), (P.coeff i).eval x * (a/b)^i = 0 := by
  let d := P.natDegree
  have aux (A B C : ℂ) (hB : B ≠ 0) (i : ℕ) (hi : i ≤ d) :
      C * (A/B)^i * B^d = (C * A^i) * B^(d-i) := by
    rw [div_pow, show B^d = B^i * B^(d-i) by rw [← pow_add, Nat.add_sub_of_le hi]]
    field_simp
  have he : ∑ i ∈ range (P.natDegree+1),
      ((P.coeff i : ℂ⟦X⟧) * f^i) * g^(d-i) = 0 := by
    apply IsFractionRing.injective ℂ⟦X⟧ (LaurentSeries ℂ)
    have he' := congrArg (fun v : LaurentSeries ℂ ↦ v * (g : LaurentSeries ℂ)^d) hP
    simp only [aeval_eq_sum_range, sum_mul, zero_mul] at he'
    rw [map_zero, map_sum, ← he']
    apply sum_congr rfl
    intro i hi
    have hi' : i ≤ d := Nat.le_of_lt_succ (mem_range.mp hi)
    rw [map_mul, map_pow, map_mul, map_pow, Algebra.smul_def,
      IsScalarTower.algebraMap_apply (Polynomial ℂ) (RatFunc ℂ) (LaurentSeries ℂ)]
    change (((P.coeff i : ℂ⟦X⟧) : LaurentSeries ℂ) * (f : LaurentSeries ℂ)^i) *
        (g : LaurentSeries ℂ)^(d-i) = _
    rw [RatFunc.coe_coe, div_pow,
      show (g : LaurentSeries ℂ)^d = (g : LaurentSeries ℂ)^i * (g : LaurentSeries ℂ)^(d-i)
        by rw [← pow_add, Nat.add_sub_of_le hi']]
    field_simp
    exact mul_comm _ _
  have hh := Value.sum (range (P.natDegree+1)) _ _ (fun i ↦
    ((value_polynomial x (P.coeff i)).mul (hf.pow i)).mul (hg.pow (d-i)))
  rw [he] at hh
  apply mul_right_cancel₀ (pow_ne_zero d hb)
  rw [sum_mul, zero_mul]
  refine Eq.trans ?_ (HasSum.unique hh (by simp [hasSum_zero]))
  exact sum_congr rfl fun i hi ↦ aux _ _ _ hb i (Nat.le_of_lt_succ (mem_range.mp hi))

/-- The same test for a quotient. Only the numerator and denominator
series separately need to converge on this approach. -/
theorem quotient_slow_transcendental (f g : ℂ⟦X⟧) (z u v : ℝ → ℂ) (c : ℂ)
    (hgne : (g : LaurentSeries ℂ) ≠ 0)
    (hu : ∀ᶠ t in atTop, HasSum (fun n ↦ PowerSeries.coeff n f * z t^n) (u t))
    (hv : ∀ᶠ t in atTop, HasSum (fun n ↦ PowerSeries.coeff n g * z t^n) (v t))
    (hz : Tendsto z atTop (𝓝 c)) (hne : ∀ᶠ t in atTop, u t ≠ 0 ∧ v t ≠ 0)
    (hw : Tendsto (fun t ↦ (u t / v t)⁻¹) atTop (𝓝 0))
    (hs : ∀ i : ℕ, Tendsto (fun t ↦ (z t - c)*(u t / v t)^i) atTop (𝓝 0)) :
    Transcendental (RatFunc ℂ) ((f : LaurentSeries ℂ) / (g : LaurentSeries ℂ)) := by
  apply slow_criterion _ z (fun t ↦ u t / v t) c _ hz _ hw hs
  · intro P hp
    filter_upwards [hu,hv,hne] with t h₁ h₂ h₃
    exact quotient_relation h₁ h₂ h₃.2 hgne P hp
  · filter_upwards [hne] with t h
    exact div_ne_zero h.1 h.2

end
end BinomialPowerSums.PrimeJet
