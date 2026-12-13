import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.Integer
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Complex.Basic
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Transfer of linear implications to large prime characteristics

A family of integral rows may have infinitely many members. If its right
kernel over the rationals lies in the kernel of another integral row,
finite-dimensional duality expresses the latter as a finite linear
combination of the former. Clearing one common denominator leaves only
finitely many exceptional primes.
-/

namespace BinomialPowerSums.LucasRelations

open Finset Filter
open scoped nonZeroDivisors
noncomputable section

variable {S : Type*} [Fintype S]

private def form (a : S → ℤ) : (S → ℚ) →ₗ[ℚ] ℚ where
  toFun v := ∑ i, (a i : ℚ) * v i
  map_add' v w := by simp [mul_add, sum_add_distrib]
  map_smul' c v := by
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, mul_sum]
    exact sum_congr rfl (fun _ _ ↦ mul_left_comm _ _ _)

private theorem form_single [DecidableEq S] (a : S → ℤ) (i : S) :
    form a (Pi.single i 1) = (a i : ℚ) := by
  simp [form, Pi.single_apply]

/-- One integral certificate, valid simultaneously in all characteristics
in which the nonzero multiplier remains invertible. -/
theorem linear_certificate (A : ℕ → S → ℤ) (w : S → ℤ)
    (h : ∀ v : S → ℚ, (∀ n, ∑ i, (A n i : ℚ) * v i = 0) →
      ∑ i, (w i : ℚ) * v i = 0) :
    ∃ (d : ℤ) (s : Finset ℕ) (b : ℕ → ℤ), d ≠ 0 ∧
      ∀ i, d * w i = ∑ n ∈ s, b n * A n i := by
  classical
  have hk : (⨅ n, LinearMap.ker (form (A n))) ≤ LinearMap.ker (form w) := by
    intro v hv
    apply LinearMap.mem_ker.mpr
    exact h v (fun n ↦ LinearMap.mem_ker.mp ((Submodule.mem_iInf _).mp hv n))
  obtain ⟨c,hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp
    (FiniteDimensional.mem_span_of_iInf_ker_le_ker hk)
  have hw (i : S) : ∑ n ∈ c.support, c n * (A n i : ℚ) = (w i : ℚ) := by
    have he := LinearMap.congr_fun hc (Pi.single i (1:ℚ))
    simpa only [Finsupp.sum, LinearMap.sum_apply, LinearMap.smul_apply,
      smul_eq_mul, form_single] using he
  obtain ⟨⟨d,hd⟩,hb⟩ :=
    IsLocalization.exist_integer_multiples (nonZeroDivisors ℤ) c.support c
  simp only [IsLocalization.IsInteger, RingHom.mem_rangeS] at hb
  choose a ha using hb
  let b (n : ℕ) := if hn : n ∈ c.support then a n hn else 0
  have hcast (n : ℕ) (hn : n ∈ c.support) : (b n : ℚ) = (d : ℚ) * c n := by
    unfold b
    rw [dif_pos hn]
    simpa [zsmul_eq_mul] using ha n hn
  refine ⟨d, c.support, b, nonZeroDivisors.ne_zero hd, fun i ↦ ?_⟩
  apply Int.cast_injective (α := ℚ)
  rw [Int.cast_mul, Int.cast_sum, ← hw, mul_sum]
  apply sum_congr rfl
  intro n hn
  rw [Int.cast_mul, hcast n hn, mul_assoc]

/-- To test the hypothesis over the rationals, it suffices to test integral
vectors. The multiplier clearing a vector may depend on the vector. -/
theorem linear_rat_int (A : ℕ → S → ℤ) (w : S → ℤ)
    (h : ∀ v : S → ℤ, (∀ n, ∑ i, A n i * v i = 0) → ∑ i, w i * v i = 0) :
    ∀ v : S → ℚ, (∀ n, ∑ i, (A n i : ℚ) * v i = 0) → ∑ i, (w i : ℚ) * v i = 0 := by
  intro v hv
  obtain ⟨⟨d,hd⟩,hu⟩ :=
    IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) v
  simp only [IsLocalization.IsInteger, RingHom.mem_rangeS] at hu
  choose u hu using hu
  have hu' (i : S) : (u i : ℚ) = (d : ℚ) * v i := by
    simpa [zsmul_eq_mul] using hu i
  have hcast (a : S → ℤ) :
      ((∑ i, a i * u i : ℤ) : ℚ) = (d : ℚ) * ∑ i, (a i : ℚ) * v i := by
    rw [Int.cast_sum, mul_sum]
    apply sum_congr rfl
    intro i _
    rw [Int.cast_mul, hu', mul_left_comm]
  have he (n : ℕ) : ∑ i, A n i * u i = 0 := by
    apply Int.cast_injective (α := ℚ)
    rw [hcast, hv, mul_zero, Int.cast_zero]
  have hd' : (d : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (nonZeroDivisors.ne_zero hd)
  apply mul_left_cancel₀ hd'
  rw [← hcast, h u he, Int.cast_zero, mul_zero]

private theorem certificate_apply {K : Type*} [Field K] (A : ℕ → S → ℤ) (w : S → ℤ)
    {d : ℤ} {s : Finset ℕ} {b : ℕ → ℤ} (hd : (d : K) ≠ 0)
    (hw : ∀ i, d * w i = ∑ n ∈ s, b n * A n i)
    (v : S → K) (hv : ∀ n ∈ s, ∑ i, (A n i : K) * v i = 0) :
    ∑ i, (w i : K) * v i = 0 := by
  have hcast (i : S) : (d : K) * w i = ∑ n ∈ s, (b n : K) * A n i := by
    simpa only [Int.cast_mul, Int.cast_sum] using congrArg (fun t : ℤ ↦ (t:K)) (hw i)
  apply mul_left_cancel₀ hd
  rw [mul_zero, mul_sum]
  simp_rw [← mul_assoc, hcast, sum_mul]
  rw [sum_comm]
  apply sum_eq_zero
  intro n hn
  simp only [mul_assoc, ← mul_sum, hv n hn, mul_zero]

/-- In characteristic `p` it suffices to test the first `p` rows. -/
theorem linear_transfer_lt (A : ℕ → S → ℤ) (w : S → ℤ)
    (h : ∀ v : S → ℚ, (∀ n, ∑ i, (A n i : ℚ) * v i = 0) →
      ∑ i, (w i : ℚ) * v i = 0) :
    ∀ᶠ p : ℕ in atTop, p.Prime → ∀ v : S → ZMod p,
      (∀ n < p, ∑ i, (A n i : ZMod p) * v i = 0) →
      ∑ i, (w i : ZMod p) * v i = 0 := by
  obtain ⟨d,s,b,hd,hw⟩ := linear_certificate A w h
  filter_upwards [eventually_gt_atTop d.natAbs, eventually_gt_atTop (s.sup id)]
    with p hp hs
  intro hprime v hv
  let _ : Fact p.Prime := ⟨hprime⟩
  have hdp : (d : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
    intro he
    have hdiv : p ∣ d.natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr he
    exact hp.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr hd) hdiv)
  exact certificate_apply A w hdp hw v (fun n hn ↦ hv n ((le_sup (f := id) hn).trans_lt hs))

/-- Transfer a rational kernel inclusion to all sufficiently large primes. -/
theorem linear_transfer (A : ℕ → S → ℤ) (w : S → ℤ)
    (h : ∀ v : S → ℚ, (∀ n, ∑ i, (A n i : ℚ) * v i = 0) →
      ∑ i, (w i : ℚ) * v i = 0) :
    ∀ᶠ p : ℕ in atTop, p.Prime → ∀ v : S → ZMod p,
      (∀ n, ∑ i, (A n i : ZMod p) * v i = 0) →
      ∑ i, (w i : ZMod p) * v i = 0 := by
  filter_upwards [linear_transfer_lt A w h] with p hp
  exact fun hprime v hv ↦ hp hprime v (fun n _ ↦ hv n)

/-- The modular implication follows directly from testing integer vectors. -/
theorem linear_transfer_int (A : ℕ → S → ℤ) (w : S → ℤ)
    (h : ∀ v : S → ℤ, (∀ n, ∑ i, A n i * v i = 0) → ∑ i, w i * v i = 0) :
    ∀ᶠ p : ℕ in atTop, p.Prime → ∀ v : S → ZMod p,
      (∀ n, ∑ i, (A n i : ZMod p) * v i = 0) →
      ∑ i, (w i : ZMod p) * v i = 0 :=
  linear_transfer A w (linear_rat_int A w h)

/-- The same integral certificate works for complex vectors. -/
theorem linear_complex_int (A : ℕ → S → ℤ) (w : S → ℤ)
    (h : ∀ v : S → ℤ, (∀ n, ∑ i, A n i * v i = 0) → ∑ i, w i * v i = 0) :
    ∀ v : S → ℂ, (∀ n, ∑ i, (A n i : ℂ) * v i = 0) →
      ∑ i, (w i : ℂ) * v i = 0 := by
  obtain ⟨d,s,b,hd,hw⟩ := linear_certificate A w (linear_rat_int A w h)
  intro v hv
  exact certificate_apply A w (Int.cast_ne_zero.mpr hd) hw v (fun n _ ↦ hv n)

/-- Transfer a complex kernel inclusion to all sufficiently large primes. -/
theorem linear_transfer_complex (A : ℕ → S → ℤ) (w : S → ℤ)
    (h : ∀ v : S → ℂ, (∀ n, ∑ i, (A n i : ℂ) * v i = 0) →
      ∑ i, (w i : ℂ) * v i = 0) :
    ∀ᶠ p : ℕ in atTop, p.Prime → ∀ v : S → ZMod p,
      (∀ n, ∑ i, (A n i : ZMod p) * v i = 0) →
      ∑ i, (w i : ZMod p) * v i = 0 := by
  apply linear_transfer_int
  intro v hv
  apply Int.cast_injective (α := ℂ)
  simp only [Int.cast_sum, Int.cast_mul, Int.cast_zero]
  apply h
  intro n
  simpa only [Int.cast_sum, Int.cast_mul, Int.cast_zero] using
    congrArg (fun t : ℤ ↦ (t:ℂ)) (hv n)

end
end BinomialPowerSums.LucasRelations
