import BinomialPowerSums.FourierSlices
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Absolute convergence of coefficient convolutions

We measure convergence at the reciprocal of the growth parameter. The
Cauchy product preserves this bound. Above the growth parameter, its
truncations against a geometric progression have an exponentially small
error, uniformly in the base of the progression.
-/

namespace BinomialPowerSums.SignedFreedom

open Finset PowerSeries
open scoped PowerSeries
noncomputable section

/-- Absolute convergence at the real point `1/R`, for `R > 0`. -/
def Converges (R : ℝ) (f : ℝ⟦X⟧) : Prop :=
  Summable (fun n => |coeff n f| / R^n)

def mass (R : ℝ) (f : ℝ⟦X⟧) : ℝ := ∑' n, |coeff n f| / R^n

variable {R : ℝ} {f g : ℝ⟦X⟧}

theorem mass_nonneg (hR : 0 < R) (f : ℝ⟦X⟧) : 0 ≤ mass R f :=
  tsum_nonneg fun _ => by positivity

theorem Converges.bound (hf : Converges R f) (hR : 0 < R) (n : ℕ) :
    |coeff n f| ≤ mass R f * R^n := by
  apply (div_le_iff₀ (by positivity : 0 < R^n)).mp
  simpa only [sum_singleton,mass] using
    (Summable.sum_le_tsum {n} (fun i _ => by positivity) hf)

theorem Converges.of_geometric {ρ L : ℝ} (hρ : 0 ≤ ρ) (hlt : ρ < R)
    (h : ∀ n, |coeff n f| ≤ L * ρ^n) : Converges R f := by
  have hR := hρ.trans_lt hlt
  have hs := (summable_geometric_of_lt_one (div_nonneg hρ hR.le)
    ((div_lt_one hR).mpr hlt)).mul_left L
  apply hs.of_nonneg_of_le (fun i => by positivity)
  intro n
  rw [div_pow,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (h n) (by positivity)

theorem Converges.const (R c : ℝ) : Converges R (C c) := by
  apply summable_of_ne_finset_zero (s := {0})
  intro n hn
  simp [coeff_C,show n ≠ 0 by simpa using hn]

theorem Converges.zero (R : ℝ) : Converges R 0 := by
  simpa using const R 0

theorem Converges.one (R : ℝ) : Converges R 1 := by
  simpa using const R 1

theorem Converges.add (hf : Converges R f) (hg : Converges R g) (hR : 0 < R) :
    Converges R (f + g) := by
  apply (Summable.add hf hg).of_nonneg_of_le (fun i => by positivity)
  intro n
  rw [map_add,← add_div]
  exact div_le_div_of_nonneg_right (abs_add_le _ _) (by positivity)

theorem Converges.sub (hf : Converges R f) (hg : Converges R g) (hR : 0 < R) :
    Converges R (f - g) := by
  have hn : Converges R (-g) := by simpa [Converges] using hg
  rw [sub_eq_add_neg]
  exact hf.add hn hR

theorem Converges.mul (hf : Converges R f) (hg : Converges R g) (hR : 0 < R) :
    Converges R (f * g) := by
  have hm (u : ℝ⟦X⟧) (hu : Converges R u) : Summable fun k => ‖coeff k u / R^k‖ := by
    simpa only [Converges,Real.norm_eq_abs,abs_div,abs_pow,abs_of_pos hR] using hu
  apply (summable_norm_sum_mul_antidiagonal_of_summable_norm (hm f hf) (hm g hg)).congr
  intro n
  rw [Real.norm_eq_abs,coeff_mul,← abs_of_pos (pow_pos hR n),← abs_div,sum_div]
  congr 1
  apply sum_congr rfl
  intro p hp
  rw [div_mul_div_comm,← pow_add,mem_antidiagonal.mp hp]

theorem Converges.sum {ι : Type*} (hR : 0 < R) (s : Finset ι) (a : ι → ℝ⟦X⟧)
    (ha : ∀ i ∈ s,Converges R (a i)) : Converges R (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [zero]
  | @insert i s hi ih =>
    rw [sum_insert hi]
    exact (ha i (mem_insert_self _ _)).add
      (ih fun j hj => ha j (mem_insert_of_mem hj)) hR

theorem Converges.prod {ι : Type*} (hR : 0 < R) (s : Finset ι) (a : ι → ℝ⟦X⟧)
    (ha : ∀ i ∈ s,Converges R (a i)) : Converges R (∏ i ∈ s, a i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [one]
  | @insert i s hi ih =>
    rw [prod_insert hi]
    exact (ha i (mem_insert_self _ _)).mul
      (ih fun j hj => ha j (mem_insert_of_mem hj)) hR

theorem Converges.congr_pos (hf : Converges R f)
    (he : ∀ n : ℕ, 0 < n → coeff n f = coeff n g) : Converges R g := by
  apply (summable_nat_add_iff 1).mp
  exact ((summable_nat_add_iff 1).mpr hf).congr (fun n => by rw [he _ (by omega)])


def trunc (f : ℝ⟦X⟧) (n : ℕ) (t : ℝ) : ℝ :=
  ∑ k ∈ range (n+1), coeff k f * t^(n-k)

def value (f : ℝ⟦X⟧) (t : ℝ) : ℝ := ∑' k, coeff k f / t^k

theorem Converges.trunc_le (hf : Converges R f) {t c : ℝ} (hR : 0 < R)
    (hc : R ≤ c) (ht : 0 ≤ t) (htc : t ≤ c) (n : ℕ) :
    |trunc f n t| ≤ mass R f * c^n := by
  have hc0 := hR.trans_le hc
  have hb : (∑ k ∈ range (n+1), |coeff k f| / R^k) ≤ mass R f :=
    Summable.sum_le_tsum _ (fun i _ => by positivity) hf
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ c^n))
  rw [sum_mul]
  apply sum_le_sum
  intro k hk
  have hk' : k ≤ n := mem_range_succ_iff.mp hk
  rw [abs_mul,abs_of_nonneg (pow_nonneg ht _)]
  calc
    _ = (|coeff k f| / R^k) * (R^k * t^(n-k)) := by field_simp
    _ ≤ (|coeff k f| / R^k) * (c^k * c^(n-k)) := by gcongr
    _ = _ := by rw [←pow_add,Nat.add_sub_of_le hk']

theorem Converges.trunc_error (hf : Converges R f) {t : ℝ} (hR : 0 < R)
    (ht : R < t) (n : ℕ) :
    |value f t * t^n - trunc f n t| ≤ mass R f * R^n := by
  have ht0 := hR.trans ht
  have hs : Summable (fun k => coeff k f / t^k) := by
    apply Summable.of_norm_bounded hf
    intro k
    rw [Real.norm_eq_abs,abs_div,abs_of_pos (pow_pos ht0 _)]
    gcongr
  have he : value f t * t^n - trunc f n t =
      ∑' k, (coeff (k+(n+1)) f / t^(k+(n+1))) * t^n := by
    rw [value,← hs.sum_add_tsum_nat_add (n+1),add_mul,tsum_mul_right,
      sum_mul,add_sub_right_comm]
    have hsum : (∑ k ∈ range (n+1), coeff k f / t^k * t^n) = trunc f n t := by
      apply sum_congr rfl
      intro k hk
      have hk' : k ≤ n := mem_range_succ_iff.mp hk
      rw [show t^n = t^k * t^(n-k) by rw [←pow_add,Nat.add_sub_of_le hk']]
      field_simp
    rw [hsum,sub_self,zero_add]
  rw [he]
  let a := fun k : ℕ => |coeff k f| / R^k
  have ha : Summable a := hf
  have htail : (∑' k, a (k+(n+1))) ≤ mass R f := by
    have h := ha.sum_add_tsum_nat_add (n+1)
    exact (le_add_of_nonneg_left (sum_nonneg (fun k _ => by dsimp [a]; positivity))).trans h.le
  have hmajor (k : ℕ) : ‖(coeff (k+(n+1)) f / t^(k+(n+1))) * t^n‖ ≤ a (k+(n+1))*R^n := by
    simp only [a,Real.norm_eq_abs,abs_mul,abs_div,abs_of_pos (pow_pos ht0 _)]
    rw [show k+(n+1)=k+1+n by omega,pow_add,pow_add R]
    rw [←div_div,←div_div _ (R^(k+1)),div_mul_cancel₀ _ (pow_pos ht0 n).ne',
      div_mul_cancel₀ _ (pow_pos hR n).ne']
    gcongr
  have hs' := ((summable_nat_add_iff (n+1)).mpr ha).mul_right (R^n)
  have hn := hs'.of_nonneg_of_le (fun i => norm_nonneg _) hmajor
  rw [← Real.norm_eq_abs]
  apply (norm_tsum_le_tsum_norm hn).trans
  apply (hn.tsum_le_tsum hmajor hs').trans
  rw [tsum_mul_right]
  exact mul_le_mul_of_nonneg_right htail (by positivity)

end
end BinomialPowerSums.SignedFreedom
