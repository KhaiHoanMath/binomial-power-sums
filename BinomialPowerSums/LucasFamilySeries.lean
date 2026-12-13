import BinomialPowerSums.LucasFamilyBoundary
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Algebra.Polynomial.Div
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors

/-! # Real evaluation and logarithmic bounds for Lucas families

A nonnegative series with coefficients bounded by `C R⁻ⁿ/(n+1)`
has at most logarithmic growth as the positive radius is approached.
Products of such series are bounded by powers of a logarithm. No
boundary convergence assumption is needed.
-/

namespace BinomialPowerSums.LucasRelations
open Filter Topology Finset PowerSeries
open scoped PowerSeries Polynomial
noncomputable section

variable {F G : ℝ⟦X⟧} {x R T : ℝ}

def realValue (F : ℝ⟦X⟧) (x : ℝ) : ℝ := ∑' n, coeff n F * x^n

theorem Converges.sum (h : Converges F x) :
    HasSum (fun n ↦ coeff n F * x^n) (realValue F x) := Summable.hasSum h

private theorem sum_mul_real (h : Converges F x) (h' : Converges G x) :
    HasSum (fun n ↦ coeff n (F*G) * x^n) (realValue F x * realValue G x) := by
  have he : (fun n ↦ coeff n (F*G) * x^n) =
      fun n ↦ ∑ z ∈ antidiagonal n,
        (coeff z.1 F * x^z.1) * (coeff z.2 G * x^z.2) := by
    ext n
    rw [coeff_mul,sum_mul]
    refine sum_congr rfl fun z hz ↦ ?_
    rw [← mem_antidiagonal.mp hz,pow_add]
    ring
  have hf : Summable (fun n ↦ ‖coeff n F * x^n‖) := by simpa only [Real.norm_eq_abs] using Summable.abs h
  have hg : Summable (fun n ↦ ‖coeff n G * x^n‖) := by simpa only [Real.norm_eq_abs] using Summable.abs h'
  rw [he,← h.sum.tsum_eq,← h'.sum.tsum_eq,
    tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hf hg]
  exact (summable_norm_sum_mul_antidiagonal_of_summable_norm hf hg).of_norm.hasSum

theorem Converges.mul (h : Converges F x) (h' : Converges G x) : Converges (F*G) x :=
  (sum_mul_real h h').summable

theorem realValue_mul (h : Converges F x) (h' : Converges G x) :
    realValue (F*G) x = realValue F x * realValue G x :=
  (sum_mul_real h h').tsum_eq

theorem polynomial_sum (p : ℝ[X]) (x : ℝ) :
    HasSum (fun n ↦ coeff n (p : ℝ⟦X⟧) * x^n) (p.eval x) := by
  simp only [Polynomial.coeff_coe,Polynomial.eval_eq_sum_range]
  apply hasSum_sum_of_ne_finset_zero
  intro n hn
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by simp at hn; omega),zero_mul]

theorem polynomial_converges (p : ℝ[X]) (x : ℝ) : Converges (p : ℝ⟦X⟧) x :=
  (polynomial_sum p x).summable

theorem one_converges (x : ℝ) : Converges 1 x := by
  simpa using polynomial_converges 1 x

theorem Converges.pow (h : Converges F x) (n : ℕ) : Converges (F^n) x := by
  induction n with
  | zero => rw [pow_zero]; exact one_converges _
  | succ n ih => rw [pow_succ]; exact ih.mul h

/-- Positivity and normalization preserve divergence under multiplication
by any series of the same type. -/
structure Normalized (F : ℝ⟦X⟧) : Prop where
  nonneg : ∀ i, 0 ≤ coeff i F
  first : coeff 0 F = 1

theorem Normalized.one : Normalized 1 := by
  constructor
  · intro i
    rw [coeff_one]
    split <;> norm_num
  · simp

theorem Normalized.mul (h : Normalized F) (h' : Normalized G) : Normalized (F*G) := by
  constructor
  · intro n
    rw [coeff_mul]
    exact sum_nonneg fun _ _ ↦ mul_nonneg (h.nonneg _) (h'.nonneg _)
  · simpa only [coeff_zero_eq_constantCoeff_apply,map_mul,mul_one] using
      congrArg₂ (· * ·) h.first h'.first

theorem Normalized.pow (h : Normalized F) (n : ℕ) : Normalized (F^n) := by
  induction n with
  | zero => rw [pow_zero]; exact Normalized.one
  | succ n ih => rw [pow_succ]; exact ih.mul h

theorem Normalized.value_ge (h : Normalized F) (hx : 0 ≤ x) (hs : Converges F x) :
    1 ≤ realValue F x := by
  have hv := hs.sum.summable.le_tsum 0
    (fun i _ ↦ mul_nonneg (h.nonneg i) (pow_nonneg hx i))
  simpa only [realValue,h.first,pow_zero,mul_one] using hv

theorem Normalized.of_mul_converges (h : Normalized F) (h' : Normalized G)
    (hx : 0 ≤ x) (hs : Converges (F*G) x) : Converges F x := by
  apply hs.sum.summable.of_nonneg_of_le (fun i ↦ mul_nonneg (h.nonneg i) (pow_nonneg hx i))
  intro n
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hx _)
  rw [coeff_mul]
  have hu := single_le_sum (s := antidiagonal n)
    (f := fun k : ℕ × ℕ ↦ coeff k.1 F * coeff k.2 G)
    (fun i _ ↦ mul_nonneg (h.nonneg i.1) (h'.nonneg i.2))
    (show (n,0) ∈ antidiagonal n from mem_antidiagonal.mpr (Nat.add_zero _))
  simpa only [h'.first,mul_one] using hu

/-- A common radial parameter approaching `R` from below. -/
def approach (R t : ℝ) : ℝ := R * (1 - Real.exp (-t))

theorem approach_limit (R : ℝ) : Tendsto (approach R) atTop (𝓝 R) := by
  unfold approach
  simpa using ((tendsto_const_nhds (x := (1:ℝ))).sub
    (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot)).const_mul R

theorem approach_inside (hr : 0 < R) :
    ∀ᶠ t in atTop, 0 < approach R t ∧ approach R t < R := by
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  unfold approach
  refine ⟨mul_pos hr (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos ht))),?_⟩
  exact mul_lt_of_lt_one_right hr (sub_lt_self _ (Real.exp_pos _))

/-- A bound by a power of the logarithm on the given approach. -/
def Slow (F : ℝ⟦X⟧) (R : ℝ) : Prop :=
  ∃ (d : ℕ) (C : ℝ), 0 < C ∧ ∀ᶠ t in atTop, Converges F (approach R t) ∧
    |realValue F (approach R t)| ≤ C*t^d

theorem Slow.one (R : ℝ) : Slow 1 R := by
  refine ⟨0,1,zero_lt_one,Eventually.of_forall fun t ↦ ⟨one_converges _,?_⟩⟩
  simp [realValue]

theorem Slow.mul (h : Slow F R) (h' : Slow G R) : Slow (F*G) R := by
  obtain ⟨d,C,hc,ht⟩ := h
  obtain ⟨e,D,hd,hu⟩ := h'
  refine ⟨d+e,C*D,mul_pos hc hd,?_⟩
  filter_upwards [ht,hu] with t hf hg
  refine ⟨hf.1.mul hg.1,?_⟩
  rw [realValue_mul hf.1 hg.1,abs_mul,pow_add,mul_mul_mul_comm C D]
  exact mul_le_mul hf.2 hg.2 (abs_nonneg _) ((abs_nonneg _).trans hf.2)

theorem Slow.pow (h : Slow F R) (n : ℕ) : Slow (F^n) R := by
  induction n with
  | zero => rw [pow_zero]; exact Slow.one _
  | succ n ih => rw [pow_succ]; exact ih.mul h

/-- The data used for one seed. -/
structure RadiusBounds (F : ℝ⟦X⟧) (R : ℝ) : Prop where
  positive : 0 < R
  normalized : Normalized F
  upper : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, coeff n F * R^n ≤ C / ((n:ℝ)+1)
  outside : ∀ x, R < x → ¬ Converges F x

theorem RadiusBounds.inside (h : RadiusBounds F R) (hx : 0 < x) (hlt : x < R) :
    Converges F x := by
  obtain ⟨C,hc,hu⟩ := h.upper
  have hr := h.positive
  have hs := (summable_geometric_of_lt_one (div_nonneg hx.le hr.le)
    ((div_lt_one hr).mpr hlt)).mul_left C
  apply hs.of_nonneg_of_le (fun n ↦ mul_nonneg (h.normalized.nonneg n) (pow_nonneg hx.le n))
  intro n
  calc
    _ = (coeff n F * R^n) * (x/R)^n := by rw [div_pow]; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right ((hu n).trans
      (div_le_self hc.le (by simp))) (by positivity)

theorem RadiusBounds.slow (h : RadiusBounds F T) (hr : 0 < R) (hle : R ≤ T) :
    Slow F R := by
  obtain ⟨C,hc,hu⟩ := h.upper
  refine ⟨1,2*C,by positivity,?_⟩
  filter_upwards [approach_inside hr,
    (approach_limit 1).eventually (lt_mem_nhds (by norm_num : (1:ℝ)/2 < 1))]
    with t ht hhalf
  have hs := h.inside ht.1 (ht.2.trans_le hle)
  have hy : 1/2 < 1 - Real.exp (-t) := by simpa [approach] using hhalf
  let y := 1 - Real.exp (-t)
  have hp : 0 < y := by unfold y; linarith
  have hl : |y| < 1 := by
    rw [abs_of_pos hp]
    exact sub_lt_self _ (Real.exp_pos _)
  have hlog : HasSum (fun n : ℕ ↦ y^(n+1) / ((n:ℝ)+1)) t := by
    simpa [y] using Real.hasSum_pow_div_log_of_abs_lt_one hl
  have hmain : HasSum (fun n : ℕ ↦ y^n / ((n:ℝ)+1)) (t/y) := by
    convert! hlog.mul_right y⁻¹ using 1
    ext n
    rw [pow_succ]
    field_simp
  have hm : realValue F (approach R t) ≤ C * (t/y) := by
    apply hasSum_le _ hs.sum (hmain.mul_left C)
    intro n
    change coeff n F * (R*y)^n ≤ _
    rw [mul_pow,← mul_assoc]
    have hu' := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le hle n)
      (h.normalized.nonneg n)).trans (hu n)
    exact (mul_le_mul_of_nonneg_right hu' (pow_nonneg hp.le n)).trans_eq (by ring)
  have hv := h.normalized.value_ge ht.1.le hs
  refine ⟨hs,?_⟩
  rw [abs_of_pos (zero_lt_one.trans_le hv),pow_one]
  rw [← mul_div_assoc, le_div_iff₀ hp] at hm
  change 1/2 < y at hy
  nlinarith

end
end BinomialPowerSums.LucasRelations
