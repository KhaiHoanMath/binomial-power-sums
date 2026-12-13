import BinomialPowerSums.MixedMomentDeterminant
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Algebra.Polynomial

/-! # The two hyperbolic moment families of Proposition A.4

The mixed determinant criterion applies to arbitrary strictly increasing
subsequences of each family. All moments below the indicated pole bound
are absolutely integrable, including when the bound is attained.
-/

namespace BinomialPowerSums.MixedMoments

open PositiveProductMinors Finset Matrix MeasureTheory Polynomial
open scoped Real

noncomputable section

/-- The product of powers in a centered row, with indexing starting at zero. -/
def products (r : ℕ) (c : ℕ → ℝ) (a : ℕ) (z : ℝ) :=
  ∏ b ∈ range a, (z + c b)^r

theorem products_eq {r : ℕ} (hr : 0 < r) (c : ℕ → ℝ) (a : ℕ) (z : ℝ) :
    products r c a z = Q (fun i ↦ c (i/r)) (r*a) z := by
  induction a with
  | zero => simp [products,Q]
  | succ a ih =>
    rw [products,prod_range_succ, ← products,ih,Nat.mul_succ,Q,Q,prod_range_add]
    congr 1
    have ht (i : ℕ) (hi : i ∈ range r) : (r*a+i)/r = a := by
      rw [add_comm,Nat.add_mul_div_left _ _ hr, Nat.div_eq_of_lt (mem_range.mp hi),zero_add]
    rw [prod_congr rfl (fun i hi ↦ congrArg (fun k ↦ z+c k) (ht i hi)),prod_const,card_range]

/-- A positive weight preserves strict positivity at ordered nodes. -/
theorem strictSystem_products {r m : ℕ} (hr : 0 < r) {c : ℕ → ℝ} (hc : ∀ i, 0 ≤ c i)
    {a : Fin m → ℕ} (ha : StrictMono a) {w : ℝ → ℝ} (hw : ∀ y, 0 < y → 0 < w y) :
    StrictSystem (fun i y ↦ products r c (a i) (y^2) * w y) := by
  intro y hy hs
  have hs' : StrictMono (fun i ↦ y i ^ 2) := by
    intro i j hij
    exact pow_lt_pow_left₀ (hs hij) (hy i).le (by decide)
  have ha' : StrictMono (fun i ↦ r * a i) :=
    fun _ _ h ↦ Nat.mul_lt_mul_of_pos_left (ha h) hr
  let M := Matrix.of fun i j ↦ products r c (a i) (y j ^ 2)
  have hm : 0 < M.det := by
    simp only [M,products_eq hr]
    exact det_pos (fun i ↦ hc (i/r)) _ _ ha' hs' (fun i ↦ pow_pos (hy i) _)
  have ht : (Matrix.of fun i j ↦ products r c (a i) (y j ^ 2) * w (y j)) =
      Matrix.of (fun i j ↦ w (y j) * M i j) := by
    ext i j
    exact mul_comm _ _
  rw [ht,det_mul_row (fun j ↦ w (y j)) M]
  exact mul_pos (prod_pos fun i _ ↦ hw _ (hy i)) hm

/-- The even branch uses decreasing positive nodes. -/
def evenNode (y : ℝ) := (Real.cosh (π*y)^2)⁻¹

/-- The minus sign gives increasing negative nodes for the odd branch. -/
def oddNode (y : ℝ) := -(Real.sinh (π*y)^2)⁻¹

/-- The two weights are separated from their polynomial factors. -/
def evenWeight (δ : ℕ) (y : ℝ) := (Real.cosh (π*y)^δ)⁻¹

def oddWeight (r δ c : ℕ) (y : ℝ) := y^r * Real.cosh (π*y)^c / Real.sinh (π*y)^δ

private theorem le_sinh_pi {y : ℝ} (hy : 0 < y) : y ≤ Real.sinh (π*y) := by
  have ht : 2*y ≤ π*y := mul_le_mul_of_nonneg_right Real.two_le_pi hy.le
  have he : Real.exp (-(π*y)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  rw [Real.sinh_eq]
  linarith [Real.add_one_le_exp (π*y)]

private theorem sinh_pi_strict : StrictMono (fun y : ℝ ↦ Real.sinh (π*y)) := by
  intro x y hxy
  have ht := mul_lt_mul_of_pos_left hxy Real.pi_pos
  simp only [Real.sinh_eq]
  linarith [Real.exp_lt_exp.mpr ht,Real.exp_lt_exp.mpr (neg_lt_neg ht)]

theorem hyperbolicBranches : Branches evenNode oddNode := by
  constructor
  · intro x hx y hy hxy
    have hp := (show 0 < x from hx).trans_le (le_sinh_pi hx)
    apply (inv_lt_inv₀ (pow_pos (Real.cosh_pos _) _) (pow_pos (Real.cosh_pos _) _)).mpr
    rw [Real.cosh_sq,Real.cosh_sq]
    exact add_lt_add_left (pow_lt_pow_left₀ (sinh_pi_strict hxy) hp.le (by decide)) _
  · intro x hx y hy hxy
    have hp := (show 0 < x from hx).trans_le (le_sinh_pi hx)
    have hq := (show 0 < y from hy).trans_le (le_sinh_pi hy)
    exact neg_lt_neg ((inv_lt_inv₀ (pow_pos hq _) (pow_pos hp _)).mpr
      (pow_lt_pow_left₀ (sinh_pi_strict hxy) hp.le (by decide)))
  · intro x y _ hy
    exact lt_trans (neg_lt_zero.mpr (inv_pos.mpr (pow_pos (hy.trans_le (le_sinh_pi hy)) _)))
      (inv_pos.mpr (pow_pos (Real.cosh_pos _) _))

private def productPoly (r : ℕ) (c : ℕ → ℝ) (a : ℕ) : ℝ[X] :=
  ∏ i ∈ range a, (X^2 + C (c i))^r

private theorem productPoly_eval (r : ℕ) (c : ℕ → ℝ) (a : ℕ) (y : ℝ) :
    (productPoly r c a).eval y = products r c a (y^2) := by
  simp [productPoly,products,eval_prod]

private theorem poly_integrable (P : ℝ[X]) :
    IntegrableOn (fun y ↦ P.eval y * Real.exp (-(π*y))) (Set.Ioi 0) := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    simp_rw [eval_add,add_mul]
    exact hP.add hQ
  | monomial n a =>
    have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := (n:ℝ)) (b := π)
      (by linarith [Nat.cast_nonneg (α := ℝ) n]) zero_lt_one Real.pi_pos
    simpa [IntegrableOn, eval_monomial, Real.rpow_natCast, mul_assoc, neg_mul] using h.const_mul a
private theorem even_estimate {d : ℕ} (hd : 0 < d) (y : ℝ) :
    (Real.cosh (π*y)^d)⁻¹ ≤ 2 * Real.exp (-(π*y)) := by
  have h := Real.cosh_pos (π*y)
  have hl : 1 ≤ Real.cosh (π*y) := by
    nlinarith [Real.cosh_sq_sub_sinh_sq (π*y),sq_nonneg (Real.sinh (π*y))]
  have hp : Real.cosh (π*y) ≤ Real.cosh (π*y)^d := by
    simpa only [pow_one] using pow_le_pow_right₀ hl (show 1 ≤ d from hd)
  rw [Real.exp_neg, ← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (pow_pos h _) (Real.exp_pos _)]
  linarith [Real.cosh_eq (π*y),Real.exp_pos (-(π*y))]

/-- This estimate simultaneously controls the small and large ends of
the odd integral. The factor `y / sinh (π*y)` is bounded by
`(1+2*y)*exp (-(π*y))`. -/
private theorem odd_estimate {r d c : ℕ} (hr : d ≤ r) (hc : c < d) {y : ℝ} (hy : 0 < y) :
    y^r * Real.cosh (π*y)^c / Real.sinh (π*y)^d ≤
      (y^(r-d) * (1 + 2*y)^d) * Real.exp (-(π*y)) := by
  let S := Real.sinh (π*y)
  let B := Real.cosh (π*y)
  let E := Real.exp (π*y)
  have hs : 0 < S := hy.trans_le (le_sinh_pi hy)
  have hb : 0 < B := Real.cosh_pos _
  have he : 1 ≤ E := Real.one_le_exp_iff.mpr (mul_pos Real.pi_pos hy).le
  have hl : B ≤ E := by
    have := Real.cosh_add_sinh (π*y)
    change B + S = E at this
    linarith
  have h1 : E ≤ 1 + 2*S := by
    have : Real.exp (-(π*y)) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_pos Real.pi_pos hy).le)
    unfold E S
    rw [Real.sinh_eq]
    linarith
  have h2 : y * E ≤ (1 + 2*y) * S := by
    have hys : y ≤ S := le_sinh_pi hy
    linarith [mul_le_mul_of_nonneg_left h1 hy.le]
  have h3 : B^c * E ≤ E^d := by
    calc
      _ ≤ E^c * E := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb.le hl _) (by linarith)
      _ = E^(c+1) := (pow_succ E c).symm
      _ ≤ _ := pow_le_pow_right₀ he hc
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (pow_pos hs _) (Real.exp_pos _)]
  calc
    _ = y^r * (B^c * E) := mul_assoc ..
    _ ≤ y^r * E^d := mul_le_mul_of_nonneg_left h3 (pow_nonneg hy.le _)
    _ = y^(r-d) * (y * E)^d := by
      rw [mul_pow, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hr]
    _ ≤ y^(r-d) * ((1 + 2*y) * S)^d :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_pos hy (Real.exp_pos _)).le h2 _) (pow_nonneg hy.le _)
    _ = _ := by rw [mul_pow,← mul_assoc]

private theorem products_pos {c : ℕ → ℝ} (hc : ∀ i, 0 ≤ c i)
    (r a : ℕ) {y : ℝ} (hy : 0 < y) : 0 < products r c a (y^2) :=
  prod_pos fun i _ ↦ pow_pos (add_pos_of_pos_of_nonneg (pow_pos hy _) (hc i)) _

private theorem products_measurable (r : ℕ) (c : ℕ → ℝ) (a : ℕ) :
    Measurable (fun y ↦ products r c a (y^2)) := by
  simp_rw [← productPoly_eval]
  exact (productPoly r c a).continuous.measurable

private theorem cosh_measurable : Measurable (fun y : ℝ ↦ Real.cosh (π*y)) :=
  (Real.continuous_cosh.comp (continuous_const.mul continuous_id)).measurable

private theorem sinh_measurable : Measurable (fun y : ℝ ↦ Real.sinh (π*y)) :=
  (Real.continuous_sinh.comp (continuous_const.mul continuous_id)).measurable

/-- The even integrand is dominated by a polynomial times `exp (-(π*y))`. -/
theorem integrable_even {c : ℕ → ℝ} (hc : ∀ i, 0 ≤ c i)
    {δ : ℕ} (hδ : 0 < δ) (r a k : ℕ) :
    IntegrableOn (fun y ↦ products r c a (y^2) * evenWeight δ y * evenNode y ^ k) (Set.Ioi 0) := by
  refine Integrable.mono' (poly_integrable (productPoly r c a * C 2)) ?_ ?_
  · exact (((products_measurable _ _ _).mul (cosh_measurable.pow_const δ).inv).mul
      ((cosh_measurable.pow_const 2).inv.pow_const k)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hp := products_pos hc r a (show 0 < y from hy)
    have hb := Real.cosh_pos (π*y)
    have h := even_estimate (show 0 < δ + 2*k by omega) y
    simp only [evenWeight,evenNode,Real.norm_eq_abs,eval_mul,eval_C,productPoly_eval]
    rw [abs_of_pos (mul_pos (mul_pos hp (inv_pos.mpr (pow_pos hb _)))
          (pow_pos (inv_pos.mpr (pow_pos hb _)) _)),
        mul_assoc, inv_pow, ← pow_mul, ← mul_inv, ← pow_add, mul_assoc]
    exact mul_le_mul_of_nonneg_left h hp.le

/-- At the endpoint `δ + 2*k = r` the factor `y^r` still cancels the
singularity of the odd branch. -/
theorem integrable_odd {b : ℕ → ℝ} (hb : ∀ i, 0 ≤ b i)
    {r δ c k : ℕ} (hc : c < δ) (hk : δ + 2*k ≤ r) (a : ℕ) :
    IntegrableOn (fun y ↦ products r b a (y^2) * oddWeight r δ c y * oddNode y ^ k)
      (Set.Ioi 0) := by
  let d := δ + 2*k
  let p := productPoly r b a * (X^(r-d) * (1+C 2*X)^d)
  refine Integrable.mono' (poly_integrable p) ?_ ?_
  · exact (((products_measurable _ _ _).mul
      (((measurable_id.pow_const r).mul (cosh_measurable.pow_const c)).div
      (sinh_measurable.pow_const δ))).mul
      ((sinh_measurable.pow_const 2).inv.neg.pow_const k)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hy' : 0 < y := hy
    have hp := products_pos hb r a hy'
    have hs := hy'.trans_le (le_sinh_pi hy')
    have hw : 0 < oddWeight r δ c y :=
      div_pos (mul_pos (pow_pos hy' _) (pow_pos (Real.cosh_pos _) _)) (pow_pos hs _)
    simp only [p,eval_mul,eval_pow,eval_add,eval_C,eval_X,eval_one,productPoly_eval]
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (mul_pos hp hw),oddNode,
        abs_pow,abs_neg,abs_of_pos (inv_pos.mpr (pow_pos hs _)),mul_assoc,
        oddWeight, inv_pow, ← pow_mul, div_eq_mul_inv,
        mul_assoc (y^r * _), ← mul_inv, ← pow_add, ← div_eq_mul_inv,
        mul_assoc (products ..) (y^(r-d) * _)]
    exact mul_le_mul_of_nonneg_left (odd_estimate hk (by omega) hy') hp.le
/-- A mixed moment matrix for arbitrary sequences of nonnegative shifts.
The rows may start at arbitrary lengths and need not be consecutive. -/
theorem hyperbolic_moment_det_ne_zero {m n r δ c : ℕ} {a : Fin m → ℕ} {b : Fin n → ℕ}
    (ha : StrictMono a) (hb : StrictMono b) {d e : ℕ → ℝ} (hd : ∀ i, 0 ≤ d i)
    (he : ∀ i, 0 ≤ e i) (hr : 0 < r) (hc : c < δ)
    (hk : ∀ k : ℕ, k < m+n → δ + 2*k ≤ r) :
    (momentMatrix (fun i y ↦ products r d (a i) (y^2) * evenWeight δ y)
      (fun j y ↦ products r e (b j) (y^2) * oddWeight r δ c y) evenNode oddNode).det ≠ 0 := by
  refine momentMatrix_det_ne_zero ?_ ?_ hyperbolicBranches ?_ ?_
  · exact strictSystem_products hr hd ha
      (fun y _ ↦ inv_pos.mpr (pow_pos (Real.cosh_pos _) _))
  · exact strictSystem_products hr he hb (fun y hy ↦
      div_pos (mul_pos (pow_pos hy _) (pow_pos (Real.cosh_pos _) _))
        (pow_pos (hy.trans_le (le_sinh_pi hy)) _))
  · exact fun i k _ ↦ integrable_even hd (by omega) _ _ _
  · exact fun j k h ↦ integrable_odd he hc (hk k h) _

/-- The determinant in the real integral table of Proposition A.4. The
indices list the values of `a` appearing in rows `2*a` and `2*a+1`.
The hypothesis on the largest pole order includes the equality case. -/
theorem appendix_moment_det_ne_zero {m n r δ c : ℕ} {a : Fin m → ℕ} {b : Fin n → ℕ}
    (ha : StrictMono a) (hb : StrictMono b) (hc : c < δ) (hk : δ + 2*(m+n-1) ≤ r) :
    (momentMatrix
      (fun i y ↦ (∏ k ∈ range (a i), (y^2 + ((k:ℝ)+1/2)^2)^r) * evenWeight δ y)
      (fun j y ↦ (∏ k ∈ range (b j), (y^2 + ((k:ℝ)+1)^2)^r) * oddWeight r δ c y)
      evenNode oddNode).det ≠ 0 :=
  hyperbolic_moment_det_ne_zero ha hb
    (d := fun k ↦ ((k:ℝ)+1/2)^2) (e := fun k ↦ ((k:ℝ)+1)^2)
    (fun _ ↦ sq_nonneg _) (fun _ ↦ sq_nonneg _) (by omega) hc (fun _ _ ↦ by omega)

end
end BinomialPowerSums.MixedMoments
