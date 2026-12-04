import BinomialPowerSums.TorusSymbol
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! # The Hessian at a diagonal stationary torus point -/

namespace BinomialPowerSums.TorusSymbol

open Finset Complex
open scoped BigOperators

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Rotate the `i`-th coordinate through a real angle. -/
def rotate (z : ι → ℂ) (i : ι) (θ : ℝ) : ι → ℂ :=
  Function.update z i (z i * exp (θ * I))

def angularGradient (s : ℂ) (z : ι → ℂ) (i : ι) : ℂ :=
  deriv (fun θ : ℝ ↦ symbol s (rotate z i θ)) 0

def angularHessian (s : ℂ) (z : ι → ℂ) (i j : ι) : ℂ :=
  deriv (fun θ : ℝ ↦ angularGradient s (rotate z j θ) i) 0

private def exponential (u : ℂ) : ℂ := exp (u*I)

private def tuple (w : ℂ) (j : ι) (u : ℂ) (l : ι) : ℂ :=
  w * (if l = j then exponential u else 1)

omit [Fintype ι] in
private theorem tuple_zero (w : ℂ) (j l : ι) : tuple w j 0 l = w := by
  simp [tuple, exponential]

omit [Fintype ι] in
private theorem tuple_ne {w : ℂ} (hw : w ≠ 0) (j l : ι) (u : ℂ) : tuple w j u l ≠ 0 := by
  by_cases h : l=j <;> simp [tuple, h, exponential, hw, exp_ne_zero]

private theorem tuple_prod (w : ℂ) (j : ι) (u : ℂ) :
    (∏ l, tuple w j u l) = w^(Fintype.card ι) * exponential u := by
  unfold tuple
  rw [prod_mul_distrib]
  simp

omit [Fintype ι] in
private theorem tuple_diff (w : ℂ) (j l : ι) :
    Differentiable ℂ (fun u ↦ tuple w j u l) := by
  by_cases h : l=j <;> simp only [tuple, h, if_true, if_false, exponential] <;> fun_prop

/-- The angular Hessian of the signed Laurent symbol at a diagonal critical
point is a scalar multiple of the identity plus the all-ones matrix. -/
theorem hasDerivAt_angularGradient_diagonal {s w : ℂ} (hw : w ≠ 0)
    (hs : w^(Fintype.card ι + 1) = s) (i j : ι) :
    HasDerivAt (fun θ : ℝ ↦ angularGradient s (rotate (fun _ : ι ↦ w) j θ) i)
      (-w * (1+w)^(Fintype.card ι - 1) * (if i = j then 2 else 1)) 0 := by
  let k : ℕ := if i=j then 2 else 1
  let A (u : ℂ) := (∏ l ∈ univ.erase i, (1+tuple w j u l)) * (tuple w j u i * I)
  let B (u : ℂ) := 1 - (exponential u ^ k)⁻¹
  have hrot (θ : ℝ) : rotate (fun _ : ι ↦ w) j θ = tuple w j (θ : ℂ) := by
    funext l
    by_cases h : l = j <;> simp [rotate, tuple, exponential, h, Function.update_of_ne]
  have hden (u : ℂ) : tuple w j u i * (∏ l, tuple w j u l) = s * exponential u^k := by
    rw [tuple_prod, ← hs, pow_succ]
    by_cases h : i=j <;> simp [tuple, k, h] <;> ring
  have hs0 : s ≠ 0 := hs ▸ pow_ne_zero _ hw
  have hgrad (θ : ℝ) : angularGradient s (rotate (fun _ : ι ↦ w) j θ) i = A θ * B θ := by
    rw [hrot]
    change deriv (fun θ' : ℝ ↦ symbol s (Function.update (tuple w j (θ : ℂ)) i _)) 0 = _
    rw [angular_deriv s _ (fun l ↦ tuple_ne hw j l _), hden]
    have hE : exponential (θ : ℂ)^k ≠ 0 := pow_ne_zero _ (exp_ne_zero _)
    dsimp [A, B]
    field_simp
  have hdA : DifferentiableAt ℂ A 0 := by
    dsimp [A]
    apply DifferentiableAt.mul
    · apply DifferentiableAt.fun_finsetProd
      intro l hl
      exact (differentiableAt_const _).add (tuple_diff w j l).differentiableAt
    · exact (tuple_diff w j i).differentiableAt.mul_const _
  have hdE : HasDerivAt exponential I 0 := by
    change HasDerivAt (fun u : ℂ ↦ exp (u*I)) I 0
    simpa using ((hasDerivAt_id (0 : ℂ)).mul_const I).cexp
  have hdB : HasDerivAt B ((k : ℂ)*I) 0 := by
    have h0 : exponential 0 ^ k ≠ 0 := by simp [exponential]
    simpa [B, exponential] using (hasDerivAt_const (0 : ℂ) (1 : ℂ)).fun_sub ((hdE.pow k).inv h0)
  have hd := (hdA.hasDerivAt.fun_mul hdB).comp_ofReal
  simp_rw [hgrad]
  convert hd using 1
  simp [A, B, tuple_zero, exponential, k, Finset.card_erase_of_mem]
  split <;> ring_nf <;> simp [I_sq]

theorem angularHessian_diagonal {s w : ℂ} (hw : w ≠ 0)
    (hs : w^(Fintype.card ι + 1) = s) (i j : ι) :
    angularHessian s (fun _ : ι ↦ w) i j =
      -w * (1+w)^(Fintype.card ι - 1) * (if i = j then 2 else 1) :=
  (hasDerivAt_angularGradient_diagonal hw hs i j).deriv

/-- On the unit torus the scalar in the logarithmically normalized Hessian is
real and strictly negative. -/
theorem normalized_angularHessian {s w : ℂ} (hn : ‖w‖ = 1) (ha : 1+w ≠ 0)
    (hs : w^(Fintype.card ι + 1) = s) (i j : ι) :
    angularHessian s (fun _ : ι ↦ w) i j / symbol s (fun _ : ι ↦ w) =
      (((-1 / ‖1+w‖^2) * (if i=j then 2 else 1) : ℝ) : ℂ) := by
  have hw : w ≠ 0 := by intro h; simp [h] at hn
  have hc : w * (starRingEnd ℂ) w = 1 := by
    rw [Complex.mul_conj', hn]
    norm_num
  have hsquare : (1+w)^2 = w * (‖1+w‖ : ℂ)^2 := by
    rw [← Complex.mul_conj']
    simp only [map_add, map_one]
    linear_combination -(1+w)*hc
  have hcard : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i⟩
  have hp : (1+w)^(Fintype.card ι+1) = (1+w)^(Fintype.card ι-1) * (1+w)^2 := by
    rw [← pow_add, show Fintype.card ι - 1 + 2 = Fintype.card ι + 1 by omega]
  rw [angularHessian_diagonal hw hs, symbol_diagonal s w hw hs, hp, hsquare]
  have H : (‖1+w‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr ha
  split <;> push_cast <;> field_simp

private theorem quadratic_sum (v : ι → ℝ) :
    ∑ i, ∑ j, ((if i=j then (2 : ℝ) else 1) * v i * v j) =
      (∑ i, v i^2) + (∑ i, v i)^2 := by
  have h (i j : ι) : (if i=j then (2 : ℝ) else 1) * v i * v j =
      (if j=i then v i^2 else 0) + v i*v j := by
    by_cases hij : i=j
    · subst j; simp; ring
    · simp [hij, Ne.symm hij]
  simp_rw [h]
  simp [sum_add_distrib, ← mul_sum, ← sum_mul, pow_two]

/-- The real quadratic form of the logarithmically normalized angular Hessian
is strictly negative in every nonzero real direction. -/
theorem normalized_hessian_negative {s w : ℂ} (hn : ‖w‖ = 1) (ha : 1+w ≠ 0)
    (hs : w^(Fintype.card ι + 1) = s) (v : ι → ℝ) (hv : v ≠ 0) :
    ∑ i, ∑ j, (angularHessian s (fun _ : ι ↦ w) i j / symbol s (fun _ : ι ↦ w)).re *
      v i * v j < 0 := by
  simp_rw [normalized_angularHessian hn ha hs, ofReal_re]
  have h (i j : ι) : -1 / ‖1+w‖^2 * (if i=j then 2 else 1) * v i * v j =
      (-1 / ‖1+w‖^2) * ((if i=j then 2 else 1) * v i * v j) := by ring
  simp_rw [h, ← mul_sum, quadratic_sum]
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra! H
    exact hv (funext H)
  have hpos : 0 < ∑ i, v i^2 :=
    sum_pos' (fun i _ ↦ sq_nonneg (v i)) ⟨i, mem_univ i, sq_pos_of_ne_zero hi⟩
  exact mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos (by norm_num) (sq_pos_of_ne_zero
    (norm_ne_zero_iff.mpr ha))) (add_pos_of_pos_of_nonneg hpos (sq_nonneg _))

end
end BinomialPowerSums.TorusSymbol
