import BinomialPowerSums.OrdinaryConcentration
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Complex.Basic

/-! # Independence of centered even binomial moments

Summation by parts controls consecutive weighted moments uniformly on odd
rows. On these rows the unnormalized centered coordinate has absolute value
at least one, so lower powers in a finite difference are bounded by its
highest power. Distinct even moments then separate under division by the
first nonvanishing moment.
-/

namespace BinomialPowerSums

open Finset Filter Topology

noncomputable section

/-- The centered coordinate is normalized by the row number. -/
def centeredMoment (r h a : ℕ) : ℝ := ∑ k ∈ range (a+1), (a.choose k : ℝ)^r * ((2*(k:ℝ)-a)/a)^(2*h)

private def rawMoment (r h a : ℕ) : ℝ := ∑ k ∈ range (a+1), (a.choose k : ℝ)^r * (2*(k:ℝ)-a)^(2*h)

private def momentConstant (h : ℕ) : ℝ := (2*h+1) * 2^(2*h)

private theorem pow_difference (x e : ℝ) (hx : 1 ≤ |x|) (he : |e| ≤ 1) (h : ℕ) :
    |(x+e)^(2*h+1) - x^(2*h+1)| ≤ momentConstant h * x^(2*h) := by
  have hd := abs_pow_sub_pow_le (x+e) x (2*h+1)
  have hmax : max |x+e| |x| ≤ 2*|x| := max_le ((abs_add_le ..).trans (by linarith)) (by linarith)
  rw [add_sub_cancel_left, Nat.add_sub_cancel] at hd
  refine hd.trans ?_
  calc
    _ ≤ (1*(2*h+1:ℕ):ℝ) * (2*|x|)^(2*h) := by push_cast; gcongr
    _ = _ := by rw [mul_pow, pow_mul |x|, sq_abs, ← pow_mul]; push_cast; unfold momentConstant; ring

private theorem abs_center_ge {n : ℕ} (ho : Odd n) (k : ℕ) : 1 ≤ |2*(k:ℝ)-n| := by
  obtain ⟨a,rfl⟩ := ho
  rcases le_or_gt k a with hk|hk
  · rw [abs_of_nonpos (by push_cast; linarith [show (k:ℝ) ≤ a by exact_mod_cast hk])]
    push_cast; linarith [show (k:ℝ) ≤ a by exact_mod_cast hk]
  · rw [abs_of_nonneg (by push_cast; linarith [show (a:ℝ)+1 ≤ k by exact_mod_cast hk])]
    push_cast; linarith [show (a:ℝ)+1 ≤ k by exact_mod_cast hk]

private theorem raw_succ_bound (s h n : ℕ) (ho : Odd n) :
    rawMoment (s+1) (h+1) n ≤ (n:ℝ) * momentConstant h * rawMoment (s+1) h n := by
  let w (k : ℕ) : ℝ := (n.choose k:ℝ)^(s+1)
  let t (k : ℕ) : ℝ := 2*k - n
  let A (k : ℕ) := (t k-1)^(2*h+1)*k*w k
  let B (k : ℕ) := (t k+1)^(2*h+1)*((n:ℝ)-k)*w k
  have hsum : (∑ k ∈ range (n+1), (A k - B k)) = ∑ k ∈ range n, (A (k+1)-B k) := by
    simp only [sum_sub_distrib]
    rw [sum_range_succ' A,sum_range_succ B]
    simp [A,B,t]
  have hle : ∑ k ∈ range (n+1), (A k-B k) ≤ 0 := by
    rw [hsum]
    apply sum_nonpos
    intro k hk
    have H := weighted_column_sign n k s (le_of_lt (mem_range.mp hk))
    have hp : 0 ≤ (t k+1)^(2*h) := by rw [pow_mul]; positivity
    have hm := mul_nonpos_of_nonneg_of_nonpos hp H
    have ht : t (k+1)-1 = t k+1 := by dsimp [t]; push_cast; ring
    have hx : 2*(k:ℝ)+1-n = t k+1 := by dsimp [t]; ring
    rw [hx] at hm
    change (_ * ((t k+1) * (((k:ℝ)+1)*w (k+1) - ((n:ℝ)-k)*w k))) ≤ _ at hm
    dsimp only [A,B]
    rw [ht, Nat.cast_succ, pow_succ]
    calc
      _ = (t k+1)^(2*h)*((t k+1)*(((k:ℝ)+1)*w (k+1) - ((n:ℝ)-k)*w k)) := by ring
      _ ≤ _ := hm
  have hpt (k : ℕ) (hk : k ≤ n) :
      w k*(t k)^(2*(h+1)) - ((n:ℝ)*momentConstant h) * (w k*(t k)^(2*h)) ≤ A k-B k := by
    have hplus := (le_abs_self _).trans (pow_difference (t k) 1 (abs_center_ge ho k) (by norm_num) h)
    have hminus := (neg_abs_le _).trans' (neg_le_neg (pow_difference (t k) (-1) (abs_center_ge ho k) (by norm_num) h))
    have hnk : 0 ≤ (n:ℝ)-k := sub_nonneg.mpr (by exact_mod_cast hk)
    have hw : 0 ≤ w k := by dsimp [w]; positivity
    have H1 := mul_le_mul_of_nonneg_right hplus (mul_nonneg hnk hw)
    have H2 := mul_le_mul_of_nonneg_right hminus (mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) hw)
    have hex : w k*(t k)^(2*(h+1)) = (t k)^(2*h+1)*((k:ℝ)-((n:ℝ)-k))*w k := by
      rw [show 2*(h+1) = (2*h+1)+1 by omega, pow_succ]
      dsimp [t]; ring
    rw [hex]
    dsimp only [A,B]
    rw [← sub_eq_add_neg] at H2
    linarith only [H1,H2]
  have H := (sum_le_sum fun k hk ↦ hpt k (mem_range_succ_iff.mp hk)).trans hle
  rw [sum_sub_distrib, ← mul_sum, sub_nonpos] at H
  exact H

private theorem centered_eq (r h n : ℕ) : centeredMoment r h n = rawMoment r h n / (n:ℝ)^(2*h) := by
  simp [centeredMoment, rawMoment, div_pow, mul_div_assoc, sum_div]

/-- On odd rows the ratio of adjacent moments is bounded by a constant divided by the row number. -/
theorem centeredMoment_succ_bound {r : ℕ} (hr : 0 < r) (h n : ℕ) (ho : Odd n) :
    centeredMoment r (h+1) n ≤ ((2*h+1:ℝ)*2^(2*h)/n) * centeredMoment r h n := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  have hn : 0 < (n:ℝ) := by exact_mod_cast ho.pos
  rw [centered_eq, centered_eq, show 2*(h+1)=2*h+2 by omega, pow_add]
  rw [div_le_iff₀ (mul_pos (pow_pos hn _) (pow_pos hn _))]
  calc
    _ ≤ (n:ℝ)*momentConstant h*rawMoment (s+1) h n := raw_succ_bound s h n ho
    _ = _ := by unfold momentConstant; field_simp

private theorem moment_nonneg (r h n : ℕ) : 0 ≤ centeredMoment r h n := by
  unfold centeredMoment
  exact sum_nonneg fun _ _ ↦ mul_nonneg (by positivity) (by rw [pow_mul]; positivity)

private theorem moment_pos (r h n : ℕ) (hn : 0 < n) : 0 < centeredMoment r h n := by
  apply sum_pos'
  · exact fun _ _ ↦ mul_nonneg (by positivity) (by rw [pow_mul]; positivity)
  · refine ⟨0,by simp,?_⟩
    have hne : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    simp [hne]

private theorem moment_antitone (r n : ℕ) (hn : 0 < n) : Antitone (fun h ↦ centeredMoment r h n) := by
  intro i j hij
  apply sum_le_sum
  intro k hk
  have hk' : (k:ℝ) ≤ n := by exact_mod_cast mem_range_succ_iff.mp hk
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have he : |(2*(k:ℝ)-n)/n| ≤ 1 := by
    rw [abs_div, abs_of_pos hn', div_le_one hn', abs_le]
    exact ⟨by linarith [Nat.cast_nonneg (α:=ℝ) k],by linarith⟩
  have hab (b : ℕ) : |(2*(k:ℝ)-n)/n|^(2*b) = ((2*(k:ℝ)-n)/n)^(2*b) := by rw [pow_mul, sq_abs, ← pow_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← hab, ← hab]
  exact pow_le_pow_of_le_one (abs_nonneg _) he (by omega)

/-- Higher even moments vanish relative to every smaller even moment along the odd rows. -/
theorem centeredMoment_ratio {r h j : ℕ} (hr : 0 < r) (hj : h < j) :
    Tendsto (fun a : ℕ ↦ centeredMoment r j (2*a+1) / centeredMoment r h (2*a+1)) atTop (𝓝 0) := by
  have hg : Tendsto (fun a : ℕ ↦ 2*a+1) atTop atTop := tendsto_atTop_mono (fun a ↦ by change a ≤ 2*a+1; omega) tendsto_id
  have H := (tendsto_const_div_atTop_nhds_zero_nat (momentConstant h)).comp hg
  apply squeeze_zero (fun a ↦ div_nonneg (moment_nonneg ..) (moment_nonneg ..)) _ H
  intro a
  rw [div_le_iff₀ (moment_pos _ _ _ (by omega))]
  exact (moment_antitone _ _ (by omega) (show h+1 ≤ j from hj)).trans
    (centeredMoment_succ_bound hr h (2*a+1) ⟨a,rfl⟩)

/-- The centered even moment functions are complex-linearly independent already on positive rows. -/
theorem centeredMoment_independent {r H : ℕ} (hr : 0 < r) (c : Fin H → ℂ)
    (h : ∀ a : ℕ, 0 < a → ∑ i, c i*(centeredMoment r i.val a : ℂ) = 0) : ∀ i, c i = 0 := by
  have aux (k : ℕ) : ∀ hk : k < H, c ⟨k,hk⟩ = 0 := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hk
      let i : Fin H := ⟨k,hk⟩
      let f (j : Fin H) (a : ℕ) : ℂ := c j * ((centeredMoment r j.val (2*a+1) / centeredMoment r k (2*a+1) : ℝ) : ℂ)
      have ht (j : Fin H) : Tendsto (f j) atTop (𝓝 (if j=i then c i else 0)) := by
        rcases lt_trichotomy j.val k with hl | he | hh
        · have hji : j ≠ i := fun hij ↦ (show j.val ≠ k from hl.ne) (congrArg Fin.val hij)
          have hc : c j = 0 := ih j.val hl j.isLt
          simp [f,hc,hji]
        · have he' : j = i := Fin.ext he
          subst j
          rw [if_pos rfl]
          have hx (a : ℕ) : f i a = c i := by simp [f,i,(moment_pos r k (2*a+1) (by omega)).ne']
          exact tendsto_const_nhds.congr (fun a ↦ (hx a).symm)
        · have hji : j ≠ i := fun hij ↦ hh.ne' (congrArg Fin.val hij)
          rw [if_neg hji]
          simpa [f] using (centeredMoment_ratio hr hh).ofReal.const_mul (c j)
      have hu := tendsto_finsetSum univ (fun j _ ↦ ht j)
      have hsum (a : ℕ) : ∑ j, f j a = 0 := by
        simpa [f, Complex.ofReal_div, ← mul_div_assoc, ← Finset.sum_div] using
          congrArg (· / (centeredMoment r k (2*a+1) : ℂ)) (h (2*a+1) (by omega))
      have hc : Tendsto (fun a : ℕ ↦ ∑ j, f j a) atTop (𝓝 (c i)) := by simpa using hu
      exact tendsto_nhds_unique hc (by simpa only [hsum] using (tendsto_const_nhds (x := (0:ℂ)) (f := atTop (α := ℕ))))
  exact fun i ↦ aux i.val i.isLt

end
end BinomialPowerSums
