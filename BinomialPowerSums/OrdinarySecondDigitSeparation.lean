import BinomialPowerSums.OrdinarySecondDigitTangent
import BinomialPowerSums.OrdinarySecondDigitHarmonic

/-!
# Separating the tangent of each ordinary exponent

At the first nonzero high index of a vector of tangents, no lower block
can carry into it. The entire low-digit dependence is then the linear
combination of the normalized harmonic rows with those high coefficients.
Independence of these rows forces each high coefficient to vanish.
-/

namespace BinomialPowerSums.Coincident.DigitTangent

open PowerSeries Finset Filter HarmonicDigits ArithmeticTransfer
open scoped PowerSeries
noncomputable section

variable {ι : Type*} [Fintype ι]

def action (e : ι → ℕ) (p : ℕ) (hp : p ≠ 0) (t : ι → ℚ⟦X⟧) : ℚ⟦X⟧ :=
  ∑ i, multiplier (e i) p hp * expand p hp (t i)

/-- A common weight and a separate tangent for each exponent in the finite list. -/
def Law (e : ι → ℕ) (d : ℕ) (f : ℚ⟦X⟧) (t : ι → ℚ⟦X⟧) : Prop :=
  ∀ᶠ p : ℕ in atTop, ∀ hp : p.Prime,
    Approx p (C ((p:ℚ)^d)*f) (expand p hp.ne_zero f) (action e p hp.ne_zero t)

theorem first_block {p a b : ℕ} (hp : p.Prime) (hb : b < p) (f g : ℚ⟦X⟧)
    (hz : ∀ n < a, coeff n g = 0) :
    coeff (p*a+b) (f * expand p hp.ne_zero g) = coeff b f * coeff a g := by
  rw [coeff_mul, Finset.sum_eq_single_of_mem (b,p*a)
    (HasAntidiagonal.mem_antidiagonal.mpr (by simp [add_comm]))]
  · simp only [coeff_expand_mul]
  rintro ⟨i,j⟩ hij hne
  have he : i+j = p*a+b := HasAntidiagonal.mem_antidiagonal.mp hij
  by_cases hd : p ∣ j
  · obtain ⟨k,rfl⟩ := hd
    have hk : k < a := by
      by_contra! h
      rcases h.eq_or_lt with rfl | hlt
      · exact hne (Prod.ext (by dsimp; omega) rfl)
      · have h' := Nat.mul_le_mul_left p hlt
        rw [Nat.mul_succ] at h'
        omega
    rw [coeff_expand_mul, hz _ hk, mul_zero]
  · rw [coeff_expand_of_not_dvd _ _ _ hd, mul_zero]

variable {e : ι → ℕ} {t u : ι → ℚ⟦X⟧} {d k : ℕ} {f g : ℚ⟦X⟧}

theorem action_first {p a b : ℕ} (hp : p.Prime) (hb : b < p)
    (hz : ∀ i n, n < a → coeff n (t i) = 0) :
    coeff (p*a+b) (action e p hp.ne_zero t) =
      coeff b (∑ i, (coeff a (t i)) • normalized (e i)) := by
  rw [action,map_sum,map_sum]
  apply sum_congr rfl
  intro i _
  rw [first_block hp hb _ _ (hz i),coeff_multiplier _ _ _ hb,coeff_smul,smul_eq_mul,mul_comm]

/-- The tangent coordinates of an identically zero expression vanish
individually. In particular there is no cancellation between distinct
ordinary exponents. -/
theorem Law.zero_tangent (he : Function.Injective e) (hr : ∀ i, 3 ≤ e i)
    (h : Law e d 0 t) : t = 0 := by
  classical
  have hi : LinearIndependent ℚ (fun i ↦ normalized (e i)) := by
    let a : ι → Exponent := fun i ↦ ⟨e i,hr i⟩
    exact normalized_independent.comp a (fun i j h ↦ he (congrArg Subtype.val h))
  have hz (a : ℕ) (i : ι) : coeff a (t i) = 0 := by
    induction a using Nat.strong_induction_on generalizing i with
    | h a ih =>
      have hm : ∑ i, coeff a (t i) • normalized (e i) = 0 := by
        ext b
        rw [map_zero]
        apply Tracks.zero_of_eventually_zero (x := fun _ ↦ 0) _
          (Filter.Eventually.of_forall fun _ _ ↦ rfl)
        filter_upwards [h,eventually_gt_atTop (a+b)] with p hh hbig hp
        have hn : p*a+b < p^2 := by
          have h := OrdinarySquare.digits_le (by omega : a < p) (by omega : b < p)
          have hp2 := pow_pos hp.pos 2
          omega
        have hv := (hh hp).error _ hn
        rw [mul_zero,map_zero,sub_zero,mul_zero,map_sub,map_zero,
          action_first hp (by omega : b < p) (fun j n hlt ↦ ih n hlt j)] at hv
        exact hv
      exact Fintype.linearIndependent_iff.mp hi (fun j ↦ coeff a (t j)) hm i
  funext i
  ext a
  rw [Pi.zero_apply,map_zero,hz]

theorem Law.tracks (h : Law e d f t) (a : ℕ) :
    Tracks (fun p ↦ (p:ℚ)^d * coeff (p*a) f) (coeff a f) := by
  filter_upwards [h,eventually_gt_atTop a] with p hh ha hp
  have hn : p*a < p^2 := by rw [sq]; exact Nat.mul_lt_mul_of_pos_left ha hp.pos
  have hv := (hh hp).first hp _ hn
  rwa [map_sub,coeff_C_mul,coeff_expand_mul] at hv

theorem Law.add (hf : Law e d f t) (hg : Law e d g u) : Law e d (f+g) (t+u) := by
  filter_upwards [hf,hg] with p h₁ h₂ hp
  simpa only [action,map_add,mul_add,Pi.add_apply,sum_add_distrib] using (h₁ hp).add hp (h₂ hp)

theorem Law.mul (hf : Law e d f t) (hg : Law e k g u) :
    Law e (d+k) (f*g) (fun i ↦ t i*g+f*u i) := by
  filter_upwards [hf,hg] with p h₁ h₂ hp
  have hv := (h₁ hp).mul hp (h₂ hp)
  rw [pow_add,map_mul,map_mul,mul_mul_mul_comm (C ((p:ℚ)^d))]
  convert hv using 1
  simp only [action,map_add,map_mul,mul_add,sum_add_distrib,Finset.sum_mul,Finset.mul_sum,
    mul_assoc,mul_left_comm]

theorem Law.constant (q : ℚ) : Law e 0 (C q) 0 := by
  filter_upwards [rational_norm_le_one q] with p hh hp
  simpa only [action,Pi.zero_apply,map_zero,mul_zero,sum_const_zero,pow_zero,map_one,
    one_mul,expand_C] using Approx.exact (Bounded.constant q (hh hp))

theorem Law.one : Law e 0 1 0 := by simpa using Law.constant (e:=e) 1

theorem Law.zero (d : ℕ) : Law e d 0 0 := by
  filter_upwards with p hp
  simpa only [action,Pi.zero_apply,map_zero,mul_zero,sum_const_zero] using Approx.exact (Bounded.zero p)

theorem Law.quotient [DecidableEq ι] (i : ι) (hr : 2 ≤ e i) (d : ℕ) :
    Law e d (DigitTangent.quotient (e i) d)
      (fun j ↦ if j=i then AperyConstants.euler (DigitTangent.quotient (e i) d) else 0) := by
  filter_upwards [eventually_gt_atTop 2] with p ho hp
  rw [action,Finset.sum_eq_single_of_mem i (mem_univ _)]
  · rw [if_pos rfl]
    exact quotient_approx hp ho hr d
  · intro j _ hj
    rw [if_neg hj,map_zero,mul_zero]

end
end BinomialPowerSums.Coincident.DigitTangent
