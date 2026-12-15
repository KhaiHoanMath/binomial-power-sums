import BinomialPowerSums.SignedFreedomBounds
import BinomialPowerSums.SignedFreedomAnalyticIntegral

/-!
# Separation of a square-root moment from the ordinary moments

For a continuous nonnegative kernel ranging through the interval below
its maximum `α`, denote its moment series by `M` and the one weighted by
the square root of the kernel by `H`. If `A` and `B` converge absolutely
at `1/R`, with `0 < R < α` and `A(0) ≠ 0`, then `AH + BM` cannot do so.
The proof applies the endpoint sign lemma to the limiting integrand and
bounds the tails uniformly before integration.
-/

namespace BinomialPowerSums.SignedFreedom

open Finset PowerSeries MeasureTheory
open scoped PowerSeries
noncomputable section

variable {d : ℕ} {S : Set (Fin d → ℝ)} {f : (Fin d → ℝ) → ℝ}
  {R α : ℝ} {A B : ℝ⟦X⟧}

/-- The measure is Lebesgue measure on the compact parameter set. -/
def moment (S : Set (Fin d → ℝ)) (f : (Fin d → ℝ) → ℝ) (w : ℝ → ℝ) : ℝ⟦X⟧ :=
  mk fun n => ∫ x in S, w (f x) * (f x)^n

theorem moment_converges (hS : IsCompact S) {w : ℝ → ℝ} {L : ℝ}
    (hw : ∀ x, |w (f x)| ≤ L) (hf : ∀ x, 0 ≤ f x) (hb : ∀ x, f x ≤ α)
    (hα : 0 ≤ α) (hR : α < R) :
    Converges R (moment S f w) := by
  let : IsFiniteMeasure (volume.restrict S) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact hS.measure_lt_top⟩
  apply Converges.of_geometric (L := L * volume.real S) hα hR
  intro n
  have hh (x : Fin d → ℝ) : ‖w (f x) * (f x)^n‖ ≤ L * α^n := by
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (pow_nonneg (hf x) _)]
    exact mul_le_mul (hw x) (pow_le_pow_left₀ (hf x) (hb x) n) (pow_nonneg (hf x) _)
      ((abs_nonneg _).trans (hw x))
  rw [moment,coeff_mk,← Real.norm_eq_abs,mul_right_comm]
  simpa only [measureReal_restrict_apply_univ] using
    norm_integral_le_of_norm_le_const (μ := volume.restrict S) (Filter.Eventually.of_forall hh)

private theorem coeff_mul_moment (hS : IsCompact S) (hf : Continuous f)
    {w : ℝ → ℝ} (hw : Continuous w) (A : ℝ⟦X⟧) (n : ℕ) :
    coeff n (A * moment S f w) = ∫ x in S, w (f x) * trunc A n (f x) := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => coeff i A * coeff j (moment S f w))]
  simp only [moment,coeff_mk,trunc,mul_sum]
  rw [integral_finsetSum]
  · apply sum_congr rfl
    intro i _
    rw [←integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    ring
  intro i _
  have hc : Continuous fun x => w (f x) * (coeff i A * f x ^ (n-i)) := by fun_prop
  exact hc.continuousOn.integrableOn_compact hS

private theorem combine_bound {z M ε a b u v : ℝ} (he : |ε| = 1) (ht : |z| ≤ M)
    (ha : |a| ≤ u) (hb : |b| ≤ v) :
    ε * (z * a + b) ≤ M * u + v := by
  apply (le_abs_self _).trans
  rw [abs_mul,he,one_mul]
  apply (abs_add_le _ _).trans
  rw [abs_mul]
  exact add_le_add (mul_le_mul ht ha (abs_nonneg _) ((abs_nonneg _).trans ht)) hb


/-- Noncancellation for any continuous weight whose infinite series
combination has strict constant sign just below the endpoint. -/
theorem weighted_moment_obstruction {w : ℝ → ℝ} (hw : Continuous w)
    (hS : IsCompact S) (hf : Continuous f)
    (hlo : ∀ x, 0 ≤ f x) (hhi : ∀ x, f x ≤ α)
    (hpt : ∀ t : ℝ, 0 < t → t < α → ∃ x ∈ interior S, f x = t)
    (hR : 0 < R) (hRα : R < α)
    (ha : Converges R A) (hb : Converges R B)
    (hsign : ∃ c : ℝ, R < c ∧ c < α ∧ ∃ ε : ℝ, |ε| = 1 ∧ ∀ t : ℝ, c < t → t < α →
      0 < ε * (w t * value A t + value B t)) :
    ¬ Converges R (A * moment S f w + B * moment S f (fun _ => 1)) := by
  intro h
  obtain ⟨c,hc,hcα,ε,he,hp⟩ := hsign
  obtain ⟨x,_,hx⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr (hR.trans hRα).le) hw.abs.continuousOn
  have hbound (t : ℝ) (ht : 0 ≤ t) (htα : t ≤ α) : |w t| ≤ |w x| := hx ⟨ht,htα⟩
  have hc0 := hR.trans hc
  let g (t : ℝ) := ε * (w t * value A t + value B t)
  have hg : ContinuousOn g (Set.Ioi c) := by
    apply ContinuousOn.mono (continuousOn_const.mul ((hw.continuousOn.mul
      (continuous_sum hR (fun n => coeff n A) ha)).add (continuous_sum hR (fun n => coeff n B) hb)))
    exact fun _ ht => hc.trans ht
  let p (n : ℕ) (t : ℝ) := ε * (w t * trunc A n t + trunc B n t)
  have hcont (n : ℕ) : Continuous (p n) := by unfold p trunc; fun_prop
  let L := |w x| * mass R A + mass R B
  have hL : 0 ≤ L := add_nonneg (mul_nonneg (abs_nonneg _) (mass_nonneg hR A))
    (mass_nonneg hR B)
  have hmain (n : ℕ) (t : ℝ) (ht : c < t) (htα : t ≤ α) :
      g t * t^n ≤ p n t + L*c^n := by
    have he' := combine_bound he (hbound _ (hc0.trans ht).le htα) (ha.trunc_error hR (hc.trans ht) n)
      (hb.trunc_error hR (hc.trans ht) n)
    rw [←mul_assoc,←add_mul] at he'
    have hbound := he'.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hR.le hc.le n) hL)
    unfold g p
    linarith only [hbound]
  let W := A * moment S f w + B * moment S f (fun _ => 1)
  refine integral_obstruction hS f hf hc0 hcα (fun t ht => hpt t (hc0.trans ht))
    g hg hp p hcont (L := L) (M := mass R W) ?_ (fun n t ht htα => hmain n t ht htα.le) ?_
  · intro n x _
    rcases le_or_gt (f x) c with hxc | hxc
    · have hneg : |-ε| = 1 := by rw [abs_neg,he]
      have he' := combine_bound hneg (hbound _ (hlo x) (hhi x)) (ha.trunc_le hR hc.le (hlo x) hxc n)
        (hb.trunc_le hR hc.le (hlo x) hxc n)
      rw [←mul_assoc,←add_mul,neg_mul] at he'
      rw [add_comm]
      exact neg_le_iff_add_nonneg.mp he'
    · have hpos : 0 ≤ g (f x) := by
        rcases (hhi x).eq_or_lt with heq|hlt
        · rw [heq]
          exact endpoint_nonneg hcα g hg hp
        · exact (hp _ hxc hlt).le
      exact (mul_nonneg hpos (pow_nonneg (hlo x) n)).trans (hmain n (f x) hxc (hhi x))
  intro n
  have heq : (∫ x in S, p n (f x)) = ε * coeff n W := by
    have h1 : Continuous fun x => w (f x) * trunc A n (f x) := by unfold trunc; fun_prop
    have h2 : Continuous fun x => trunc B n (f x) := by unfold trunc; fun_prop
    unfold W
    rw [map_add,coeff_mul_moment hS hf hw,
      coeff_mul_moment hS hf continuous_const]
    simp only [p,one_mul,integral_const_mul,integral_add
      (h1.continuousOn.integrableOn_compact hS) (h2.continuousOn.integrableOn_compact hS)]
  rw [heq]
  apply (le_abs_self _).trans
  rw [abs_mul,he,one_mul]
  exact (h.bound hR n).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hR.le hc.le n) (mass_nonneg hR W))

/-- Noncancellation at a continuous upper endpoint. -/
theorem moment_obstruction (hS : IsCompact S) (hf : Continuous f)
    (hlo : ∀ x, 0 ≤ f x) (hhi : ∀ x, f x ≤ α)
    (hpt : ∀ t : ℝ, 0 < t → t < α → ∃ x ∈ interior S, f x = t)
    (hR : 0 < R) (hRα : R < α)
    (ha : Converges R A) (hb : Converges R B) (ha0 : coeff 0 A ≠ 0) :
    ¬ Converges R (A * moment S f Real.sqrt + B * moment S f (fun _ => 1)) := by
  exact weighted_moment_obstruction Real.continuous_sqrt hS hf hlo hhi hpt hR hRα ha hb
    (endpoint_sign hR hRα (fun n => coeff n A) (fun n => coeff n B) ha hb ha0)

end
end BinomialPowerSums.SignedFreedom
