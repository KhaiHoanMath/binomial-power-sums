import BinomialPowerSums.PrimeJetCriterion
import BinomialPowerSums.CompanionJetsRepresentatives
import BinomialPowerSums.AlternatingDenominators
import Mathlib.Data.Prod.Lex

/-! # Prime windows for the rational representatives in §1

An arbitrary finite prefix does not affect the argument. On the tail
we allow any rational linear combination of companions with a specified
highest nonzero index. The existing exact valuation results then give a
strict jump at a prime or at the half-prime index. Every fixed derivative
of a lower companion satisfies the smaller window bound.
-/

namespace BinomialPowerSums.PrimeJet

open PowerSeries Filter Finset CompanionJets Companions
open scoped PowerSeries
noncomputable section

/-- Scale of the index in the denominator bound. -/
def scale : Label → ℕ
  | .ordinary _ => 1
  | .alternating _ => 2

/-- Index of the first exceptional coefficient at a sufficiently large prime. -/
def front : Label → ℕ → ℕ
  | .ordinary _ => fun p ↦ p
  | .alternating _ => fun p ↦ (p+1)/2

theorem tendsto_front (f : Label) : Tendsto (front f) atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [eventually_ge_atTop (2*b)] with p hp
  cases f <;> simp only [front] <;> omega

/-- Positive ordinary companions precede positive alternating companions.
Within a family the highest nonzero companion index determines the order. -/
def stage (f : Label) (j : ℕ) : ℕ ×ₗ ℕ := toLex (scale f, j)

def combination : Label → ℕ → (ℕ → ℚ) → ℕ → ℚ
  | .ordinary s, j, c, n => ∑ i ∈ range (j+1), c i * ordinaryCompanion (s+3) i n
  | .alternating s, j, c, n => ∑ i ∈ range (j+1), c i * alternatingCompanion (s+3) i n

/-- The row of a change of basis may have any finite prefix. -/
def Row (f : Label) (j : Fin f.width) (u : ℕ → ℚ) : Prop :=
  ∃ c : ℕ → ℚ, c j.val ≠ 0 ∧ u =ᶠ[atTop] combination f j.val c

theorem companion_row (f : Label) (j : Fin f.width) : Row f j (f.companion j) := by
  refine ⟨(fun i ↦ if i = j.val then 1 else 0), by simp, Eventually.of_forall ?_⟩
  intro n
  cases f <;> simp [Label.companion, combination]

def Profile (f : Label) (j d : ℕ) (x : ℚ⟦X⟧) : Prop :=
  ∀ᶠ p : ℕ in atTop, p.Prime → ∀ n,
    denExponent p (coeff n x) ≤ 2*j*p.log (scale f * (n+d))

theorem combination_profile (f : Label) (j : ℕ) (c : ℕ → ℚ) :
    Profile f j 0 (mk (combination f j c)) := by
  cases f with
  | ordinary s =>
    obtain ⟨B, hB⟩ := combo_exponent_upper (s+3) j c
    filter_upwards [eventually_gt_atTop B] with p hp pp n
    simpa [combination, scale] using hB p hp pp n
  | alternating s =>
    obtain ⟨B, hB, h⟩ := alternating_combination_clearing (s+3) j c
    filter_upwards [eventually_gt_atTop B] with p hp pp n
    have hn : ¬p ∣ B := fun hd ↦ hp.not_ge (Nat.le_of_dvd hB hd)
    have hl := Nat.lcmUpto_ne_zero (2*n)
    have he := ord_mono (Rat.den_nz _) (mul_ne_zero hB.ne' (pow_ne_zero _ hl)) (h n) p
    simpa [combination, scale, denExponent, Nat.factorization_mul hB.ne' (pow_ne_zero _ hl),
      Nat.factorization_eq_zero_of_not_dvd hn, Nat.factorization_pow,
      Nat.factorization_lcmUpto _ pp] using he

variable {f g : Label} {j : Fin f.width} {u : ℕ → ℚ}

theorem Row.profile (h : Row f j u) : Profile f j.val 0 (mk u) := by
  obtain ⟨c, _, hc⟩ := h
  obtain ⟨N, hN⟩ := eventually_atTop.mp hc
  have hsmall : ∀ᶠ p : ℕ in atTop, ∀ n ∈ range N, (u n).den < p :=
    (eventually_all_finset _).mpr fun i _ ↦ eventually_gt_atTop _
  filter_upwards [hsmall, combination_profile f j.val c] with p hp hb pp n
  rw [coeff_mk]
  by_cases hn : n < N
  · rw [den_zero_of_lt (hp n (mem_range.mpr hn))]
    exact Nat.zero_le _
  · rw [hN n (le_of_not_gt hn)]
    simpa only [coeff_mk] using hb pp n

theorem Profile.derivative {i d : ℕ} {x : ℚ⟦X⟧} (h : Profile f i d x) :
    Profile f i (d+1) (PowerSeries.derivative ℚ x) := by
  filter_upwards [h] with p hp pp n
  rw [coeff_derivative]
  refine (den_mul _ _ _).trans ?_
  have h0 : denExponent p ((n:ℚ)+1) = 0 := by
    rw [← Nat.cast_succ]
    simp [denExponent]
  rw [h0, add_zero, show n+(d+1) = n+1+d by omega]
  exact hp pp (n+1)

theorem Row.profile_derivatives (h : Row f j u) (d : ℕ) :
    Profile f j.val d ((PowerSeries.derivative ℚ)^[d] (mk u)) := by
  induction d with
  | zero => exact h.profile
  | succ d ih =>
    rw [Function.iterate_succ_apply']
    exact ih.derivative

private theorem combination_peak (f : Label) (j : Fin f.width) (c : ℕ → ℚ)
    (hc : c j.val ≠ 0) :
    ∀ᶠ p : ℕ in atTop, p.Prime →
      2*j.val-1 ≤ denExponent p (combination f j.val c (front f p)) := by
  cases f with
  | ordinary s =>
    obtain ⟨K, hK⟩ := ordinary_combination_primePower_exponent (s+3) j.val (by omega) c hc
    filter_upwards [eventually_gt_atTop K] with p hp pp
    have h := hK p hp pp 1 (by decide)
    rw [pow_one, mul_one] at h
    exact (Nat.sub_le _ _).trans_eq h.symm
  | alternating s =>
    have hj : j.val < (s+3)/2 := j.isLt
    obtain ⟨K,hK⟩ := alternating_combination_prime_windows (s+2) j.val (by omega) c hc
    filter_upwards [eventually_gt_atTop K] with p hp pp
    exact (pp.pow_dvd_iff_le_factorization (Rat.den_nz _)).mp (hK p hp pp).2

theorem Row.jump (h : Row f j u) (hj : 0 < j.val) :
    Jump (front f) (2*(j.val-1)) (mk u) := by
  have hprof := h.profile
  obtain ⟨c, hc, he⟩ := h
  filter_upwards [hprof, combination_peak f j c hc, (tendsto_front f).eventually he]
    with p hu hp heq pp
  constructor
  · intro n hn
    have hsmall : scale f * (n+0) < p := by
      cases f <;> simp only [scale, front, add_zero, one_mul] at * <;> omega
    exact Nat.eq_zero_of_le_zero ((hu pp n).trans_eq (by rw [Nat.log_of_lt hsmall, mul_zero]))
  · rw [coeff_mk, show u (front f p) = _ from heq]
    exact (show 2*(j.val-1) < 2*j.val-1 by omega).trans_le (hp pp)

theorem Profile.mem {i d k : ℕ} {x : ℚ⟦X⟧} (h : Profile f i d x)
    (hlt : i = 0 ∨ stage f i < stage g k) :
    x ∈ rationalRing (front g) (2*(k-1)) := by
  intro e
  filter_upwards [h, eventually_gt_atTop (6*(e+d+1))] with p hp hbig pp _ n hn
  apply (hp pp n).trans
  rcases hlt with rfl | hlt
  · simp
  rw [stage, stage, Prod.Lex.toLex_lt_toLex] at hlt
  by_cases hsmall : scale f * (n+d) < p
  · rw [Nat.log_of_lt hsmall, mul_zero]
    exact Nat.zero_le _
  have hbounds : 2*front g p < 3*n ∧ i < k ∧ scale f * (n+d) ≤ 2*p := by
    cases f <;> cases g <;> simp only [scale, front, one_mul] at hlt hsmall hn ⊢ <;> omega
  have hpow : scale f * (n+d) < p^2 := by
    apply hbounds.2.2.trans_lt
    rw [sq]
    exact Nat.mul_lt_mul_of_pos_right (by omega) pp.pos
  have hlog : p.log (scale f * (n+d)) < 2 :=
    (Nat.log_lt_iff_lt_pow pp.one_lt (by omega : scale f * (n+d) ≠ 0)).mpr hpow
  rw [allowance, if_neg hbounds.1.not_ge]
  exact (Nat.mul_le_mul_left _ (show p.log (scale f * (n+d)) ≤ 1 by omega)).trans
    (by rw [mul_one]; omega)

end
end BinomialPowerSums.PrimeJet
