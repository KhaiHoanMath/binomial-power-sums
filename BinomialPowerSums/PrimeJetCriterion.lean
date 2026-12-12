import BinomialPowerSums.PrimeJetWindows
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors

/-! # A transcendence test at the first exceptional coefficient

A nonzero polynomial relation of least degree is simple in characteristic
zero, even when the coefficients lie in a subring. If the derivative has
order `d`, evaluation on the truncation just before index `m` detects the
omitted coefficient at index `m + d`. A rational-linear projection then
detects its denominator. We can compare with an entire coefficient ring,
including every complex constant and any number of earlier series.
-/

namespace BinomialPowerSums.PrimeJet

open PowerSeries Filter Finset
open scoped PowerSeries
noncomputable section

theorem simple_relation {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [FaithfulSMul R S] [CharZero R] [IsDomain R] {x : S} (h : IsAlgebraic R x) :
    ∃ P : Polynomial R, Polynomial.aeval x P = 0 ∧ Polynomial.aeval x P.derivative ≠ 0 := by
  classical
  have he : ∃ n, ∃ P : Polynomial R,
      P.natDegree = n ∧ P ≠ 0 ∧ Polynomial.aeval x P = 0 := by
    obtain ⟨P, hp, hx⟩ := h
    exact ⟨_, P, rfl, hp, hx⟩
  obtain ⟨P, hp, hne, hx⟩ := Nat.find_spec he
  refine ⟨P, hx, ?_⟩
  have hn : P.natDegree ≠ 0 := by
    intro hz
    have hh := Polynomial.eq_C_of_natDegree_eq_zero hz
    rw [hh, Polynomial.aeval_C] at hx
    have h0 := (FaithfulSMul.algebraMap_injective R S) (hx.trans (map_zero _).symm)
    exact hne (hh.trans (by rw [h0, map_zero]))
  intro hzero
  exact Nat.find_min he ((Polynomial.natDegree_derivative_lt hn).trans_eq hp)
    ⟨_, rfl, Polynomial.derivative_ne_zero.mpr hn, hzero⟩

def cut (m : ℕ) (f : ℚ⟦X⟧) : ℚ⟦X⟧ := PowerSeries.trunc m f

theorem coeff_cut (m n : ℕ) (f : ℚ⟦X⟧) :
    coeff n (cut m f) = if n < m then coeff n f else 0 := by
  rw [cut, Polynomial.coeff_coe, PowerSeries.coeff_trunc]

private theorem eval_cut (P : Polynomial ℂ⟦X⟧) (f : ℚ⟦X⟧) (hf : P.eval (liftQ f) = 0)
    {d m : ℕ} (hd : ∀ i < d, coeff i (P.derivative.eval (liftQ f)) = 0) (hm : d < m) :
    coeff (m+d) (P.eval (liftQ (cut m f))) =
      -(coeff d (P.derivative.eval (liftQ f))) * ((coeff m f : ℚ) : ℂ) := by
  let t := liftQ (cut m f) - liftQ f
  have ht (i : ℕ) (hi : i < m) : coeff i t = 0 := by
    simp [t, coeff_cut, hi]
  have htm : coeff m t = -((coeff m f : ℚ) : ℂ) := by simp [t, coeff_cut]
  obtain ⟨c, hc⟩ := P.exists_mul_sq_add_linear_part_eq_eval_add (liftQ f) t
  rw [show liftQ f + t = liftQ (cut m f) by unfold t; abel, hf, add_zero] at hc
  have hzero : coeff (m+d) (c * t^2) = 0 := by
    have hdiv : (PowerSeries.X : ℂ⟦X⟧)^m ∣ t := X_pow_dvd_iff.mpr ht
    have hdiv' : (PowerSeries.X : ℂ⟦X⟧)^(2*m) ∣ c * t^2 := by
      rw [mul_comm 2 m, pow_mul]
      exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hdiv 2) _
    exact X_pow_dvd_iff.mp hdiv' _ (by omega)
  rw [← hc, map_add, hzero, zero_add, coeff_mul, sum_eq_single_of_mem (d,m)
    (mem_antidiagonal.mpr (Nat.add_comm _ _))]
  · simp [htm]
  · rintro ⟨i,j⟩ hij hne
    have h : i + j = m + d := mem_antidiagonal.mp hij
    by_cases hi : i < d
    · simp [hd _ hi]
    · have hj : j < m := by
        by_contra! hn
        exact hne (Prod.ext (show i = d by omega) (show j = m by omega))
      simp [ht _ hj]

variable {M : ℕ → ℕ} {k : ℕ}

theorem project_eval_mem (P : Polynomial (coefficientRing M k)) (φ : Module.Dual ℚ ℂ)
    (d : ℕ) : ∀ᶠ p : ℕ in atTop, p.Prime → ∀ hd : 3*d < M p, ∀ f ∈ window p (M p) k d hd,
      project φ (Polynomial.aeval (liftQ f) P) ∈ window p (M p) k d hd := by
  let r := range (P.natDegree + 1)
  have hall : ∀ᶠ p : ℕ in atTop, ∀ i ∈ r, p.Prime → ∀ hd : 3*d < M p,
      project φ (P.coeff i).val ∈ window p (M p) k d hd :=
    (eventually_all_finset r).mpr fun i _ ↦ project_mem (P.coeff i).property φ d
  filter_upwards [hall] with p hp hprime hd f hf
  rw [Polynomial.aeval_eq_sum_range, map_sum]
  apply (window p (M p) k d hd).sum_mem
  intro i hi
  change project φ ((P.coeff i).val * liftQ f ^ i) ∈ _
  rw [← map_pow, proj_mul]
  exact (window p (M p) k d hd).mul_mem (hp i hi hprime hd) (pow_mem hf i)

/-- For every sufficiently large prime, the coefficients before `M p`
have no `p` in the denominator, and the coefficient at `M p` has
denominator exponent greater than `k`. -/
def Jump (M : ℕ → ℕ) (k : ℕ) (f : ℚ⟦X⟧) : Prop :=
  ∀ᶠ p : ℕ in atTop, p.Prime →
    (∀ i < M p, denExponent p (coeff i f) = 0) ∧ k < denExponent p (coeff (M p) f)

/-- The coefficients before the first exception may already reach
the allowance. This is useful when a combination cancels its leading
residue but earlier rows have nontrivial denominators. -/
def WeakJump (M : ℕ → ℕ) (k : ℕ) (f : ℚ⟦X⟧) : Prop :=
  ∀ᶠ p : ℕ in atTop, p.Prime →
    (∀ i < M p, denExponent p (coeff i f) ≤ allowance (M p) k i) ∧
      k < denExponent p (coeff (M p) f)

theorem Jump.weak {f : ℚ⟦X⟧} (hf : Jump M k f) : WeakJump M k f := by
  filter_upwards [hf] with p hp pp
  exact ⟨fun i hi => (hp pp).1 i hi ▸ Nat.zero_le _, (hp pp).2⟩

/-- A strict jump implies transcendence over the indicated ring of
formal series. The coordinates of the polynomial can have complex
coefficients, and no bound on its degree is needed. -/
theorem WeakJump.transcendental {f : ℚ⟦X⟧} (hf : WeakJump M k f) (hg : Tendsto M atTop atTop) :
    Transcendental (coefficientRing M k) (liftQ f) := by
  classical
  let A := coefficientRing M k
  let : CharZero A := charZero_of_injective_algebraMap (algebraMap ℂ A).injective
  intro ha
  obtain ⟨Q, hQ, hQ'⟩ := simple_relation ha
  let P := Q.map (algebraMap A ℂ⟦X⟧)
  have hp : P.eval (liftQ f) = 0 := (Polynomial.eval_map_algebraMap _ _).trans hQ
  let u := P.derivative.eval (liftQ f)
  have hu : u ≠ 0 := by
    rw [show u = Polynomial.aeval (liftQ f) Q.derivative by
      unfold u P
      rw [Polynomial.derivative_map,
        Polynomial.eval_map_algebraMap]]
    exact hQ'
  have he : ∃ d : ℕ, coeff d u ≠ 0 := by
    by_contra! hz
    exact hu (by ext i; simp [hz])
  let d := Nat.find he
  have hd : ∀ i < d, coeff i u = 0 := fun i hi ↦ not_not.mp (Nat.find_min he hi)
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_ne_zero ℚ
    (show -(coeff d u) ≠ 0 from neg_ne_zero.mpr (Nat.find_spec he))
  let c := φ (-(coeff d u))
  have hlarge : ∀ᶠ p : ℕ in atTop, ¬p.Prime := by
    filter_upwards [hf, project_eval_mem Q φ d, hg.eventually (eventually_gt_atTop (3*d)),
      eventually_gt_atTop c.den, eventually_gt_atTop c⁻¹.den] with p hbad hbound hpd hc hci hprime
    obtain ⟨hbefore, hjump⟩ := hbad hprime
    have hcut : cut (M p) f ∈ window p (M p) k d hpd := by
      intro i _
      rw [coeff_cut]
      split
      · rename_i hi
        exact hbefore i hi
      · simp [denExponent]
    have heval := hbound hprime hpd _ hcut (M p+d) le_rfl
    rw [coeff_project, ← Polynomial.eval_map_algebraMap, eval_cut P f hp hd (by omega)] at heval
    have hmul : φ (-(coeff d u) * ((coeff (M p) f : ℚ) : ℂ)) = c * coeff (M p) f := by
      simpa [Algebra.smul_def, mul_comm, c] using φ.map_smul (coeff (M p) f) (-(coeff d u))
    rw [hmul, denExponent_smul_of_unit hφ hc hci] at heval
    exact hjump.not_ge (heval.trans (by unfold allowance; split <;> omega))
  obtain ⟨N, hN⟩ := eventually_atTop.mp hlarge
  obtain ⟨p, hpN, hp'⟩ := Nat.exists_infinite_primes N
  exact hN p hpN hp'

theorem Jump.transcendental {f : ℚ⟦X⟧} (hf : Jump M k f) (hg : Tendsto M atTop atTop) :
    Transcendental (coefficientRing M k) (liftQ f) :=
  hf.weak.transcendental hg

end
end BinomialPowerSums.PrimeJet
