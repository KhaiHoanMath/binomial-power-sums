import BinomialPowerSums.DeformationBridge
import BinomialPowerSums.DeformedRows
import BinomialPowerSums.PolynomialRows

/-! # A common shift relation for the companion coefficients -/

namespace BinomialPowerSums.DeformationBridge

open Polynomial Finset Filter Telescoping DeformedRows
open scoped BigOperators

noncomputable section

/-- The uncompressed and compressed deformed row give the same value. -/
theorem restore (e : ℤ) (r d N : ℕ) (he : e^2=1) (hd : Even d)
    (hN : (e:ℚ)^N=1) (P : Polynomial ℚ) :
    compressed (row e r d N) (contract 2 P) = row e r d N P := by
  apply compressed_contract
  intro j hj
  exact odd_monomial_zero e r d N j he (by rw [hN, one_mul, hj.neg_one_pow]) hd

/-- A parity-compatible certificate symbol is killed by the compressed deformed row. -/
theorem lower_symbol (e : ℤ) (r d N j : ℕ) (he : e^2=1) (hd : Even d)
    (hr : d < r) (hN : (e:ℚ)^N=1) (hpar : (e:ℚ)^(N-1)*(-1:ℚ)^j = -1) (hpos : 0 < N) :
    compressed (row e r d N) (contract 2
      ((X+C ((N:ℚ)/2))^r * (X-C (1/2:ℚ))^j)) = 0 := by
  rw [restore e r d N he hd hN]
  obtain ⟨N,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  change weighted e r d (N+1) (fun x => Polynomial.eval₂ PowerSeries.C x _) = _
  simp only [Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_add, Polynomial.eval₂_sub,
    Polynomial.eval₂_X, Polynomial.eval₂_C, Nat.cast_succ]
  rw [left_lower e r d N hr (fun x => x^j)]
  have hz := odd_monomial_zero e r d N j he (by simpa using hpar) hd
  change weighted e r d N (fun x => (X^j : Polynomial ℚ).eval₂ PowerSeries.C x) = 0 at hz
  simp only [Polynomial.eval₂_pow, Polynomial.eval₂_X] at hz
  rw [hz, mul_zero]

/-- Evaluation of a falling row factor lowers the row index. -/
theorem lower_falling (e : ℤ) (r d N j : ℕ) (he : e^2=1) (hd : Even d)
    (hr : d < r) (hN : (e:ℚ)^N=1) (hj : j ≤ N) :
    compressed (row e r d N) (contract 2 (falling ((N:ℚ)/2) r j)) =
    (N.descFactorial j:ℚ)^r * row e r d (N-j) 1 := by
  rw [restore e r d N he hd hN]
  change weighted e r d N (fun x => (falling ((N:ℚ)/2) r j).eval₂ PowerSeries.C x) =
    _*weighted e r d (N-j) (fun x => (1:Polynomial ℚ).eval₂ PowerSeries.C x)
  simp only [eval_falling, Polynomial.eval₂_one]
  exact falling_moment (weighted e r d) r (fun k => right_lower e r d k hr) hj

/-- The coefficient vector is chosen before the deformation degree `d`.
It acts on every even coefficient below the exponent, including the
undeformed sequence. -/
theorem common_relation (e : ℤ) (he : e^2=1) (r parity : ℕ) (hr : 0 < r)
    (hp : parity ≤ 1)
    (hsign : ∀ n : ℕ, (e:ℚ)^((2-parity)*n)=1)
    (hpar : ∀ {n j : ℕ}, 0 < n → j%2=parity →
      (e:ℚ)^((2-parity)*n-1) * (-1:ℚ)^j = -1) :
    ∃ c : Fin (width r parity+1) → K, (∃ i, c i ≠ 0) ∧
      ∀ d, Even d → d < r → ∀ᶠ n : ℕ in atTop,
        ∑ i, atRow ((2-parity)*n) (c i) *
          (((2-parity)*n).descFactorial ((2-parity)*i.val):ℚ)^r *
          row e r d ((2-parity)*(n-i.val)) 1 = 0 := by
  let q := 2-parity
  have hq : 0 < q := by dsimp [q]; omega
  obtain ⟨c,hc,a,ha,certificate⟩ := specialized_certificate r parity hr hp
  refine ⟨c,hc,?_⟩
  intro d hed hdr
  obtain ⟨N,hN⟩ := eventually_atTop.1 certificate
  filter_upwards [eventually_ge_atTop (N+width r parity+1)] with n hn
  have hnq : n ≤ q*n := by simpa only [one_mul] using Nat.mul_le_mul_right n (show 1 ≤ q from hq)
  have h := congrArg (compressed (row e r d (q*n))) (hN (q*n) (by omega))
  simp only [map_sum, map_smul, smul_eq_mul] at h
  have left (i : Fin (width r parity+1)) :
      compressed (row e r d (q*n)) (contract 2 (falling (((q*n:ℕ):ℚ)/2) r (q*i.val))) =
        ((q*n).descFactorial (q*i.val):ℚ)^r * row e r d (q*(n-i.val)) 1 := by
    rw [lower_falling e r d _ _ he hed hdr (hsign n)
      (Nat.mul_le_mul_left q (by have := i.isLt; omega)), Nat.mul_sub]
  have right (k : ℕ) (hk : k ∈ a.support) :
      compressed (row e r d (q*n)) (contract 2 ((X+C (((q*n:ℕ):ℚ)/2))^r *
        (X-C (1/2:ℚ))^(certificateIndex r parity k))) = 0 := by
    have hw : width r parity ≤ k := by
      by_contra! hh
      exact (Finsupp.mem_support_iff.mp hk) (ha k hh)
    exact lower_symbol e r d _ _ he hed hdr (hsign n)
      (hpar (by omega : 0<n) (certificateIndex_spec hp hw).2) (by omega)
  calc
    _ = ∑ i, atRow (q*n) (c i) * compressed (row e r d (q*n))
        (contract 2 (falling (((q*n:ℕ):ℚ)/2) r (q*i.val))) := by
          simp only [left, mul_assoc, q]
    _ = _ := h
    _ = 0 := sum_eq_zero fun k hk => by rw [right k hk, mul_zero]

/-- A single rational polynomial shift operator annihilates every ordinary
companion of even deformation degree below `r`. -/
theorem ordinary_common_recurrence {r : ℕ} (hr : 0 < r) :
    ∃ P : Fin ((r+1)/2+1) → Polynomial ℚ, (∃ i, P i ≠ 0) ∧
      ∀ j, 2*j < r → ∀ᶠ n : ℕ in atTop,
        ∑ i, (P i).eval (n:ℚ) * Companions.ordinaryCompanion r j (n-i.val) = 0 := by
  obtain ⟨c,hc,hu⟩ := common_relation 1 (by norm_num) r 1 hr (by decide)
    (fun n => by simp) (by intro n j _ h; simpa using (Nat.odd_iff.mpr h).neg_one_pow (α := ℚ))
  obtain ⟨P,hP,hrec⟩ := RowSummation.uniform_clear_row_denominators (q := 1) (r := r)
    (by decide) c hc
  refine ⟨P,hP,fun j hj => hrec (Companions.ordinaryCompanion r j) ?_⟩
  have jp : Even (2*j) := ⟨j,by omega⟩
  simpa [atRow, Companions.ordinaryCompanion, Companions.ordinarySeries] using hu (2*j) jp hj

/-- The coefficients are also common to all normalized alternating companions
in the stated degree range. -/
theorem alternating_common_recurrence {r : ℕ} (hr : 0 < r) :
    ∃ P : Fin (r/2+1) → Polynomial ℚ, (∃ i, P i ≠ 0) ∧
      ∀ j, 2*j < r → ∀ᶠ n : ℕ in atTop,
        ∑ i, (P i).eval (n:ℚ) * Companions.alternatingCompanion r j (n-i.val) = 0 := by
  obtain ⟨c,hc,hu⟩ := common_relation (-1) (by norm_num) r 0 hr (by decide)
    (by intro n; simp [pow_mul]) (by
      intro n j hn hj
      have hodd : Odd (2*n-1) := ⟨n-1, by omega⟩
      have heven := Nat.even_iff.mpr hj
      simp [hodd.neg_one_pow, heven.neg_one_pow])
  obtain ⟨P,hP,hrec⟩ := RowSummation.uniform_clear_row_denominators (q := 2) (r := r)
    (by decide) c hc
  change Fin (r/2+1) → Polynomial ℚ at P
  let Q (i : Fin (r/2+1)) := C ((-1:ℚ)^i.val) * P i
  refine ⟨Q, ?_, ?_⟩
  · obtain ⟨i,hi⟩ := hP
    exact ⟨i, mul_ne_zero (Polynomial.C_ne_zero.mpr (pow_ne_zero _ (by norm_num))) hi⟩
  · intro j hj
    let v (n : ℕ) := row (-1) r (2*j) (2*n) 1
    have rel := hrec v (by simpa only [atRow, Nat.sub_zero] using hu (2*j) ⟨j,by omega⟩ hj)
    have scale (n : ℕ) : Companions.alternatingCompanion r j n = (-1:ℚ)^n * v n := by
      unfold Companions.alternatingCompanion Companions.alternatingSeries
      rw [show (-1 : PowerSeries ℚ)^n = PowerSeries.C ((-1:ℚ)^n) by simp, PowerSeries.coeff_C_mul]
      simp [v]
    filter_upwards [rel, eventually_ge_atTop (r/2)] with n hn hge
    calc
      _ = (-1:ℚ)^n * ∑ i, (P i).eval (n:ℚ) * v (n-i.val) := by
        rw [Finset.mul_sum]
        apply sum_congr rfl
        intro i _
        change ((C ((-1:ℚ)^i.val) * P i).eval (n:ℚ)) * _ = _
        rw [scale, eval_mul, eval_C]
        have hle : i.val ≤ n := by have := i.isLt; omega
        have he : ((-1:ℚ)^i.val)*(-1:ℚ)^(n-i.val) = (-1:ℚ)^n := by
          rw [←pow_add, Nat.add_sub_of_le hle]
        linear_combination ((P i).eval (n:ℚ) * v (n-i.val)) * he
      _ = 0 := mul_eq_zero_of_right _ hn

end
end BinomialPowerSums.DeformationBridge
