import BinomialPowerSums.AlternatingReduction

/-! # Alternating companions at every prime power -/

namespace BinomialPowerSums.Companions

open Finset PowerSeries

noncomputable section

private theorem contracted_primePower (p a N s : ℕ) (hp : p.Prime) (ho : p ≠ 2)
    (w : ℕ → ZMod p) (hw : ∀ i < p^a*N, ¬ p^a ∣ i+1 → w i = 0) :
    row (-1) (s+1) (p^a*N) w = row (-1) (s+1) N (fun i => w (p^a*(i+1)-1)) := by
  induction a generalizing w with
  | zero => simp
  | succ a ih =>
    have hrow : p^(a+1)*N = p*(p^a*N) := by ring
    rw [hrow, contracted_row p (p^a*N) s hp ho w (by
      intro i hi hn
      apply hw i (hrow ▸ hi)
      exact fun h => hn ((dvd_pow_self p (Nat.succ_ne_zero a)).trans h))]
    let u (i : ℕ) : ZMod p := w (p*(i+1)-1)
    have hsucc (i : ℕ) : p*(i+1)-1+1 = p*(i+1) :=
      Nat.sub_add_cancel (Nat.mul_pos hp.pos (Nat.succ_pos i))
    have hsmall : ∀ i < p^a*N, ¬p^a ∣ i+1 → u i = 0 := by
      intro i hi hn
      apply hw
      · rw [hrow]
        have hbound : p*(i+1) ≤ p*(p^a*N) := Nat.mul_le_mul_left p hi
        have := hsucc i
        omega
      · rw [hsucc, pow_succ']
        exact fun h => hn (Nat.dvd_of_mul_dvd_mul_left hp.pos h)
    rw [ih u hsmall]
    apply row_congr_weights
    intro i _
    dsimp [u]
    rw [Nat.sub_add_cancel (Nat.mul_pos (pow_pos hp.pos _) (Nat.succ_pos i)), pow_succ',
      Nat.mul_assoc]

private theorem alt_top_weight_unit {p a : ℕ} (hp : p.Prime) (hp2 : 2 < p) :
    ¬p ∣ Nat.lcmUpto (2*p^a)/(2*p^a) := by
  let P := p^a
  have hP : 0 < P := pow_pos hp.pos _
  have h2p : 0 < 2*P := by omega
  have hd : 2*P ∣ Nat.lcmUpto (2*P) :=
    Finset.dvd_lcm (f := id) (mem_Icc.mpr ⟨h2p, le_rfl⟩ : 2*P ∈ Icc 1 (2*P))
  have hpos := Nat.div_pos (Nat.le_of_dvd (Nat.lcmUpto_pos _) hd) h2p
  have hlog : p.log (2*P) = a := (Nat.log_eq_iff (.inr ⟨hp.one_lt, h2p.ne'⟩)).2
    ⟨by change P ≤ 2*P; omega, by rw [pow_succ']; exact Nat.mul_lt_mul_of_pos_right hp2 hP⟩
  have hn2 : ¬p ∣ 2 := fun h => hp2.not_ge (Nat.le_of_dvd (by decide : 0 < 2) h)
  intro h
  have hc := hp.factorization_pos_of_dvd hpos.ne' h
  simp only [Nat.factorization_div hd, Finsupp.tsub_apply, Nat.factorization_lcmUpto _ hp,
    hlog, Nat.factorization_mul (by decide : 2 ≠ 0) hP.ne', Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hn2, zero_add] at hc
  simp [P, hp.factorization_pow] at hc

/-- The same residue, with the same first-row seed, persists through every
power of an odd prime. The exponent `a` is unrestricted. -/
theorem alternating_primePower_numerator (p a s j : ℕ) (hp : p.Prime) (ho : p ≠ 2) :
    ∃ z : ℤ, (Nat.lcmUpto (2*p^a) : ℚ)^(2*j) * alternatingCompanion (s+1) j (p^a) = z ∧
      (z : ZMod p) = ((Nat.lcmUpto (2*p^a)/(2*p^a) : ℕ) : ZMod p)^(2*j) *
        (seedNumerator (s+1) j : ZMod p) := by
  let P := p^a
  let M := Nat.lcmUpto (2*P)
  let Q := M/(2*P)
  have hP : 0 < P := pow_pos hp.pos _
  have h2p : 0 < 2*P := by omega
  have hd : 2*P ∣ M := Finset.dvd_lcm (f := id) (mem_Icc.mpr ⟨h2p, le_rfl⟩ : 2*P ∈ Icc 1 (2*P))
  have hPM : P ∣ M := (dvd_mul_left P 2).trans hd
  let w (i : ℕ) : ℤ := (M/(i+1) : ℕ)
  let v (i : ℕ) : ZMod p := (M/(i+1) : ℕ)
  let g := (-1 : PowerSeries ℤ)^P * row (-1) (s+1) (2*P) w
  refine ⟨PowerSeries.coeff (2*j) g, ?_, ?_⟩
  · have h := rescale_row_eq_integer (-1) (s+1) (2*P) M (fun _ hi => succ_dvd_rowLCM hi)
    have h' : PowerSeries.rescale (M : ℚ) (alternatingSeries (s+1) P) =
        PowerSeries.map (Int.castRingHom ℚ) g := by simp [alternatingSeries, g, h, w]
    simpa only [alternatingCompanion, PowerSeries.coeff_rescale, PowerSeries.coeff_map,
      Int.coe_castRingHom] using congrArg (PowerSeries.coeff (2*j)) h'
  · have hrow : P*2 = 2*P := Nat.mul_comm _ _
    have hw : ∀ i < P*2, ¬P ∣ i+1 → v i = 0 := by
      intro i hi hn
      have hd' := succ_dvd_rowLCM (N := 2*P) (i := i) (by omega)
      have hl := (hp.pow_dvd_iff_le_factorization (Nat.lcmUpto_ne_zero _)).mp hPM
      have hs : (i+1).factorization p < a :=
        Nat.lt_of_not_ge fun h => hn ((hp.pow_dvd_iff_le_factorization (Nat.succ_ne_zero i)).mpr h)
      apply (ZMod.natCast_eq_zero_iff _ _).2
      by_contra hh
      have hz := Nat.factorization_eq_zero_of_not_dvd hh
      rw [Nat.factorization_div hd', Finsupp.tsub_apply] at hz
      change a ≤ M.factorization p at hl
      change M.factorization p - (i+1).factorization p = 0 at hz
      omega
    have hfirst : M / P = 2*Q := by
      apply Nat.eq_of_mul_eq_mul_left hP
      rw [Nat.mul_div_cancel' hPM]
      calc
        M = 2*P*Q := (Nat.mul_div_cancel' hd).symm
        _ = _ := by ring
    have ha : row (-1) (s+1) (2*P) v =
        PowerSeries.rescale (Q : ZMod p) (row (-1) (s+1) 2 (fun i => ((2/(i+1) : ℕ) : ZMod p))) := by
      rw [← hrow, contracted_primePower p a 2 s hp ho v hw, rescale_row]
      apply row_congr_weights
      intro i hi
      change v (P*(i+1)-1) = _
      interval_cases i
      · simp [v, Nat.sub_add_cancel hP, hfirst]
        ring
      · simp [v, Nat.sub_add_cancel h2p, hrow, Q]
    have hm : PowerSeries.map (Int.castRingHom (ZMod p)) (row (-1) (s+1) (2*P) w) =
        row (-1) (s+1) (2*P) v := by simp only [map_row, w, v, Int.coe_castRingHom, Int.cast_natCast]
    have hodd : Odd P := (hp.odd_of_ne_two ho).pow
    have red : PowerSeries.map (Int.castRingHom (ZMod p)) g =
        PowerSeries.rescale (Q : ZMod p)
          (PowerSeries.map (Int.castRingHom (ZMod p))
            (-(row (-1) (s+1) 2 (fun i => ((2/(i+1) : ℕ) : ℤ))))) := by
      simp only [g, map_neg, hm, ha, map_row, Int.coe_castRingHom, Int.cast_natCast,
        hodd.neg_one_pow, neg_one_mul]
    simpa only [PowerSeries.coeff_map, PowerSeries.coeff_rescale, Int.coe_castRingHom,
      seedNumerator] using congrArg (PowerSeries.coeff (2*j)) red

/-- The lower prime-power valuation bound with a single exceptional set of
primes for every exponent `a`. -/
theorem alternatingCompanion_primePower_den (p a s j : ℕ) (hp : p.Prime) (hp2 : 2 < p)
    (hseed : ¬(p:ℤ) ∣ seedNumerator (s+1) j) :
    p^(a*(2*j)) ∣ (alternatingCompanion (s+1) j (p^a)).den := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨z, hz, hr⟩ := alternating_primePower_numerator p a s j hp (by omega)
  have hu : (((Nat.lcmUpto (2*p^a)/(2*p^a) : ℕ) : ZMod p)) ≠ 0 :=
    fun h => alt_top_weight_unit hp hp2 ((ZMod.natCast_eq_zero_iff _ _).mp h)
  have hzn : ¬(p:ℤ) ∣ z := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, hr]
    exact mul_ne_zero (pow_ne_zero _ hu) (fun h => hseed ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h))
  apply denominator_dvd_of_numerator (M := Nat.lcmUpto (2*p^a)^(2*j)) hp hzn
  · simpa using hz
  · rw [pow_mul]
    apply pow_dvd_pow_of_dvd
    exact Finset.dvd_lcm (f := id) (mem_Icc.mpr
      ⟨Nat.one_le_pow _ _ hp.pos, by omega⟩ : p^a ∈ Icc 1 (2*p^a))

end

end BinomialPowerSums.Companions
