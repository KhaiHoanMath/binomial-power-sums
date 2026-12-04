import BinomialPowerSums.Companions
import Mathlib.Data.Nat.Multiplicity
import Mathlib.Data.ZMod.Basic

/-!
# Denominators of the ordinary companions at prime powers

For `P = p^a`, clear the row by the canonical multiplier `M = lcm(1,…,P)`.
Modulo `p` only the endpoint binomial coefficients survive. In the extreme
products only the factor indexed by `P` survives, with weight `M/P`, a unit
modulo `p`. The resulting two geometric series determine the numerator
modulo `p` in every even degree.
-/

namespace BinomialPowerSums.Companions

open Finset PowerSeries

noncomputable section

theorem geometric_zero {R : Type*} [CommRing R] :
    geometric (0:R) = 1 := by
  ext n
  cases n <;> simp

/-- The binomial expansion of a positive power of a geometric series. -/
theorem coeff_geometric_pow {R : Type*} [CommRing R] (a : R) (s d : ℕ) :
    PowerSeries.coeff d (geometric a ^ (s+1)) =
      a^d * ((s+d).choose s : R) := by
  have h₁ : (PowerSeries.mk (1 : ℕ → R)) = geometric (1 : R) := by
    ext n
    simp
  have h := congrArg (fun f => PowerSeries.coeff d (PowerSeries.rescale a f))
    (PowerSeries.mk_one_pow_eq_mk_choose_add R s)
  simpa only [h₁, map_pow, rescale_geometric, mul_one, PowerSeries.coeff_rescale,
    PowerSeries.coeff_mk] using h

private theorem side_last {R : Type*} [CommRing R] (w : ℕ → R) {N : ℕ} (hN : 0 < N)
    (hw : ∀ i, i+1 < N → w i = 0) :
    side w N = geometric (w (N-1)) := by
  obtain ⟨m, rfl⟩ : ∃ m, N = m+1 := ⟨N-1, by omega⟩
  simp only [side, prod_range_succ, Nat.add_sub_cancel]
  suffices (∏ h ∈ range m, geometric (w h)) = 1 by rw [this, one_mul]
  apply Finset.prod_eq_one
  intro i hi
  rw [hw i (by have := Finset.mem_range.mp hi; omega), geometric_zero]

private theorem endpoint_row {R : Type*} [CommRing R] (w : ℕ → R) (N s : ℕ)
    (hN : 0 < N) (hw : ∀ i, i+1 < N → w i = 0)
    (hc : ∀ k, 0 < k → k < N → (N.choose k : R) = 0) :
    row 1 (s+1) N w =
      geometric (-w (N-1)) ^ (s+1) + geometric (w (N-1)) ^ (s+1) := by
  let f (k : ℕ) : PowerSeries R := (N.choose k : PowerSeries R) ^ (s+1) *
    (side w k * side (fun i => -w i) (N-k)) ^ (s+1)
  have hsmall : ∑ k ∈ range N, f k = f 0 := by
    apply Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr hN)
    intro k hk hne
    have h : (N.choose k : PowerSeries R) = 0 := by
      simpa using congrArg (PowerSeries.C (R := R))
        (hc k (Nat.pos_of_ne_zero hne) (Finset.mem_range.mp hk))
    simp [f, h]
  have hneg : ∀ i, i+1 < N → -w i = 0 := by
    intro i hi
    rw [hw i hi, neg_zero]
  calc
    _ = (∑ k ∈ range N, f k) + f N := by simp [row, f, sum_range_succ]
    _ = f 0 + f N := by rw [hsmall]
    _ = _ := by
      simp only [f, Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_pow,
        one_mul, Nat.sub_zero, Nat.sub_self, side_last _ hN hw, side_last _ hN hneg]
      simp [side]

private theorem top_dvd_lcm {N : ℕ} (hN : 0 < N) : N ∣ Nat.lcmUpto N :=
  Finset.dvd_lcm (f := id) (Finset.mem_Icc.mpr ⟨hN, le_rfl⟩ : N ∈ Icc 1 N)

private theorem weight_dvd {p a i : ℕ} (hp : p.Prime) (hi : i+1 < p^a) :
    p ∣ Nat.lcmUpto (p^a) / (i+1) := by
  have hdiv : i+1 ∣ Nat.lcmUpto (p^a) := succ_dvd_rowLCM (by omega)
  have hs : (i+1).factorization p < a := by
    by_contra! h
    have hd := (hp.pow_dvd_iff_le_factorization (Nat.succ_ne_zero i)).mpr h
    exact hi.not_ge (Nat.le_of_dvd (Nat.succ_pos i) hd)
  by_contra h
  have hzero := Nat.factorization_eq_zero_of_not_dvd h
  rw [Nat.factorization_div hdiv, Finsupp.tsub_apply, Nat.factorization_lcmUpto _ hp,
    Nat.log_pow hp.one_lt] at hzero
  omega

private theorem last_weight_unit {p a : ℕ} (hp : p.Prime) :
    ¬p ∣ Nat.lcmUpto (p^a) / p^a := by
  have hP : 0 < p^a := pow_pos hp.pos _
  have hd := top_dvd_lcm hP
  have hpos := Nat.div_pos (Nat.le_of_dvd (Nat.lcmUpto_pos _) hd) hP
  intro h
  have hc := hp.factorization_pos_of_dvd hpos.ne' h
  simp [Nat.factorization_div hd, Nat.factorization_lcmUpto _ hp, Nat.log_pow hp.one_lt,
    hp.factorization_pow] at hc

/-- The explicitly scaled numerator in an ordinary row at a prime power.
Its residue contains the factor `(M/P)^(2*j)`, which is a unit modulo `p`. -/
theorem primePower_numerator (p a s j : ℕ) (hp : p.Prime) :
    ∃ z : ℤ,
      (Nat.lcmUpto (p^a) : ℚ)^(2*j) * ordinaryCompanion (s+1) j (p^a) = z ∧
      (z : ZMod p) = (2 * (s+2*j).choose s : ℕ) *
        ((Nat.lcmUpto (p^a) / p^a : ℕ) : ZMod p)^(2*j) := by
  let P := p^a
  let M := Nat.lcmUpto P
  have hP : 0 < P := pow_pos hp.pos _
  let w (i : ℕ) : ℤ := (M/(i+1) : ℕ)
  let g := row 1 (s+1) P w
  refine ⟨PowerSeries.coeff (2*j) g, ?_, ?_⟩
  · have h := rescale_row_eq_integer 1 (s+1) P M (fun _ hi => succ_dvd_rowLCM hi)
    simpa only [ordinaryCompanion, ordinarySeries, PowerSeries.coeff_rescale,
      PowerSeries.coeff_map, Int.coe_castRingHom] using congrArg (PowerSeries.coeff (2*j)) h
  · let v (i : ℕ) : ZMod p := (M/(i+1) : ℕ)
    have hv : ∀ i, i+1 < P → v i = 0 :=
      fun i hi => (ZMod.natCast_eq_zero_iff _ _).2 (weight_dvd hp hi)
    have hc : ∀ k, 0 < k → k < P → (P.choose k : ZMod p) = 0 := by
      intro k hk hkp
      exact (ZMod.natCast_eq_zero_iff _ _).2 (hp.dvd_choose_pow hk.ne' hkp.ne)
    have hred : PowerSeries.map (Int.castRingHom (ZMod p)) g = row 1 (s+1) P v := by
      simp only [g, map_row, w, v, Int.coe_castRingHom, Int.cast_natCast]
    have hlast : v (P-1) = ((M/P : ℕ) : ZMod p) := by
      dsimp [v]
      rw [Nat.sub_add_cancel hP]
    have h := congrArg (PowerSeries.coeff (2*j)) (hred.trans (endpoint_row v P s hP hv hc))
    simp only [PowerSeries.coeff_map, Int.coe_castRingHom, map_add, coeff_geometric_pow,
      hlast] at h
    rw [h]
    simp [pow_mul, P, M]
    <;> ring

theorem denominator_dvd_of_numerator {x : ℚ} {M p t : ℕ} {z : ℤ}
    (hp : p.Prime) (hz : ¬ (p : ℤ) ∣ z) (hx : (M : ℚ)*x = z) (hd : p^t ∣ M) :
    p^t ∣ x.den := by
  have hn : x * (x.den : ℚ) = x.num :=
    (eq_div_iff (Nat.cast_ne_zero.mpr x.den_ne_zero)).mp (Rat.num_div_den x).symm
  have hq : (M : ℚ) * x.num = z * x.den := by
    rw [← hn, ← mul_assoc, hx]
  have hi : (M : ℤ) * x.num = z * x.den := by exact_mod_cast hq
  have habs : M * x.num.natAbs = z.natAbs * x.den := by
    simpa only [Int.natAbs_mul, Int.natAbs_natCast] using congrArg Int.natAbs hi
  have hpz : ¬ p ∣ z.natAbs := by simpa [Int.ofNat_dvd_left] using hz
  exact (hp.coprime_iff_not_dvd.mpr hpz |>.pow_left t).dvd_of_dvd_mul_left
    (habs ▸ hd.trans (dvd_mul_right M x.num.natAbs))

/-- Uniform prime-power divisibility of the reduced denominator. The excluded
primes depend only on `r = s+1` and `j`. This is the lower-bound direction
of the valuation formula at `b = 0`. -/
theorem ordinaryCompanion_primePower_den (s j p a : ℕ) (hp : p.Prime)
    (hex : ¬ p ∣ 2 * (s+2*j).choose s) :
    p ^ (a*(2*j)) ∣ (ordinaryCompanion (s+1) j (p^a)).den := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨z, hz, hr⟩ := primePower_numerator p a s j hp
  have hu : (((Nat.lcmUpto (p^a) / p^a : ℕ) : ZMod p)) ≠ 0 := by
    simpa [ZMod.natCast_eq_zero_iff] using last_weight_unit (a := a) hp
  have hs : ((2 * (s+2*j).choose s : ℕ) : ZMod p) ≠ 0 :=
    fun h => hex ((ZMod.natCast_eq_zero_iff _ _).mp h)
  have hzn : ¬ (p : ℤ) ∣ z := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, hr]
    exact mul_ne_zero hs (pow_ne_zero _ hu)
  apply denominator_dvd_of_numerator (M := Nat.lcmUpto (p^a)^(2*j)) hp hzn
  · simpa using hz
  · rw [pow_mul]
    exact pow_dvd_pow_of_dvd (top_dvd_lcm (pow_pos hp.pos _)) _

/-- At every sufficiently large prime index the denominator contains the full
power `p^(2*j)` indicated by the degree. -/
theorem ordinaryCompanion_largePrime_den (s j : ℕ) :
    ∃ N, ∀ p ≥ N, p.Prime → p^(2*j) ∣ (ordinaryCompanion (s+1) j p).den := by
  refine ⟨2 * (s+2*j).choose s + 1, fun p hh hp => ?_⟩
  have hc : 0 < (s+2*j).choose s := Nat.choose_pos (by omega)
  have hex : ¬ p ∣ 2*(s+2*j).choose s := by
    intro h
    have := Nat.le_of_dvd (by positivity) h
    omega
  simpa using ordinaryCompanion_primePower_den s j p 1 hp hex

end

end BinomialPowerSums.Companions
