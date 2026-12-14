import BinomialPowerSums.ShiftedLifting

/-!
# Arithmetic independence of the odd signed deformation rows

The odd primitive Bessel products live on odd powers of `x`, so the
even alternating companion sequences do not detect them. At an odd
prime row `p+b`, Lucas reduction leaves two endpoint blocks with
opposite signs. Their difference has a nonzero residue in every odd
parameter degree. Distinct odd degrees therefore give independent
complex sequence germs by the existing arithmetic transfer theorem.
-/

namespace BinomialPowerSums.SeedOddPrimitiveArithmeticContinuation

open Finset PowerSeries Companions
noncomputable section

/-- The unnormalized signed binomial row, including odd row indices. -/
def rawSignedSeed (r n : ℕ) : ℤ :=
  ∑ k ∈ range (n+1), (-1 : ℤ)^k * (n.choose k : ℤ)^r

/-- Odd parameter coefficients before the even pullback. -/
def oddSignedCompanion (r j n : ℕ) : ℚ :=
  PowerSeries.coeff (2*j+1) (row (-1) r n reciprocalWeight)

/-- The two Lucas blocks have opposite signs at odd primes. -/
theorem signed_shifted_residue_row (p b s : ℕ) (hp : p.Prime) (hpo : 2 < p)
    (hb : b < p) (w : ℕ → ZMod p) (hw : ∀ i < p+b, i+1 ≠ p → w i = 0) :
    row (-1) (s+1) (p+b) w =
      (rawSignedSeed (s+1) b : PowerSeries (ZMod p)) *
        (geometric (-w (p-1))^(s+1) - geometric (w (p-1))^(s+1)) := by
  have hlo (k : ℕ) (hk : k < p) :
      ((p+b).choose k : PowerSeries (ZMod p)) = (b.choose k : PowerSeries (ZMod p)) := by
    simpa only [pow_one, mul_one, mul_zero, zero_add, Nat.choose_zero_right,
      Nat.cast_one, map_natCast] using
      congrArg (PowerSeries.C (R := ZMod p))
        (choose_primePower_blocks p 1 1 0 b k hp (by simpa using hb) (by simpa using hk))
  have hhi (k : ℕ) (hk : k < p) :
      ((p+b).choose (p+k) : PowerSeries (ZMod p)) = (b.choose k : PowerSeries (ZMod p)) := by
    simpa only [pow_one, mul_one, Nat.choose_self, Nat.cast_one, map_natCast] using
      congrArg (PowerSeries.C (R := ZMod p))
        (choose_primePower_blocks p 1 1 1 b k hp (by simpa using hb) (by simpa using hk))
  have hsign : (-1 : PowerSeries (ZMod p))^p = -1 :=
    (hp.odd_of_ne_two (by omega)).neg_one_pow
  let f (k : ℕ) : PowerSeries (ZMod p) :=
    (-1)^k * ((p+b).choose k : PowerSeries (ZMod p))^(s+1) *
      (side w k * side (fun i => -w i) (p+b-k))^(s+1)
  have hw' : ∀ i < p+b, i+1 ≠ p → -w i = 0 := fun i hi hn => by simp [hw i hi hn]
  have hsmall : (∑ k ∈ range p, f k) =
      (rawSignedSeed (s+1) b : PowerSeries (ZMod p)) * geometric (-w (p-1))^(s+1) := by
    have hcut : ∑ k ∈ range p, f k = ∑ k ∈ range (b+1), f k := by
      symm
      apply Finset.sum_subset (Finset.range_mono hb)
      intro k hk hkb
      have hbk : b < k := by simp only [mem_range] at *; omega
      simp [f, hlo k (mem_range.mp hk), Nat.choose_eq_zero_of_lt hbk]
    rw [hcut]
    simp only [rawSignedSeed, Int.cast_sum, Int.cast_mul, Int.cast_pow,
      Int.cast_neg, Int.cast_one, Int.cast_natCast, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k hk
    have hkb := mem_range_succ_iff.mp hk
    simp [f, hlo k (by omega), side_sparse hp.pos (by omega : k ≤ p+b) w hw,
      side_sparse hp.pos (Nat.sub_le _ _) _ hw',
      show ¬p ≤ k by omega, show p ≤ p+b-k by omega]
  have hlarge : (∑ k ∈ range (b+1), f (p+k)) =
      -(rawSignedSeed (s+1) b : PowerSeries (ZMod p)) * geometric (w (p-1))^(s+1) := by
    simp only [rawSignedSeed, Int.cast_sum, Int.cast_mul, Int.cast_pow,
      Int.cast_neg, Int.cast_one, Int.cast_natCast]
    rw [← Finset.sum_neg_distrib, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k hk
    have hkb := mem_range_succ_iff.mp hk
    simp [f, pow_add, hsign, hhi k (by omega),
      side_sparse hp.pos (by omega : p+k ≤ p+b) w hw,
      side_sparse hp.pos (Nat.sub_le _ _) _ hw', show ¬p ≤ p+b-(p+k) by omega]
  calc
    _ = ∑ k ∈ range (p+(b+1)), f k := by simp [row, f, Nat.add_assoc]
    _ = (∑ k ∈ range p, f k) + ∑ k ∈ range (b+1), f (p+k) :=
      Finset.sum_range_add _ _ _
    _ = _ := by rw [hsmall, hlarge]; ring

/-- Exact scaled residue for the odd signed deformation coefficient. -/
theorem oddSignedCompanion_shifted_prime (p b s j : ℕ) (hp : p.Prime)
    (hpo : 2 < p) (hb : b < p) :
    padicNorm p ((p : ℚ)^(2*j+1) * oddSignedCompanion (s+1) j (p+b) -
      ((-2 * ((s+(2*j+1)).choose s : ℤ) * rawSignedSeed (s+1) b : ℤ) : ℚ)) < 1 := by
  let N := p+b
  let M := Nat.lcmUpto N
  let D := M/p
  have hlo : p ≤ N := Nat.le_add_right p b
  have hhi : N < p^(1+1) := by
    calc N < 2*p := by dsimp [N]; omega
         _ ≤ p*p := Nat.mul_le_mul_right _ hp.two_le
         _ = _ := by ring
  have hd : p ∣ M := Finset.dvd_lcm (f := id)
    (mem_Icc.mpr ⟨hp.pos, hlo⟩ : p ∈ Icc 1 N)
  let w (i : ℕ) : ℤ := (M/(i+1) : ℕ)
  let v (i : ℕ) : ZMod p := (M/(i+1) : ℕ)
  let g := row (-1) (s+1) N w
  let z := PowerSeries.coeff (2*j+1) g
  have hscaled : (M : ℚ)^(2*j+1) * oddSignedCompanion (s+1) j N = z := by
    have h := rescale_row_eq_integer (-1) (s+1) N M (fun _ hi => succ_dvd_rowLCM hi)
    simpa only [oddSignedCompanion, PowerSeries.coeff_rescale,
      PowerSeries.coeff_map, Int.coe_castRingHom] using
        congrArg (PowerSeries.coeff (2*j+1)) h
  have hred : PowerSeries.map (Int.castRingHom (ZMod p)) g = row (-1) (s+1) N v := by
    simp only [g, map_row, w, v, Int.coe_castRingHom, Int.cast_natCast]
  have hv : ∀ i < N, i+1 ≠ p → v i = 0 := by
    intro i hi hne
    apply (ZMod.natCast_eq_zero_iff _ _).mpr
    apply primePower_lcm_weight_vanishes (a := 1) hp (by simpa using hlo) hi
    intro hh
    apply hne
    apply Nat.eq_of_dvd_of_lt_two_mul (Nat.succ_ne_zero i) (by simpa using hh)
    dsimp [N] at hi
    omega
  have hlast : v (p-1) = (D : ZMod p) := by
    simp [v, D, Nat.sub_add_cancel hp.pos]
  have hres := congrArg (PowerSeries.coeff (2*j+1))
    (hred.trans (signed_shifted_residue_row p b s hp hpo hb v hv))
  have hint (k : ℤ) : (k : PowerSeries (ZMod p)) = PowerSeries.C (k : ZMod p) := by simp
  have hz : (z : ZMod p) = (D : ZMod p)^(2*j+1) *
      ((-2 * ((s+(2*j+1)).choose s : ℤ) * rawSignedSeed (s+1) b : ℤ) : ZMod p) := by
    simp only [PowerSeries.coeff_map, Int.coe_castRingHom, hlast, hint,
      PowerSeries.coeff_C_mul, map_sub, coeff_geometric_pow] at hres
    change ((PowerSeries.coeff (2*j+1) g : ℤ) : ZMod p) = _
    rw [hres]
    push_cast
    simp only [pow_succ, pow_mul]
    ring
  have hunit : ¬p ∣ D := by
    simpa only [D, M, pow_one] using
      primePower_lcm_unit (a := 1) hp (by simpa using hlo) hhi
  have hmul : p*D = M := Nat.mul_div_cancel' hd
  exact norm_lt_one_of_scaled_residue hp hunit
    (x := oddSignedCompanion (s+1) j N) (z := z)
    (y := -2 * ((s+(2*j+1)).choose s : ℤ) * rawSignedSeed (s+1) b)
    (by simpa only [hmul] using hscaled) hz

theorem oddSignedCompanion_tracks (s j b : ℕ) :
    ArithmeticTransfer.Tracks
      (fun p => (p : ℚ)^(2*j+1) * oddSignedCompanion (s+1) j (p+b))
      ((-2 * ((s+(2*j+1)).choose s : ℚ)) * (rawSignedSeed (s+1) b : ℚ)) := by
  filter_upwards [Filter.eventually_ge_atTop (max (b+1) 3)] with p h hp
  have hb : b < p := by omega
  have hpo : 2 < p := by omega
  simpa only [Int.cast_mul, Int.cast_neg, Int.cast_ofNat, Int.cast_natCast] using
    oddSignedCompanion_shifted_prime p b s j hp hpo hb

/-- Arbitrary finite collections of the odd local branches are
independent over the complex constants. -/
theorem oddSignedCompanion_linearIndependent (s q : ℕ) :
    LinearIndependent ℂ (fun j : Fin q =>
      ((fun n => (oddSignedCompanion (s+1) j.val n : ℂ)) :
        Filter.Germ (Filter.atTop : Filter ℕ) ℂ)) := by
  apply ArithmeticTransfer.linearIndependent_germs
    (b := 0)
    (fun n => (rawSignedSeed (s+1) n : ℚ))
    (fun (j : Fin q) n => oddSignedCompanion (s+1) j.val n)
    (fun j => 2*j.val+1) (fun j => -2 * ((s+(2*j.val+1)).choose s : ℚ))
  · intro i j hij
    have h : i.val < j.val := hij
    change 2*i.val+1 < 2*j.val+1
    omega
  · intro j
    apply mul_ne_zero (by norm_num)
    exact_mod_cast (Nat.choose_pos (by omega : s ≤ s+(2*j.val+1))).ne'
  · intro j b
    exact oddSignedCompanion_tracks s j.val b
  · simp [rawSignedSeed]

end
end BinomialPowerSums.SeedOddPrimitiveArithmeticContinuation
