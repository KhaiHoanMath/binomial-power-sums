import BinomialPowerSums.SharedPrimeOdd
import BinomialPowerSums.ShiftedLifting

/-! # The odd deformation near a half-prime

In the odd row of length parameter `p+2b`, the two Lucas blocks enter with
opposite signs. Their first coefficients therefore add. After scaling by
the prime this gives the alternating seed times an explicit signed factor.
-/

namespace BinomialPowerSums.PrimeJet.SharedPrime

open Filter Finset PowerSeries Companions

noncomputable section

private theorem odd_cleared (s n : ℕ) :
    ∃ z : ℤ, (Nat.lcmUpto (2*n+1):ℚ) * oddCompanion (s+1) n = z := by
  obtain ⟨z,hz⟩ := scaled_coefficient_integral (-1) (s+1) (2*n+1) 1
  rw [pow_one] at hz
  refine ⟨(-1:ℤ)^n * z,?_⟩
  rw [Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,← hz,oddCompanion]
  ring

private theorem odd_scaled (s n p a : ℕ) (hp : p.Prime)
    (hl : p^a ≤ 2*n+1) (hu : 2*n+1 < p^(a+1)) :
    padicNorm p ((p:ℚ)^a * oddCompanion (s+1) n) ≤ 1 := by
  let : Fact p.Prime := ⟨hp⟩
  let D := Nat.lcmUpto (2*n+1) / p^a
  have hd : p^a ∣ Nat.lcmUpto (2*n+1) := Finset.dvd_lcm (f := id)
    (mem_Icc.mpr ⟨pow_pos hp.pos _,hl⟩ : p^a ∈ Icc 1 (2*n+1))
  have he : D*p^a = Nat.lcmUpto (2*n+1) := Nat.div_mul_cancel hd
  have hD : padicNorm p (D:ℚ) = 1 := (padicNorm.nat_eq_one_iff _).mpr
    (primePower_lcm_unit hp hl hu)
  obtain ⟨z,hz⟩ := odd_cleared s n
  rw [← one_mul (padicNorm _ _),← hD,← padicNorm.mul,← mul_assoc,
    ← Nat.cast_pow,← Nat.cast_mul,he,hz,hD]
  exact padicNorm.of_int _

theorem odd_before (s p n : ℕ) (hp : p.Prime) (hn : n < (p-1)/2) :
    padicNorm p (oddCompanion (s+1) n) ≤ 1 := by
  simpa only [pow_zero,one_mul] using odd_scaled s n p 0 hp (by simp) (by simp; omega)

theorem odd_middle (s p n : ℕ) (hp : p.Prime) (ho : 3 < p) (hn : n < 2*p) :
    padicNorm p ((p:ℚ)*oddCompanion (s+1) n) ≤ 1 := by
  let : Fact p.Prime := ⟨hp⟩
  by_cases h : p ≤ 2*n+1
  · have hu : 2*n+1 < p^2 := by nlinarith
    simpa only [pow_one] using odd_scaled s n p 1 hp (by simpa) hu
  have hl : padicNorm p (oddCompanion (s+1) n) ≤ 1 := by
    simpa only [pow_zero,one_mul] using odd_scaled s n p 0 hp (by simp) (by simp; omega)
  rw [padicNorm.mul]
  exact mul_le_one₀ (padicNorm.of_nat _) (padicNorm.nonneg _) hl

private def signed (s b : ℕ) :=
  ∑ k ∈ range (b+1), (-1 : ℤ)^k * (b.choose k : ℤ)^(s+1)

private theorem odd_blocks (p b s : ℕ) (hp : p.Prime) (ho : Odd p) (hb : b < p)
    (w : ℕ → ZMod p) (hw : ∀ i < p+b, i+1 ≠ p → w i = 0) :
    row (-1) (s+1) (p+b) w = (signed s b : PowerSeries (ZMod p)) *
      (geometric (-w (p-1))^(s+1) - geometric (w (p-1))^(s+1)) := by
  let : Fact p.Prime := ⟨hp⟩
  have hlo (k : ℕ) (hk : k < p) :
      ((p+b).choose k : PowerSeries (ZMod p)) = (b.choose k : PowerSeries (ZMod p)) := by
    have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := p+b) (k := k) (p := p)
    have hq : (p+b).choose k ≡ b.choose k [MOD p] := by
      simpa [Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hk, Nat.div_eq_of_lt hb,
        Nat.div_eq_of_lt hk, hp.pos] using h
    simpa using congrArg (PowerSeries.C (R := ZMod p)) ((ZMod.natCast_eq_natCast_iff _ _ _).2 hq)
  have hhi (k : ℕ) (hk : k < p) :
      ((p+b).choose (p+k) : PowerSeries (ZMod p)) = (b.choose k : PowerSeries (ZMod p)) := by
    have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := p+b) (k := p+k) (p := p)
    have hq : (p+b).choose (p+k) ≡ b.choose k [MOD p] := by
      simpa [Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hk, Nat.div_eq_of_lt hb,
        Nat.div_eq_of_lt hk, hp.pos] using h
    simpa using congrArg (PowerSeries.C (R := ZMod p)) ((ZMod.natCast_eq_natCast_iff _ _ _).2 hq)
  let f (k : ℕ) : PowerSeries (ZMod p) := (-1)^k * ((p+b).choose k : PowerSeries (ZMod p))^(s+1) *
    (side w k * side (fun i => -w i) (p+b-k))^(s+1)
  have hw' : ∀ i < p+b, i+1 ≠ p → -w i = 0 := fun i hi hn => by simp [hw i hi hn]

  have hsmall : (∑ k ∈ range p, f k) =
      (signed s b : PowerSeries (ZMod p)) * geometric (-w (p-1))^(s+1) := by
    have hcut : ∑ k ∈ range p, f k = ∑ k ∈ range (b+1), f k := by
      symm
      apply sum_subset (range_mono hb)
      intro k hk hkb
      have hbk : b < k := by simp only [mem_range] at *; omega
      simp [f, hlo k (mem_range.mp hk), Nat.choose_eq_zero_of_lt hbk]
    rw [hcut]

    simp only [signed,Int.cast_sum,Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,
      Int.cast_natCast,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k hk
    have hkb := mem_range_succ_iff.mp hk
    simp [f,hlo k (by omega),side_sparse hp.pos (by omega : k ≤ p+b) w hw,
      side_sparse hp.pos (Nat.sub_le _ _) _ hw',show ¬p ≤ k by omega,show p ≤ p+b-k by omega]
  have hlarge : (∑ k ∈ range (b+1), f (p+k)) =
      -(signed s b : PowerSeries (ZMod p)) * geometric (w (p-1))^(s+1) := by
    simp only [signed,Int.cast_sum,Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,
      Int.cast_natCast,neg_mul,Finset.sum_mul,← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro k hk
    have hkb := mem_range_succ_iff.mp hk
    simp [f,pow_add,ho.neg_one_pow,hhi k (by omega),
      side_sparse hp.pos (by omega : p+k ≤ p+b) w hw,
      side_sparse hp.pos (Nat.sub_le _ _) _ hw',show ¬p ≤ p+b-(p+k) by omega]
  calc
    _ = ∑ k ∈ range (p+(b+1)), f k := by simp [row,f,Nat.add_assoc]
    _ = _ := by rw [sum_range_add,hsmall,hlarge]; ring

private theorem signed_shift (s p b : ℕ) (hp : p.Prime) (ho : Odd p) (hb : b < p) :
    padicNorm p ((p:ℚ)*coeff 1 (row (-1) (s+1) (p+b) reciprocalWeight) -
      ((-(2*(s+1:ℤ)*signed s b) : ℤ) : ℚ)) < 1 := by
  let M := Nat.lcmUpto (p+b)
  let D := M/p
  have hlo : p^1 ≤ p+b := by simp
  have hhi : p+b < p^(1+1) := by
    calc p+b < 2*p := by omega
         _ ≤ p^(1+1) := by rw [sq]; exact Nat.mul_le_mul_right _ hp.two_le
  have hd : p ∣ M := Finset.dvd_lcm (f := id)
    (mem_Icc.mpr ⟨hp.pos,by omega⟩ : p ∈ Icc 1 (p+b))
  let w (i : ℕ) : ℤ := (M/(i+1) : ℕ)
  let v (i : ℕ) : ZMod p := (M/(i+1) : ℕ)
  let g := row (-1) (s+1) (p+b) w
  let z := PowerSeries.coeff 1 g
  have hscaled : (M:ℚ)^1 * coeff 1 (row (-1) (s+1) (p+b) reciprocalWeight) = z := by
    have h := rescale_row_eq_integer (-1) (s+1) (p+b) M (fun _ hi ↦ succ_dvd_rowLCM hi)
    simpa only [coeff_rescale,coeff_map,Int.coe_castRingHom] using congrArg (coeff 1) h
  have hred : PowerSeries.map (Int.castRingHom (ZMod p)) g = row (-1) (s+1) (p+b) v := by
    simp only [g,map_row,w,v,Int.coe_castRingHom,Int.cast_natCast]
  have hv : ∀ i < p+b, i+1 ≠ p → v i = 0 := by
    intro i hi hne
    apply (ZMod.natCast_eq_zero_iff _ _).2
    apply primePower_lcm_weight_vanishes hp hlo hi
    rw [pow_one]
    exact fun hh ↦ hne (Nat.eq_of_dvd_of_lt_two_mul (Nat.succ_ne_zero i) hh (by omega))
  have hlast : v (p-1) = (D : ZMod p) := by simp [v,D,Nat.sub_add_cancel hp.pos]
  have hres := congrArg (coeff 1) (hred.trans (odd_blocks p b s hp ho hb v hv))
  have hint (k : ℤ) : (k : PowerSeries (ZMod p)) = PowerSeries.C (k:ZMod p) := by simp
  have hz : (z : ZMod p) = (D:ZMod p)^1 * ((-(2*(s+1:ℤ)*signed s b) : ℤ) : ZMod p) := by
    simp only [coeff_map,Int.coe_castRingHom,hlast,hint,coeff_C_mul,map_sub,
      coeff_geometric_pow] at hres
    change ((coeff 1 g : ℤ) : ZMod p) = _
    rw [hres,Nat.choose_symm_add,Nat.choose_one_right]
    push_cast
    ring
  have hunit : ¬p ∣ D := by simpa only [pow_one] using primePower_lcm_unit hp hlo hhi
  have hmul : p*D = M := Nat.mul_div_cancel' hd
  rw [← hmul] at hscaled
  simpa only [pow_one] using norm_lt_one_of_scaled_residue hp hunit hscaled hz

/-- At half the prime plus a bounded offset the odd row gives a
signed multiple of the alternating seed in the residue field. -/
theorem odd_shift (s b : ℕ) :
    ∀ᶠ p : ℕ in atTop, p.Prime →
      padicNorm p ((p:ℚ)*oddCompanion (s+1) ((p-1)/2+b) -
        (-1:ℚ)^((p+1)/2) * 2*(s+1)*(alternating (s+1) b:ℚ)) < 1 := by
  filter_upwards [eventually_gt_atTop 2,eventually_gt_atTop (2*b)] with p hlarge hb hp
  let : Fact p.Prime := ⟨hp⟩
  have ho := hp.odd_of_ne_two (by omega)
  have h := signed_shift s p (2*b) hp ho hb
  have hr : 2*((p-1)/2+b)+1 = p+2*b := by obtain ⟨k,hk⟩ := ho; omega
  have he : (p+1)/2 = (p-1)/2+1 := by omega
  have ht : alternating (s+1) b = (-1:ℤ)^b * signed s (2*b) := rfl
  have hsign := padicNorm.of_int (p := p) ((-1:ℤ)^((p-1)/2+b))
  apply lt_of_eq_of_lt _ ((mul_le_of_le_one_left (padicNorm.nonneg _) hsign).trans_lt h)
  rw [← padicNorm.mul]
  congr 1
  rw [oddCompanion,hr,ht,he,pow_succ]
  push_cast
  rw [pow_add]
  ring

end
end BinomialPowerSums.PrimeJet.SharedPrime
