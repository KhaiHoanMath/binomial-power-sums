import BinomialPowerSums.CoincidentHarmonic

/-! # The next coefficient of every ordinary prime-block deformation -/

namespace BinomialPowerSums.Coincident
open Finset Filter PowerSeries Companions Companions.OddBlocks ArithmeticTransfer
open scoped PowerSeries
noncomputable section

theorem ordinarySquare_harmonic (p r b : ℕ) :
    OrdinarySquare.S p r b = harmonicRow r b (inv p) := by
  rw [OrdinarySquare.S, harmonicRow, Finset.mul_sum]
  rw [← sum_range_reflect (fun k ↦ (r:R p)*((b.choose k:R p)^r *
    ((∑ i ∈ range b, inv p i)-∑ i ∈ range k, inv p i))) (b+1)]
  apply sum_congr rfl
  intro k hk
  simp only [Nat.add_sub_cancel, OrdinarySquare.A, B, H]
  rw [Nat.choose_symm (mem_range_succ_iff.mp hk)]
  ring

private theorem correction_lift (hp : p.Prime) (hb : b < p) (r : ℕ) :
    let D := Nat.lcmUpto (p+b)/p
    ∃ h : ℤ, (D:ℚ)*harmonicCorrection r b = h ∧
      (h:R p) = (D:R p)*OrdinarySquare.S p r b := by
  let M := Nat.lcmUpto (p+b)
  let D := M/p
  have hpM : p ∣ M := Finset.dvd_lcm (f := id)
    (mem_Icc.mpr ⟨hp.pos, by omega⟩ : p ∈ Icc 1 (p+b))
  have hd : ∀ i < b, i+1 ∣ D := by
    intro i hi
    have hc := hp.coprime_iff_not_dvd.mpr (show ¬p ∣ i+1 from
      fun h ↦ (by omega : i+1 < p).not_ge (Nat.le_of_dvd (by omega) h))
    apply hc.symm.dvd_of_dvd_mul_left
    rw [show p*D=M from Nat.mul_div_cancel' hpM]
    exact succ_dvd_rowLCM (by omega)
  let v (i : ℕ) : ℤ := (D/(i+1):ℕ)
  refine ⟨harmonicRow r b v, harmonicRow_clear r b D hd, ?_⟩
  rw [ordinarySquare_harmonic, ← harmonicRow_scale]
  have hmap := harmonicRow_map (Int.castRingHom (R p)) r b v
  simp only [Int.coe_castRingHom] at hmap
  rw [hmap]
  apply harmonicRow_congr
  intro i hi
  have hu := unit hp (Nat.succ_pos i) (show i+1 < p by omega)
  apply hu.mul_left_cancel
  simp only [v, Int.cast_natCast, inv]
  rw [mul_left_comm ((i+1:ℕ):R p) (D:R p), ZMod.mul_inv_of_unit _ hu, mul_one,
    ← Nat.cast_mul, Nat.mul_div_cancel' (hd i hi)]

private theorem ordinary_lift (s j : ℕ) (hp : p.Prime) (ho : 2 < p)
    (hb : b < p) (hs : 1 ≤ s) :
    let M := Nat.lcmUpto (p+b)
    let D : R p := (M/p:ℕ)
    ∃ z : ℤ, (M:ℚ)^(2*j)*ordinaryCompanion (s+1) j (p+b) = z ∧
      (z:R p) = ((2*(s+2*j).choose s:ℕ):R p)*D^(2*j)*
        ((ordinary (s+1) b:R p)+(p:R p)*OrdinarySquare.S p (s+1) b) := by
  let M := Nat.lcmUpto (p+b)
  let w (i : ℕ) : ℤ := (M/(i+1):ℕ)
  let g := row 1 (s+1) (p+b) w
  refine ⟨coeff (2*j) g, ?_, ?_⟩
  · have hh := rescale_row_eq_integer 1 (s+1) (p+b) M (fun _ hi ↦ succ_dvd_rowLCM hi)
    simpa only [ordinaryCompanion, ordinarySeries, coeff_rescale, coeff_map,
      Int.coe_castRingHom, g, w] using congrArg (coeff (2*j)) hh
  · have h := OrdinarySquare.full_geometric hp ho (by omega : 2 ≤ s+1) hb
    have hmap : PowerSeries.map (Int.castRingHom (R p)) g =
        row 1 (s+1) (p+b) (fun i ↦ ((M/(i+1):ℕ):R p)) := by
      simp only [g, w, map_row, Int.coe_castRingHom, Int.cast_natCast]
    dsimp only at h
    rw [← hmap] at h
    have hc := congrArg (coeff (2*j)) h
    rw [coeff_map, coeff_C_mul, map_add, coeff_geometric_pow, coeff_geometric_pow] at hc
    simp only [Int.coe_castRingHom, pow_mul, neg_sq] at hc
    simp only [Nat.cast_mul, Nat.cast_ofNat, pow_mul]
    rw [hc]
    ring

private theorem remove_square (hp : p.Prime) {D d : ℕ} (hd : 0 < d) (hD : ¬p ∣ D)
    {x y : ℚ} {z h : ℤ} {a f : ℕ}
    (hx : (((p*D:ℕ):ℚ))^d*x=z) (hy : (D:ℚ)*y=h)
    (hr : (z:R p) = (a:R p)*(D:R p)^d*(f:R p)+
      (p:R p)*(a:R p)*(D:R p)^(d-1)*(h:R p)) :
    padicNorm p ((p:ℚ)^(d-1)*x - (a:ℚ)/(p:ℚ)*(f:ℚ) - (a:ℚ)*y) < 1 := by
  let : Fact p.Prime := ⟨hp⟩
  have hdiv : ((p^2:ℕ):ℤ) ∣ z-(a:ℤ)*(D:ℤ)^d*(f:ℤ)-
      (p:ℤ)*(a:ℤ)*(D:ℤ)^(d-1)*h := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp only [Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_natCast]
    linear_combination hr
  obtain ⟨v,hv⟩ := hdiv
  have hq : (z:ℚ)-(a:ℚ)*(D:ℚ)^d*(f:ℚ)-
      (p:ℚ)*(a:ℚ)*(D:ℚ)^(d-1)*(h:ℚ) = (p:ℚ)^2*(v:ℚ) := by exact_mod_cast hv
  have hpq : (p:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have he : (D:ℚ)^d*((p:ℚ)^(d-1)*x-(a:ℚ)/(p:ℚ)*(f:ℚ)-(a:ℚ)*y) =
      ((p:ℤ)*v:ℤ) := by
    apply mul_left_cancel₀ hpq
    rw [← hx, ← hy, Nat.cast_mul, mul_pow, show d=d-1+1 by omega,
      pow_succ] at hq
    rw [show d=d-1+1 by omega, pow_succ]
    push_cast
    field_simp
    simp only [Nat.add_sub_cancel] at hq
    linear_combination hq
  have hn := (padicNorm.int_lt_one_iff _).mpr (dvd_mul_right (p:ℤ) v)
  have hu : padicNorm p ((D:ℚ)^d) = 1 := by
    simpa only [Nat.cast_pow] using (padicNorm.nat_eq_one_iff (D^d)).mpr
      (fun hh ↦ hD (hp.dvd_of_dvd_pow hh))
  rwa [← he, padicNorm.mul, hu, one_mul] at hn

/-- The full first-order correction, uniform over the complete low digit.
It is an identity for the actual canonical ordinary companions. -/
theorem ordinary_next_prime (s j b p : ℕ) (hp : p.Prime) (ho : 2 < p)
    (hb : b < p) (hs : 1 ≤ s) (hj : 0 < j) :
    padicNorm p ((p:ℚ)^(2*j-1)*ordinaryCompanion (s+1) j (p+b) -
      ((2*(s+2*j).choose s:ℕ):ℚ)/(p:ℚ)*(ordinary (s+1) b:ℚ) -
      ((2*(s+2*j).choose s:ℕ):ℚ)*harmonicCorrection (s+1) b) < 1 := by
  let M := Nat.lcmUpto (p+b)
  let D := M/p
  have hpM : p ∣ M := Finset.dvd_lcm (f := id)
    (mem_Icc.mpr ⟨hp.pos, by omega⟩ : p ∈ Icc 1 (p+b))
  have hD : ¬p ∣ D := by
    have h := primePower_lcm_unit (a := 1) (N := p+b) hp (by simp) (by
      rw [show 1+1=2 by rfl]; nlinarith)
    simpa only [pow_one] using h
  obtain ⟨h,hy,hq⟩ := correction_lift hp hb (s+1)
  obtain ⟨z,hx,hz⟩ := ordinary_lift s j hp ho hb hs
  have hx' : (((p*D:ℕ):ℚ))^(2*j)*ordinaryCompanion (s+1) j (p+b) = z := by
    rwa [show p*D=M from Nat.mul_div_cancel' hpM]
  apply remove_square hp (by omega : 0 < 2*j) hD hx' hy
  rw [hq, hz]
  have he (a : R p) : a^(2*j) = a^(2*j-1)*a := by
    rw [← pow_succ, show 2*j-1+1=2*j by omega]
  rw [he]
  ring

theorem ordinary_next_tracks (s j b : ℕ) (hs : 1 ≤ s) (hj : 0 < j) :
    Tracks (fun p ↦ (p:ℚ)^(2*j-1)*ordinaryCompanion (s+1) j (p+b) -
      ((2*(s+2*j).choose s:ℕ):ℚ)/(p:ℚ)*(ordinary (s+1) b:ℚ))
      (((2*(s+2*j).choose s:ℕ):ℚ)*harmonicCorrection (s+1) b) := by
  filter_upwards [eventually_gt_atTop (b+2)] with p hlarge hp
  exact ordinary_next_prime s j b p hp (by omega) (by omega) hs hj

end
end BinomialPowerSums.Coincident
