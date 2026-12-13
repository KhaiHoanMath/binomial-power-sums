import BinomialPowerSums.CoincidentHarmonic

/-! # Arbitrary high digits for the first harmonic correction -/
namespace BinomialPowerSums.Coincident
open Finset Filter PowerSeries Companions LucasRelations ArithmeticTransfer
open scoped PowerSeries
noncomputable section

private theorem coeff_one_side {R : Type*} [CommRing R] (w : ℕ → R) (n : ℕ) :
    coeff 1 (side w n) = ∑ i ∈ range n, w i := by
  induction n with
  | zero => simp [side,coeff_one]
  | succ n ih =>
    rw [show side w (n+1) = side w n * geometric (w n) by simp [side,prod_range_succ],
      coeff_one_mul,ih,coeff_geometric,pow_one,sum_range_succ]
    simp [side]

theorem sparse_partial_sum {R : Type*} [CommRing R] (p c d N : ℕ)
    (hp : 0 < p) (hd : d < p) (hle : p*c+d ≤ N) (w : ℕ → R)
    (hw : ∀ i < N, ¬p ∣ i+1 → w i=0) :
    (∑ i ∈ range (p*c+d), w i) =
      ∑ i ∈ range c, w (p*(i+1)-1) := by
  simpa only [coeff_one_side] using congrArg (coeff 1)
    (sparse_partial_block p c d N hp hd hle w hw)

/-- The entire harmonic row contracts to its high digit for sparse weights. -/
theorem harmonic_contraction (p a b r : ℕ) (hp : p.Prime) (hb : b < p) (hr : 0 < r)
    (w : ℕ → ZMod p) (hw : ∀ i < p*a+b, ¬p ∣ i+1 → w i=0) :
    harmonicRow r (p*a+b) w = (ordinary r b : ZMod p) *
      harmonicRow r a (fun i ↦ w (p*(i+1)-1)) := by
  let N := p*a+b
  let u (i : ℕ) := w (p*(i+1)-1)
  let f (k : ℕ) : ZMod p := (N.choose k : ZMod p)^r *
    ((∑ i ∈ range N, w i)-∑ i ∈ range k, w i)
  let E (c : ℕ) : ZMod p := (a.choose c : ZMod p)^r *
    ((∑ i ∈ range a, u i)-∑ i ∈ range c, u i)
  let S (k : ℕ) : ZMod p := (b.choose k : ZMod p)^r
  have hbin (c k : ℕ) (hk : k < p) :
      (N.choose (p*c+k) : ZMod p) = (b.choose k : ZMod p)*(a.choose c : ZMod p) := by
    simpa only [N,pow_one] using
      choose_primePower_blocks p 1 a c b k hp (by simpa) (by simpa)
  have hN : (∑ i ∈ range N, w i) = ∑ i ∈ range a, u i :=
    sparse_partial_sum p a b N hp.pos hb le_rfl w hw
  have hterm (c k : ℕ) (hc : c ≤ a) (hk : k ≤ b) : f (p*c+k) = S k*E c := by
    have hpartial := sparse_partial_sum p c k N hp.pos (hk.trans_lt hb) (by
      have := Nat.mul_le_mul_left p hc
      dsimp [N]
      omega) w hw
    simp only [f,S,E,hbin c k (hk.trans_lt hb),hN,hpartial,mul_pow,u]
    ring
  have hshort (c : ℕ) (hc : c ≤ a) :
      (∑ k ∈ range (b+1), f (p*c+k)) = (ordinary r b : ZMod p)*E c := by
    have hs : (ordinary r b : ZMod p) = ∑ k ∈ range (b+1), S k := by
      simp only [ordinary,S,Nat.cast_sum,Nat.cast_pow]
    rw [hs,Finset.sum_mul]
    exact sum_congr rfl (fun k hk ↦ hterm c k hc (mem_range_succ_iff.mp hk))
  have hfull (c : ℕ) (hc : c ≤ a) :
      (∑ k ∈ range p, f (p*c+k)) = (ordinary r b : ZMod p)*E c := by
    rw [← hshort c hc]
    symm
    apply sum_subset (range_mono hb)
    intro k hk hn
    have hbk : b < k := by simp only [mem_range] at hn; omega
    simp [f,hbin c k (mem_range.mp hk),Nat.choose_eq_zero_of_lt hbk,zero_pow hr.ne']
  have hd : (∑ k ∈ range (N+1), f k) = ∑ k ∈ range (p*(a+1)), f k := by
    apply sum_subset (range_mono (by dsimp [N]; rw [Nat.mul_succ]; omega))
    intro k _ hk
    have hnk : N < k := by simpa using hk
    simp [f,Nat.choose_eq_zero_of_lt hnk,zero_pow hr.ne']
  have hsum : (∑ k ∈ range (N+1), f k) =
      (ordinary r b : ZMod p)*∑ c ∈ range (a+1), E c := by
    rw [hd,sum_blocks,Finset.mul_sum]
    exact sum_congr rfl (fun c hc ↦ hfull c (mem_range_succ_iff.mp hc))
  change (r : ZMod p)*(∑ k ∈ range (N+1), f k) =
    (ordinary r b : ZMod p)*((r : ZMod p)*∑ c ∈ range (a+1), E c)
  rw [hsum]
  ring

/-- Denominator clearing lifts sparse harmonic contraction to every prime block. -/
theorem harmonicCorrection_digit (p a b r : ℕ) (hp : p.Prime) (hb : b < p)
    (hr : 0 < r) (hl : p ≤ p*a+b) (hu : p*a+b < p^2) :
    padicNorm p ((p:ℚ)*harmonicCorrection r (p*a+b) -
      (ordinary r b : ℚ)*harmonicCorrection r a) < 1 := by
  let : Fact p.Prime := ⟨hp⟩
  let N := p*a+b
  let M := Nat.lcmUpto N
  let D := M/p
  have hM : p*D = M := Nat.mul_div_cancel' (Finset.dvd_lcm (f := id)
    (mem_Icc.mpr ⟨hp.pos,hl⟩ : p ∈ Icc 1 N))
  have hunit : ¬p ∣ D := by
    simpa only [pow_one] using primePower_lcm_unit (a := 1) hp
      (by simpa only [pow_one] using hl) hu
  let w (i : ℕ) : ℤ := (M/(i+1) : ℕ)
  let v (i : ℕ) : ZMod p := (M/(i+1) : ℕ)
  let u (i : ℕ) : ℤ := (D/(i+1) : ℕ)
  have hd (i : ℕ) (hi : i < a) : i+1 ∣ D := by
    apply Nat.dvd_of_mul_dvd_mul_left hp.pos
    rw [hM]
    exact Finset.dvd_lcm (f := id) (mem_Icc.mpr ⟨Nat.mul_pos hp.pos (Nat.succ_pos i),
      (Nat.mul_le_mul_left p hi).trans (Nat.le_add_right _ _)⟩ : p*(i+1) ∈ Icc 1 N)
  have hv : ∀ i < N, ¬p ∣ i+1 → v i = 0 := by
    intro i hi hn
    apply (ZMod.natCast_eq_zero_iff _ _).mpr
    exact primePower_lcm_weight_vanishes (a := 1) hp
      (by simpa only [pow_one] using hl) hi (by simpa only [pow_one] using hn)
  let z := harmonicRow r N w
  let y := harmonicRow r a u
  have hZ : (M:ℚ)*harmonicCorrection r N = z :=
    harmonicRow_clear r N M (fun _ hi ↦ succ_dvd_rowLCM hi)
  have hY : (D:ℚ)*harmonicCorrection r a = y := harmonicRow_clear r a D hd
  have hred : (z : ZMod p) = (ordinary r b : ZMod p)*(y : ZMod p) := by
    have hm : (z : ZMod p) = harmonicRow r N v := by
      simpa only [z,w,v,Int.coe_castRingHom,Int.cast_natCast] using
        harmonicRow_map (Int.castRingHom (ZMod p)) r N w
    rw [hm,harmonic_contraction p a b r hp hb hr v hv]
    congr 1
    rw [show (y : ZMod p) = harmonicRow r a (fun i ↦ (u i : ZMod p)) by
      simpa only [y,Int.coe_castRingHom] using
        harmonicRow_map (Int.castRingHom (ZMod p)) r a u]
    apply harmonicRow_congr
    intro i _
    simp only [v,u,Int.cast_natCast,Nat.sub_add_cancel
      (Nat.mul_pos hp.pos (Nat.succ_pos i)),← hM,Nat.mul_div_mul_left _ _ hp.pos]
  have hdiv : (p:ℤ) ∣ z-(ordinary r b : ℤ)*y := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,Int.cast_mul,
      Int.cast_natCast,sub_eq_zero]
    exact hred
  have h := (padicNorm.int_lt_one_iff _).mpr hdiv
  have he : ((z-(ordinary r b : ℤ)*y : ℤ) : ℚ) =
      (D:ℚ)*((p:ℚ)*harmonicCorrection r N-(ordinary r b : ℚ)*harmonicCorrection r a) := by
    rw [Int.cast_sub,Int.cast_mul,Int.cast_natCast,← hZ,← hY,← hM,Nat.cast_mul]
    ring
  rwa [he,padicNorm.mul,(padicNorm.nat_eq_one_iff _).mpr hunit,one_mul] at h

private theorem harmonic_cleared_norm {p M : ℕ} (hp : p.Prime) (hM : ¬p ∣ M) {x : ℚ}
    (h : ∃ z : ℤ, (M:ℚ)*x=z) : padicNorm p x ≤ 1 := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨z,hz⟩ := h
  have hh := padicNorm.of_int (p := p) z
  rwa [← hz,padicNorm.mul,(padicNorm.nat_eq_one_iff _).mpr hM,one_mul] at hh

theorem harmonicCorrection_before_prime (r p n : ℕ) (hp : p.Prime) (hn : n < p) :
    padicNorm p (harmonicCorrection r n) ≤ 1 := by
  apply harmonic_cleared_norm hp (M := Nat.lcmUpto n)
  · intro hd
    have hh := hp.factorization_pos_of_dvd (Nat.lcmUpto_ne_zero n) hd
    rw [Nat.factorization_lcmUpto n hp,Nat.log_of_lt hn] at hh
    exact hh.false
  · exact harmonicCorrection_integral r n

/-- Harmonic corrections have denominator weight at most one below the square of the prime. -/
theorem harmonicCorrection_small (r p n : ℕ) (hp : p.Prime) (hn : n < p^2) :
    padicNorm p ((p:ℚ)*harmonicCorrection r n) ≤ 1 := by
  let : Fact p.Prime := ⟨hp⟩
  by_cases hb : n < p
  · rw [padicNorm.mul]
    exact mul_le_one₀ (padicNorm.of_nat _) (padicNorm.nonneg _)
      (harmonicCorrection_before_prime r p n hp hb)
  let M := Nat.lcmUpto n
  let D := M/p
  have hpM : p ∣ M := Finset.dvd_lcm (f := id)
    (mem_Icc.mpr ⟨hp.pos,by omega⟩ : p ∈ Icc 1 n)
  have hD : ¬p ∣ D := by
    simpa only [pow_one] using primePower_lcm_unit (a := 1) (N := n) hp
      (by simpa only [pow_one] using le_of_not_gt hb) hn
  apply harmonic_cleared_norm hp hD
  obtain ⟨z,hz⟩ := harmonicCorrection_integral r n
  refine ⟨z,?_⟩
  rw [show (D:ℚ)*((p:ℚ)*harmonicCorrection r n) =
    ((p*D:ℕ):ℚ)*harmonicCorrection r n by push_cast; ring,
    Nat.mul_div_cancel' hpM]
  exact hz

/-- Uniform harmonic Lucas congruence throughout the two-digit region. -/
theorem harmonicCorrection_lucas (r p n : ℕ) (hp : p.Prime) (hr : 0 < r)
    (hn : n < p^2) :
    padicNorm p ((p:ℚ)*harmonicCorrection r n -
      (ordinary r (n%p) : ℚ)*harmonicCorrection r (n/p)) < 1 := by
  let : Fact p.Prime := ⟨hp⟩
  by_cases hb : n < p
  · have hz : harmonicCorrection r 0 = 0 := by simp [harmonicCorrection,harmonicRow]
    rw [Nat.div_eq_of_lt hb,hz,mul_zero,sub_zero,padicNorm.mul]
    exact (mul_le_of_le_one_right (padicNorm.nonneg _)
      (harmonicCorrection_before_prime r p n hp hb)).trans_lt
      (by rw [padicNorm.padicNorm_p_of_prime]; exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt))
  have he : p*(n/p)+n%p=n := Nat.div_add_mod n p
  simpa only [he] using harmonicCorrection_digit p (n/p) (n%p) r hp
    (Nat.mod_lt _ hp.pos) hr (by omega) (by omega)

end
end BinomialPowerSums.Coincident
