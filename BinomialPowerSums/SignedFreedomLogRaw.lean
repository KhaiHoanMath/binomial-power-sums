import BinomialPowerSums.SignedFreedomLogDigits

/-!
# High digits of the signed harmonic correction

The sparse scaled weight at `p*i` contracts to the weight at `i`.
Lucas splitting kills all binomial terms involving a borrow, so the
complementary index contracts to the complementary high digit.
-/

namespace BinomialPowerSums.SignedFreedom.Digits

open Finset Filter PowerSeries Companions LucasRelations ArithmeticTransfer Coincident
open scoped PowerSeries
noncomputable section

/-- The entire harmonic row contracts to its high digit for sparse weights. -/
private theorem signed_contraction (p a b r : ℕ) (hp : p.Prime) (ho : Odd p) (hb : b < p) (hr : 0 < r)
    (w : ℕ → ZMod p) (hw : ∀ i < p*a+b, ¬p ∣ i+1 → w i=0) :
    harmonic r (p*a+b) (fun _ ↦ p*a+b) w = (signedRow r b : ZMod p) *
      harmonic r a (fun _ ↦ a) (fun i ↦ w (p*(i+1)-1)) := by
  let N := p*a+b
  let u (i : ℕ) := w (p*(i+1)-1)
  let f (k : ℕ) : ZMod p := (-1:ZMod p)^k * (N.choose k : ZMod p)^r *
    (r * ((∑ i ∈ range N, w i)-∑ i ∈ range (N-k), w i))
  let E (c : ℕ) : ZMod p := (-1:ZMod p)^c * (a.choose c : ZMod p)^r *
    (r * ((∑ i ∈ range a, u i)-∑ i ∈ range (a-c), u i))
  let S (k : ℕ) : ZMod p := (-1:ZMod p)^k * (b.choose k : ZMod p)^r
  have hbin (c k : ℕ) (hk : k < p) :
      (N.choose (p*c+k) : ZMod p) = (b.choose k : ZMod p)*(a.choose c : ZMod p) := by
    simpa only [N,pow_one] using
      choose_primePower_blocks p 1 a c b k hp (by simpa) (by simpa)
  have hN : (∑ i ∈ range N, w i) = ∑ i ∈ range a, u i :=
    sparse_partial_sum p a b N hp.pos hb le_rfl w hw
  have hterm (c k : ℕ) (hc : c ≤ a) (hk : k ≤ b) : f (p*c+k) = S k*E c := by
    have hsub : N-(p*c+k) = p*(a-c)+(b-k) := by
      dsimp [N]
      rw [Nat.mul_sub]
      have := Nat.mul_le_mul_left p hc
      omega
    have hpartial := sparse_partial_sum p (a-c) (b-k) N hp.pos (by omega) (by omega) w hw
    simp only [f,S,E,hbin c k (hk.trans_lt hb),hN,hsub,hpartial,mul_pow,u,pow_add,pow_mul,
      ho.neg_one_pow]
    ring
  have hshort (c : ℕ) (hc : c ≤ a) :
      (∑ k ∈ range (b+1), f (p*c+k)) = (signedRow r b : ZMod p)*E c := by
    have hs : (signedRow r b : ZMod p) = ∑ k ∈ range (b+1), S k := by
      simp [signedRow,S]
    rw [hs,Finset.sum_mul]
    exact sum_congr rfl (fun k hk ↦ hterm c k hc (mem_range_succ_iff.mp hk))
  have hfull (c : ℕ) (hc : c ≤ a) :
      (∑ k ∈ range p, f (p*c+k)) = (signedRow r b : ZMod p)*E c := by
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
      (signedRow r b : ZMod p)*∑ c ∈ range (a+1), E c := by
    rw [hd,sum_blocks,Finset.mul_sum]
    exact sum_congr rfl (fun c hc ↦ hfull c (mem_range_succ_iff.mp hc))
  exact hsum

private theorem clear (r n M : ℕ) (h : ∀ i < n, i+1 ∣ M) :
    (M:ℚ)*evenH r n =
      (harmonic r n (fun _ ↦ n) (fun i ↦ ((M/(i+1):ℕ):ℤ)) : ℤ) := by
  have hm := harmonic_map r n (fun _ ↦ n) (fun i ↦ ((M/(i+1):ℕ):ℤ)) (Int.castRingHom ℚ)
  simp only [Int.coe_castRingHom, Int.cast_natCast] at hm
  rw [hm,evenH,← harmonic_scale]
  apply harmonic_congr r n _ (fun _ _ ↦ le_rfl)
  intro i hi
  apply mul_right_cancel₀ (show ((i+1:ℕ):ℚ) ≠ 0 by positivity)
  rw [reciprocalWeight,mul_assoc, inv_mul_cancel₀ (by positivity), mul_one, ← Nat.cast_mul,
    Nat.div_mul_cancel (h i hi)]

/-- Denominator clearing lifts sparse harmonic contraction to every prime block. -/
theorem evenH_digit (p a b r : ℕ) (hp : p.Prime) (ho : Odd p) (hb : b < p)
    (hr : 0 < r) (hl : p ≤ p*a+b) (hu : p*a+b < p^2) :
    padicNorm p ((p:ℚ)*evenH r (p*a+b) -
      (signedRow r b : ℚ)*evenH r a) < 1 := by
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
  let z := harmonic r N (fun _ ↦ N) w
  let y := harmonic r a (fun _ ↦ a) u
  have hZ : (M:ℚ)*evenH r N = z :=
    clear r N M (fun _ hi ↦ succ_dvd_rowLCM hi)
  have hY : (D:ℚ)*evenH r a = y := clear r a D hd
  have hred : (z : ZMod p) = (signedRow r b : ZMod p)*(y : ZMod p) := by
    have hm : (z : ZMod p) = harmonic r N (fun _ ↦ N) v := by
      simpa only [z,w,v,Int.coe_castRingHom,Int.cast_natCast] using
        harmonic_map r N (fun _ ↦ N) w (Int.castRingHom (ZMod p))
    rw [hm,signed_contraction p a b r hp ho hb hr v hv]
    congr 1
    rw [show (y : ZMod p) = harmonic r a (fun _ ↦ a) (fun i ↦ (u i : ZMod p)) by
      simpa only [y,Int.coe_castRingHom] using
        harmonic_map r a (fun _ ↦ a) u (Int.castRingHom (ZMod p))]
    apply harmonic_congr r a _ (fun _ _ ↦ le_rfl)
    intro i _
    simp only [v,u,Int.cast_natCast,Nat.sub_add_cancel
      (Nat.mul_pos hp.pos (Nat.succ_pos i)),← hM,Nat.mul_div_mul_left _ _ hp.pos]
  have hdiv : (p:ℤ) ∣ z-(signedRow r b : ℤ)*y := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,Int.cast_mul,
      sub_eq_zero]
    exact hred
  have h := (padicNorm.int_lt_one_iff _).mpr hdiv
  have he : ((z-(signedRow r b : ℤ)*y : ℤ) : ℚ) =
      (D:ℚ)*((p:ℚ)*evenH r N-(signedRow r b : ℚ)*evenH r a) := by
    rw [Int.cast_sub,Int.cast_mul,← hZ,← hY,← hM,Nat.cast_mul]
    ring
  rwa [he,padicNorm.mul,(padicNorm.nat_eq_one_iff _).mpr hunit,one_mul] at h

theorem evenH_before (r p n : ℕ) (hp : p.Prime) (hn : n < p) :
    padicNorm p (evenH r n) ≤ 1 := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨z,hz,_⟩ := lift_correction hp hn r (fun _ => n) (fun _ _ => le_rfl)
  have h := padicNorm.of_int (p:=p) z
  rw [← hz,padicNorm.mul,(padicNorm.nat_eq_one_iff _).mpr (OrdinarySquare.den_unit hp),
    one_mul] at h
  exact h

theorem evenH_lucas (r p n : ℕ) (hp : p.Prime) (ho : Odd p) (hr : 0 < r) (hn : n < p^2) :
    padicNorm p ((p:ℚ)*evenH r n -
      (signedRow r (n%p) : ℚ)*evenH r (n/p)) < 1 := by
  let : Fact p.Prime := ⟨hp⟩
  by_cases hb : n < p
  · have hz : evenH r 0 = 0 := by simp [evenH,harmonic]
    rw [Nat.div_eq_of_lt hb,hz,mul_zero,sub_zero,padicNorm.mul]
    exact (mul_le_of_le_one_right (padicNorm.nonneg _)
      (evenH_before r p n hp hb)).trans_lt (padicNorm.padicNorm_p_lt_one hp.one_lt)
  have he : p*(n/p)+n%p=n := Nat.div_add_mod n p
  simpa only [he] using evenH_digit p (n/p) (n%p) r hp ho
    (Nat.mod_lt _ hp.pos) hr (by omega) (by omega)

end
end BinomialPowerSums.SignedFreedom.Digits
