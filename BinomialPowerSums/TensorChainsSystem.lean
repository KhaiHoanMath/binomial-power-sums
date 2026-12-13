import BinomialPowerSums.TensorChainsRank
import BinomialPowerSums.Basic

/-! # The tensor differential equation at the level of coefficients

Working with the restored coefficients from the outset avoids dividing by
factorials. The two edge identities use the two ways to remove a factor
from an entry of Pascal's triangle.
-/

namespace BinomialPowerSums.TensorChains

open Finset Module
noncomputable section

variable {K : Type*} [Field K] {r : ℕ}

/-- Restored moments for arbitrary exponents on the two factors. -/
def moment (ε : K) (r n a b : ℕ) :=
  ∑ k ∈ range (n + 1), ε ^ k * (n.choose k : K) ^ r * ((n-k : ℕ) : K) ^ a * (k : K) ^ b

theorem moment_step (ε : K) (r n a b : ℕ) :
    (n : K) * moment ε r n a b =
      moment ε r n (a+1) b + moment ε r n a (b+1) := by
  unfold moment
  rw [mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro k hk
  have hkn := Nat.le_of_lt_succ (mem_range.mp hk)
  rw [Nat.cast_sub hkn, pow_succ, pow_succ (k : K)]
  ring

theorem moment_left (ε : K) (hr : 0 < r) (n b : ℕ) :
    moment ε r (n+1) r b = ((n : K) + 1) ^ r * moment ε r n 0 b := by
  unfold moment
  rw [sum_range_succ, mul_sum]
  simp only [Nat.sub_self, Nat.cast_zero, zero_pow hr.ne', mul_zero, zero_mul, add_zero]
  apply sum_congr rfl
  intro k _
  have h : ((n+1).choose k : K) * ((n+1-k : ℕ) : K) = (n.choose k : K) * (n+1) := by
    rw [← Nat.cast_mul, ← Nat.choose_mul_succ_eq, Nat.cast_mul, Nat.cast_succ]
  rw [mul_assoc (ε ^ k), ← mul_pow, h, mul_pow, pow_zero]
  ring

theorem moment_right (ε : K) (hr : 0 < r) (n a : ℕ) :
    moment ε r (n+1) a r = ((n : K) + 1) ^ r * (ε * moment ε r n a 0) := by
  unfold moment
  rw [sum_range_succ', mul_sum, mul_sum]
  simp only [Nat.cast_zero, zero_pow hr.ne', mul_zero, add_zero]
  apply sum_congr rfl
  intro k _
  have h : ((n+1).choose (k+1) : K) * ((k+1 : ℕ) : K) = ((n : K)+1) * (n.choose k : K) := by
    rw [← Nat.cast_mul, ← Nat.add_one_mul_choose_eq, Nat.cast_mul, Nat.cast_succ]
  rw [mul_right_comm _ _ (((k+1 : ℕ) : K) ^ r), mul_assoc (ε ^ (k+1)), ← mul_pow, h, mul_pow,
    pow_zero, pow_succ ε, Nat.add_sub_add_right]
  ring

/-- The array `U_n` of factorial-restored coefficients of the tensor product. -/
def moments (ε : K) (r n : ℕ) : Space K r := fun a b ↦ moment ε r n a.val b.val

theorem moments_zero (ε : K) [NeZero r] : moments ε r 0 = bottom K (0 : Fin r) := by
  ext a b
  by_cases ha : a.val = 0 <;> by_cases hb : b.val = 0 <;>
    simp [moments, moment, bottom, ha, hb, zero_pow]

/-- The wrap-around operator `B`: the last row reads the first row, the
last column reads `ε` times the first column. -/
def wrap (ε : K) (r : ℕ) [NeZero r] : End K (Space K r) where
  toFun v a b := (if a.val+1 = r then v 0 b else 0) +
    (if b.val+1 = r then ε * v a 0 else 0)
  map_add' x y := by ext; simp only [Pi.add_apply]; split_ifs <;> ring
  map_smul' c x := by
    ext
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
    split_ifs <;> ring

/-- Coefficient of `x^(n+1)` in `(δ-A)U = δ^r(xBU)`. -/
theorem moments_step (ε : K) (r n : ℕ) [NeZero r] :
    ((n : K)+1) • moments ε r (n+1) =
      lower K r (moments ε r (n+1)) + ((n : K)+1)^r • wrap ε r (moments ε r n) := by
  ext a b
  have hr := Nat.pos_of_ne_zero (NeZero.ne r)
  rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, Pi.add_apply, Pi.add_apply,
    lower_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul]
  change ((n : K)+1) * moment ε r (n+1) a.val b.val = _ +
    ((n : K)+1)^r * ((if a.val+1 = r then moment ε r n 0 b.val else 0) +
    (if b.val+1 = r then ε * moment ε r n a.val 0 else 0))
  rw [← Nat.cast_succ, moment_step, Nat.cast_succ]
  simp only [moments]
  by_cases ha : a.val + 1 < r
  · rw [dif_pos ha, if_neg ha.ne]
    by_cases hb : b.val + 1 < r
    · rw [dif_pos hb, if_neg hb.ne, add_zero, mul_zero, add_zero]
    · have hbe : b.val + 1 = r := by omega
      rw [dif_neg hb, if_pos hbe, hbe, moment_right ε hr, add_zero, zero_add]
  · have hae : a.val + 1 = r := by omega
    rw [dif_neg ha, if_pos hae, hae, moment_left ε hr]
    by_cases hb : b.val + 1 < r
    · rw [dif_pos hb, if_neg hb.ne, add_zero, zero_add, add_comm]
    · have hbe : b.val + 1 = r := by omega
      rw [dif_neg hb, if_pos hbe, hbe, moment_right ε hr, zero_add, zero_add, mul_add]

end
end BinomialPowerSums.TensorChains

/-! # The restored differential system on the image of a power

For coefficient arrays `U`, let `W` be obtained by subtracting the divided
difference of `T^r` evaluated at the Euler operator and the lowering map.
The coefficient equation for `W` and the inclusion in the image of the
`r`-th power use only finite sums, even in the constant term.
-/

namespace BinomialPowerSums.TensorChains

open Finset Module
noncomputable section

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V] {r : ℕ}

private def correction (A : End K V) (t : K) (b : V) (p : ℕ) :=
  ∑ i ∈ range p, t ^ (p-1-i) • ((A ^ i) b)

private theorem correction_succ (A : End K V) (t : K) (b : V) (p : ℕ) :
    correction A t b (p+1) = t ^ p • b + A (correction A t b p) := by
  unfold correction
  rw [sum_range_succ', map_sum, add_comm]
  simp only [Nat.add_sub_cancel, Nat.sub_zero, pow_zero, End.one_apply]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [show p - (i+1) = p - 1 - i by omega, map_smul, pow_succ', End.mul_apply]

private theorem correction_step (A : End K V) (t : K) (b : V) (p : ℕ) :
    t • correction A t b p - A (correction A t b p) = t^p • b - (A^p) b := by
  induction p with
  | zero => simp [correction]
  | succ p ih =>
    rw [correction_succ, smul_add, map_add, ← map_smul, pow_succ' t, mul_smul,
      pow_succ' A, End.mul_apply]
    have hc := congrArg A ih
    rw [map_sub, map_sub] at hc
    rw [sub_eq_iff_eq_add.mp hc]
    abel

private theorem mem_range_of_eq (A : End K V) {t : K} (ht : t ≠ 0) (b w : V)
    (h : t • w = A w + (A ^ r) b) : w ∈ LinearMap.range (A ^ r) := by
  have hc (p : ℕ) : ∃ v, t ^ p • w = (A ^ p) w + (A ^ r) v := by
    induction p with
    | zero => exact ⟨0, by simp⟩
    | succ p ih =>
      obtain ⟨v, hv⟩ := ih
      refine ⟨(A ^ p) b + t • v, ?_⟩
      have hc : (A ^ p) ((A ^ r) b) = (A ^ r) ((A ^ p) b) := by
        rw [← End.mul_apply, ← End.mul_apply, ← pow_add, ← pow_add, Nat.add_comm]
      rw [pow_succ' t, mul_smul, hv, smul_add, ← map_smul, h, map_add, hc,
        pow_succ A, End.mul_apply, map_add, map_smul, add_assoc]
  obtain ⟨v, hv⟩ := hc r
  apply ((LinearMap.range (A ^ r)).smul_mem_iff (pow_ne_zero r ht)).mp
  exact ⟨w+v, by rw [map_add, hv]⟩

/-- Coefficients of the modified vector `W` of §9. -/
def reduced (ε : K) (r : ℕ) [NeZero r] : ℕ → Space K r
  | 0 => moments ε r 0
  | n+1 => moments ε r (n+1) -
    correction (lower K r) ((n : K)+1) (wrap ε r (moments ε r n)) r

/-- The closed Euler equation at every strictly positive index. -/
theorem reduced_step (ε : K) (r n : ℕ) [NeZero r] :
    ((n : K) + 1) • reduced ε r (n+1) =
      lower K r (reduced ε r (n+1)) + (lower K r ^ r) (wrap ε r (moments ε r n)) := by
  rw [reduced, smul_sub, map_sub, moments_step,
    sub_eq_iff_eq_add.mp (correction_step (lower K r) ((n : K)+1) (wrap ε r (moments ε r n)) r)]
  abel

variable [CharZero K]

/-- All coefficients of `W`, including the constant, belong to `im A^r`. -/
theorem reduced_mem_range (ε : K) (r n : ℕ) [NeZero r] (hr : 2 ≤ r) :
    reduced ε r n ∈ LinearMap.range (lower K r ^ r) := by
  cases n with
  | zero =>
    rw [reduced, moments_zero]
    have hl : r < len (0 : Fin r) := by simp only [len, Fin.val_zero]; omega
    obtain ⟨c, hc, he⟩ := lower_chain_top K (0 : Fin r) r hl
    apply ((LinearMap.range (lower K r ^ r)).smul_mem_iff hc).mp
    exact ⟨_, he⟩
  | succ n =>
    apply mem_range_of_eq (lower K r) _ _ _ (reduced_step ε r n)
    rw [← Nat.cast_succ]
    exact Nat.cast_ne_zero.mpr (by omega)


/-- Projection to coordinates of degree at most `r-1`. -/
def clip (K : Type*) [Field K] (r : ℕ) : End K (Space K r) where
  toFun v a b := if a.val + b.val < r then v a b else 0
  map_add' x y := by ext; simp only [Pi.add_apply]; split <;> simp
  map_smul' c x := by
    ext
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
    split <;> simp

omit [CharZero K] in
theorem clip_apply (v : Space K r) (a b : Fin r) :
    clip K r v a b = if a.val+b.val < r then v a b else 0 := rfl

omit [CharZero K] in
private theorem lower_zero_high (v : Space K r) (i : ℕ) (a b : Fin r)
    (h : 2*r-2 < a.val + b.val + i) :
    ((lower K r ^ i) v) a b = 0 := by
  induction i generalizing a b with
  | zero => omega
  | succ i ih =>
    rw [pow_succ', End.mul_apply, lower_apply]
    refine (congrArg₂ (· + ·) ?_ ?_).trans (add_zero (0 : K))
    · split
      · exact ih _ _ (by dsimp; omega)
      · rfl
    · split
      · exact ih _ _ (by dsimp; omega)
      · rfl

omit [CharZero K] in
theorem clip_range (v : Space K r) (hv : v ∈ LinearMap.range (lower K r ^ r)) :
    clip K r v = v := by
  obtain ⟨x,rfl⟩ := hv
  ext a b
  rw [clip_apply]
  split
  · rfl
  · exact (lower_zero_high x r a b (by omega)).symm

omit [CharZero K] in
private theorem lower_power_eq (v w : Space K r) (i : ℕ) (a b : Fin r)
    (h : ∀ c d : Fin r, c.val+d.val = a.val+b.val+i → v c d = w c d) :
    ((lower K r ^ i) v) a b = ((lower K r ^ i) w) a b := by
  induction i generalizing a b with
  | zero => exact h _ _ rfl
  | succ i ih =>
    rw [pow_succ', End.mul_apply, End.mul_apply, lower_apply, lower_apply]
    congr 1
    · split
      · apply ih
        intro c d he
        exact h c d (by dsimp at he; omega)
      · rfl
    · split
      · apply ih
        intro c d he
        exact h c d (by dsimp at he; omega)
      · rfl

omit [CharZero K] in
private theorem clip_wrap_eq [NeZero r] (ε : K) (i : ℕ) (v w : Space K r)
    (h : ∀ a b : Fin r, a.val + b.val ≤ i → v a b = w a b) :
    clip K r ((lower K r ^ i) (wrap ε r v)) =
      clip K r ((lower K r ^ i) (wrap ε r w)) := by
  ext a b
  rw [clip_apply, clip_apply]
  split
  · apply lower_power_eq
    intro c d he
    change (if c.val+1 = r then v 0 d else 0) + (if d.val+1 = r then ε * v c 0 else 0) =
      (if c.val+1 = r then w 0 d else 0) + (if d.val+1 = r then ε * w c 0 else 0)
    congr 1
    · split
      · exact h 0 d (by simp only [Fin.val_zero]; omega)
      · rfl
    · split
      · rw [h c 0 (by simp only [Fin.val_zero]; omega)]
      · rfl
  · rfl

omit [CharZero K] in
private theorem lower_moments_low (ε : K) (n : ℕ) (a b : Fin r)
    (h : a.val + b.val + 1 < r) :
    lower K r (moments ε r n) a b = (n : K) * moments ε r n a b := by
  have ha : a.val + 1 < r := by omega
  have hb : b.val + 1 < r := by omega
  rw [lower_apply, dif_pos ha, dif_pos hb]
  exact (moment_step ε r n a.val b.val).symm

omit [CharZero K] in
private theorem shifted_moments_low (ε : K) (n s : ℕ) (a b : Fin r)
    (h : a.val + b.val + s < r) :
    (((1 + lower K r) ^ s) (clip K r (moments ε r n))) a b =
      ((n : K) + 1) ^ s * moments ε r n a b := by
  induction s generalizing a b with
  | zero =>
    rw [pow_zero, End.one_apply, clip_apply, if_pos (by omega), pow_zero, one_mul]
  | succ s ih =>
    let M := moments ε r n
    let Y := ((1 + lower K r) ^ s) (clip K r M)
    let t := ((n : K) + 1) ^ s
    have hl : lower K r Y a b = lower K r (t • M) a b := by
      rw [lower_apply, lower_apply]
      congr 1
      · split
        · exact ih _ _ (by dsimp; omega)
        · rfl
      · split
        · exact ih _ _ (by dsimp; omega)
        · rfl
    rw [pow_succ', End.mul_apply, LinearMap.add_apply, End.one_apply, Pi.add_apply,
      Pi.add_apply, ih a b (by omega), hl, map_smul]
    change _ + t * lower K r (moments ε r n) a b = _
    rw [lower_moments_low ε n a b (by omega), pow_succ]
    unfold t
    ring

/-- The constant endomorphism `C` of §9, extended to the ambient array space. -/
def transfer (ε : K) (r : ℕ) [NeZero r] : End K (Space K r) :=
  ∑ i ∈ range r, clip K r * lower K r ^ i * wrap ε r * (1 + lower K r) ^ (r-1-i)

/-- Coefficient identity `W = (I-xC)PU` for positive indices. -/
theorem reduced_transfer (ε : K) (r n : ℕ) [NeZero r] (hr : 2 ≤ r) :
    reduced ε r (n+1) = clip K r (moments ε r (n+1)) -
      transfer ε r (clip K r (moments ε r n)) := by
  rw [← clip_range _ (reduced_mem_range ε r (n+1) hr), reduced, map_sub]
  congr 1
  rw [correction, map_sum, transfer, LinearMap.sum_apply]
  apply sum_congr rfl
  intro i hi
  have hi' := mem_range.mp hi
  rw [End.mul_apply, End.mul_apply, End.mul_apply, ← map_smul, ← map_smul]
  apply clip_wrap_eq
  intro a b hab
  exact (shifted_moments_low ε n (r-1-i) a b (by omega)).symm

end
end BinomialPowerSums.TensorChains

/-! # The ordinary and normalized alternating coefficient arrays

The two factorial-restored products recover exactly the original sequences.
For the ordinary sign both the original and reduced arrays are symmetric.
-/

namespace BinomialPowerSums.TensorChains

open Finset Module
noncomputable section

variable {K : Type*} [Field K] {r : ℕ}

/-- The zeroth coordinate for the positive sign is the ordinary seed. -/
theorem ordinary_entry (K : Type*) [Field K] (r n : ℕ) [NeZero r] :
    moments (1 : K) r n 0 0 = (ordinary r n : K) := by
  simp [moments, moment, ordinary]

/-- The even coefficients of the second product are the normalized alternating
seed with `z = -x²`. -/
theorem alternating_even_entry (K : Type*) [Field K] (r n : ℕ) [NeZero r] :
    moments (-1 : K) r (2*n) 0 0 = (-1 : K)^n * (alternating r n : K) := by
  simp only [moments, moment, Fin.val_zero, pow_zero, mul_one, alternating, Int.cast_mul,
    Int.cast_sum, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast]
  rw [← mul_assoc, ← pow_add, (show Even (n+n) from ⟨n, rfl⟩).neg_one_pow, one_mul]

private theorem moment_reflect {ε : K} (he : ε^2 = 1) (r n a b : ℕ) :
    moment ε r n a b = ε^n * moment ε r n b a := by
  unfold moment
  rw [mul_sum]
  conv_rhs => rw [← sum_range_reflect]
  apply sum_congr rfl
  intro k hk
  have h := Nat.le_of_lt_succ (mem_range.mp hk)
  have hp : ε^n * ε^(n-k) = ε^k := by
    rw [← pow_add, show n + (n-k) = k + 2*(n-k) by omega, pow_add, pow_mul, he, one_pow, mul_one]
  rw [Nat.add_sub_cancel, Nat.choose_symm h, Nat.sub_sub_self h]
  rw [← mul_assoc, ← mul_assoc, ← mul_assoc, hp]
  ring

/-- The second product has no odd coefficients. -/
theorem alternating_odd_entry (K : Type*) [Field K] [CharZero K] (r n : ℕ) [NeZero r] :
    moments (-1 : K) r (2*n+1) 0 0 = 0 := by
  have h := moment_reflect (ε := (-1 : K)) (by simp) r (2*n+1) 0 0
  rw [(show Odd (2*n+1) from ⟨n, rfl⟩).neg_one_pow, neg_one_mul] at h
  exact CharZero.eq_neg_self_iff.mp h

private theorem swap_lower (v : Space K r) (i : ℕ) :
    swap K r ((lower K r ^ i) v) = (lower K r ^ i) (swap K r v) := by
  have hc (w : Space K r) : swap K r (lower K r w) = lower K r (swap K r w) := by
    ext a b
    exact add_comm _ _
  induction i with
  | zero => simp
  | succ i ih => rw [pow_succ', End.mul_apply, hc, ih, End.mul_apply]

private theorem swap_moments (r n : ℕ) :
    swap K r (moments 1 r n) = moments 1 r n := by
  ext a b
  change moment (1 : K) r n b.val a.val = moment (1 : K) r n a.val b.val
  simpa using moment_reflect (ε := (1 : K)) (by simp) r n b.val a.val

private theorem swap_wrap [NeZero r] (v : Space K r) :
    swap K r (wrap 1 r v) = wrap 1 r (swap K r v) := by
  ext a b
  simp [swap, wrap, add_comm]

/-- Symmetry of every coefficient of the ordinary reduced vector. -/
theorem swap_reduced (r n : ℕ) [NeZero r] :
    swap K r (reduced 1 r n) = reduced 1 r n := by
  cases n with
  | zero => rw [reduced, swap_moments]
  | succ n =>
    rw [reduced, map_sub, swap_moments]
    congr 1
    unfold correction
    rw [map_sum]
    apply sum_congr rfl
    intro i _
    rw [map_smul, swap_lower, swap_wrap, swap_moments]

/-- The ordinary reduced coefficient lands in the image of the symmetric
square. Symmetrizing a preimage preserves its image. -/
theorem reduced_mem_symmetric_image (K : Type*) [Field K] [CharZero K]
    (r n : ℕ) [NeZero r] (hr : 2 ≤ r) :
    reduced (1 : K) r n ∈ Submodule.map (lower K r ^ r) (symmetric K r) := by
  obtain ⟨v,hv⟩ := reduced_mem_range (1 : K) r n hr
  refine ⟨(2 : K)⁻¹ • (v + swap K r v), ?_, ?_⟩
  · change (2 : K)⁻¹ • (v + swap K r v) ∈ symmetric K r
    rw [mem_symmetric]
    intro a b
    simp [swap, add_comm]
  · rw [map_smul, map_add, ← swap_lower, hv, swap_reduced, ← two_smul K, inv_smul_smul₀ (by norm_num)]

end
end BinomialPowerSums.TensorChains
