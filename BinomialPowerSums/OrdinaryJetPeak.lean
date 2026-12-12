import BinomialPowerSums.SharedPrimeIndependence
import BinomialPowerSums.AperyConstants

/-! # Separating an ordinary companion from its first derivative

Let F be the seed, U the companion of positive index j and G=1/F.
The leading residue of U in the first prime block is proportional to
X^p F. Thus the Euler derivative of G U loses one denominator power
throughout that block. At p the loss is exactly one. These two successive
jumps separate U and its first derivative from all earlier jets.
-/

namespace BinomialPowerSums.PrimeJet.SharedPrime
open PowerSeries Filter Finset Companions AperyConstants
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section

theorem integral_inverse (s : ℕ) :
    ∃ G : ℚ⟦X⟧, F s * G = 1 ∧ ∀ n, ∃ a : ℤ, coeff n G = a := by
  let f := mk fun n => (ordinary (s+1) n : ℤ)
  have hu : IsUnit f := isUnit_iff_constantCoeff.mpr (by simp [f])
  obtain ⟨g,hg⟩ := hu.exists_right_inv
  let φ := PowerSeries.map (Int.castRingHom ℚ)
  have hf : φ f = F s := by ext n; simp [φ,f,F]
  exact ⟨φ g, by rw [← hf, ← map_mul, hg, map_one], fun n => ⟨coeff n g, by simp [φ]⟩⟩

variable {s p j n : ℕ} {G : ℚ⟦X⟧}

private theorem inv_integral (hi : ∀ n, ∃ a : ℤ, coeff n G = a) (p n : ℕ) :
    denExponent p (coeff n G) = 0 := by
  obtain ⟨a,ha⟩ := hi n
  simp [ha,denExponent]

private theorem normal_before (s j : ℕ) (hi : ∀ n, ∃ a : ℤ, coeff n G = a)
    (hp : p.Prime) (hn : n < p) : denExponent p (coeff n (G * U s j)) = 0 := by
  rw [coeff_mul]
  apply Nat.eq_zero_of_le_zero
  apply den_sum
  rintro ⟨a,b⟩ hab
  have h : a+b = n := mem_antidiagonal.mp hab
  refine (den_mul _ _ _).trans ?_
  rw [inv_integral hi, before _ _ hp (by change b < p; omega)]

private theorem normal_peak (hg : F s * G = 1) (hi : ∀ n, ∃ a : ℤ, coeff n G = a)
    (hp : p.Prime) (hu : 2*j-1 < denExponent p (coeff p (U s j))) :
    2*j-1 < denExponent p (coeff p (G * U s j)) := by
  have hc : coeff 0 G = 1 := by
    have h := congrArg constantCoeff hg
    simpa [F, coeff_zero_eq_constantCoeff_apply] using h
  let T (a : ℕ × ℕ) := coeff a.1 G * coeff a.2 (U s j)
  have hmem : (0,p) ∈ antidiagonal p := mem_antidiagonal.mpr (zero_add _)
  have hsum : denExponent p (∑ a ∈ (antidiagonal p).erase (0,p), T a) ≤ 0 := by
    apply den_sum
    rintro ⟨a,b⟩ hab
    obtain ⟨hne,he⟩ := mem_erase.mp hab
    have h : a+b = p := mem_antidiagonal.mp he
    have hb : b < p := by
      by_contra! hb
      exact hne (Prod.ext (by dsimp; omega) (by dsimp; omega))
    exact (den_mul p (coeff a G) (coeff b (U s j))).trans
      (by rw [inv_integral hi,before _ _ hp hb])
  have ht : 2*j-1 < denExponent p (T (0,p)) := by simpa [T,hc] using hu
  rw [coeff_mul]
  change _ < denExponent p (∑ a ∈ antidiagonal p, T a)
  rw [← sum_erase_add _ T hmem, denExponent_add_eq p (hsum.trans_lt ((Nat.zero_le _).trans_lt ht))]
  exact ht

/-- The residue of the normalized companion is supported at p in the
entire first block. -/
private theorem normal_residue (hg : F s * G = 1) (hi : ∀ n, ∃ a : ℤ, coeff n G = a)
    (hp : p.Prime) (ho : 2 < p) (hj : 0 < j) (hn : n < 2*p) :
    padicNorm p ((2*(p:ℚ))^(2*j) * coeff n (G * U s j) -
      (first s j : ℚ) * (if n = p then 1 else 0)) < 1 := by
  let : Fact p.Prime := ⟨hp⟩
  have h : padicNorm p (coeff n (G * error s j p)) < 1 := by
    rw [coeff_mul]
    apply padicNorm.sum_lt' _ zero_lt_one
    rintro ⟨a,b⟩ hab
    have he : a+b = n := mem_antidiagonal.mp hab
    obtain ⟨z,hz⟩ := hi a
    simp only [hz,padicNorm.mul]
    exact (mul_le_of_le_one_left (padicNorm.nonneg _) (padicNorm.of_int _)).trans_lt
      (error_small s hp ho hj (by omega))
  have he : G * error s j p = C ((2*(p:ℚ))^(2*j)) * (G*U s j) -
      (C (first s j : ℚ) * X^p + C (correction s j) * (X^(2*p) * G)) := by
    unfold error
    rw [mul_sub,mul_add,show G * (C (first s j : ℚ) * (X^p * F s)) =
      C (first s j : ℚ) * X^p * (F s * G) by ring,hg]
    ring
  rw [he,map_sub,map_add,coeff_C_mul,coeff_C_mul,coeff_C_mul,coeff_X_pow,coeff_X_pow_mul',
    if_neg (by omega : ¬ 2*p ≤ n),mul_zero,add_zero] at h
  exact h

def normalEuler (G : ℚ⟦X⟧) (s j : ℕ) := euler (G * U s j)

theorem normal_jump (hg : F s * G = 1) (hi : ∀ n, ∃ a : ℤ, coeff n G = a) (hj : 0 < j) :
    Jump id (2*(j-1)) (normalEuler G s j) := by
  filter_upwards [U_jump s hj] with p hu hp
  constructor
  · intro n hn
    rw [normalEuler, coeff_euler]
    exact Nat.eq_zero_of_le_zero ((den_mul p _ _).trans
      (by rw [normal_before s j hi hp hn]; simp [denExponent]))
  · have h := normal_peak hg hi hp (hu hp).2
    have hh := den_mul p ((p:ℚ)⁻¹) (coeff p (normalEuler G s j))
    have he : (p:ℚ)⁻¹ * coeff p (normalEuler G s j) = coeff p (G * U s j) := by
      rw [normalEuler,coeff_euler, inv_mul_cancel_left₀ (by exact_mod_cast hp.ne_zero)]
    have hv : denExponent p ((p:ℚ)⁻¹) = 1 := by
      unfold denExponent
      rw [Rat.den_inv_of_ne_zero (by exact_mod_cast hp.ne_zero), Rat.num_natCast,
        Int.natAbs_natCast,hp.factorization_self]
    rw [he,hv] at hh
    simp only [id]
    omega

theorem normal_supported (hg : F s * G = 1) (hi : ∀ n, ∃ a : ℤ, coeff n G = a)
    (hj : 0 < j) : normalEuler G s j ∈ rationalRing id (2*j-1) := by
  intro d
  filter_upwards [eventually_gt_atTop 2,normal_jump hg hi hj] with p ho hm hp hd n hn
  simp only [id] at hd hn ⊢
  unfold allowance
  split
  · exact ((hm hp).1 n (by simp only [id]; omega)).le
  rw [normalEuler, coeff_euler]
  by_cases he : n = p
  · subst n
    have he := scale_lt hp ho hj ((p:ℚ) * coeff p (G * U s j))
    suffices hh : padicNorm p ((2*(p:ℚ))^(2*j) * ((p:ℚ) * coeff p (G * U s j))) < 1 by
      exact Nat.le_sub_one_of_lt (he.mp hh)
    let : Fact p.Prime := ⟨hp⟩
    rw [mul_left_comm, padicNorm.mul, padicNorm.padicNorm_p_of_prime]
    apply lt_of_le_of_lt (mul_le_of_le_one_right (by positivity) ?_)
    · exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)
    have hv := normal_residue hg hi hp ho hj (by omega : p < 2*p)
    rw [if_pos rfl, mul_one] at hv
    have hx := (padicNorm.nonarchimedean (p:=p) (r:=(first s j:ℚ))
      (q:=(2*(p:ℚ))^(2*j)*coeff p (G * U s j) - (first s j:ℚ))).trans
      (max_le hv.le (padicNorm.of_nat _))
    rwa [sub_add_cancel] at hx
  · apply (den_mul p _ _).trans
    have h := normal_residue hg hi hp ho hj (by omega : n < 2*p)
    rw [if_neg he,mul_zero,sub_zero,scale_lt hp ho hj] at h
    rw [show denExponent p (n:ℚ) = 0 by simp [denExponent]]
    omega

end
end BinomialPowerSums.PrimeJet.SharedPrime
