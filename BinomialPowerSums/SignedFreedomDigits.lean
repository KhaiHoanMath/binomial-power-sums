import BinomialPowerSums.OrdinarySecondDigit
import BinomialPowerSums.CoincidentSignedHalfDigits

/-!
# The signed digit correction with both parities

The first-order correction to a signed row includes an insertion of
`t-k` in the high digit. We keep it in every degree. It accounts for the
carry between odd half-blocks on return to the original variable.
-/

namespace BinomialPowerSums.SignedFreedom.Digits

open PowerSeries Finset Companions Companions.OddBlocks Coincident Coincident.OrdinarySquare
open scoped PowerSeries
noncomputable section
set_option maxHeartbeats 500000

variable {K L : Type*} [CommRing K] [CommRing L] {p n : ℕ}

/-- The unsigned harmonic increment and its antisymmetric partner are
obtained by the choices `m = n` and `m = k`, respectively. -/
def harmonic (r n : ℕ) (m : ℕ → ℕ) (w : ℕ → K) : K :=
  ∑ k ∈ range (n+1), (-1:K)^k * (n.choose k:K)^r *
    (r * ((∑ i ∈ range (m k), w i) - ∑ i ∈ range (n-k), w i))

def markedRow (r n : ℕ) (D : K) (w : ℕ → K) : K⟦X⟧ :=
  ∑ k ∈ range (n+1), (C D * X - C (k:K)) *
    ((((-1:ℤ)^k * (n.choose k:ℤ)^r : ℤ) : K⟦X⟧) *
      (side w k * side (fun h => -w h) (n-k))^r)

theorem harmonic_map (r n : ℕ) (m : ℕ → ℕ) (w : ℕ → K) (φ : K →+* L) :
    φ (harmonic r n m w) = harmonic r n m (fun i => φ (w i)) := by
  simp only [harmonic,map_sum,map_mul,map_neg,map_one,map_pow,map_natCast,map_sub]

theorem marked_map (r n : ℕ) (D : K) (w : ℕ → K) (φ : K →+* L) :
    map φ (markedRow r n D w) = markedRow r n (φ D) (fun i => φ (w i)) := by
  simp [markedRow,side,map_geometric]

theorem marked_rescale (r n : ℕ) (D : K) (w : ℕ → K) :
    rescale D (markedRow r n 1 w) = markedRow r n D (fun i => D * w i) := by
  simp [markedRow,side,rescale_geometric]

private theorem side_congr (u v : ℕ → K) (h : ∀ i < n, u i = v i) :
    side u n = side v n := by
  apply prod_congr rfl
  intro i hi
  rw [h i (mem_range.mp hi)]

theorem marked_congr (r n : ℕ) (D : K) (u v : ℕ → K) (h : ∀ i < n,u i=v i) :
    markedRow r n D u = markedRow r n D v := by
  apply sum_congr rfl
  intro k hk
  have hk' := mem_range_succ_iff.mp hk
  rw [side_congr u v (n:=k) (fun i hi => h i (by omega)),
    side_congr (fun i => -u i) (fun i => -v i) (n:=n-k)
      (fun i hi => congrArg Neg.neg (h i (by omega)))]

theorem harmonic_congr (r n : ℕ) (m : ℕ → ℕ) (hm : ∀ k ≤ n,m k ≤ n)
    (u v : ℕ → K) (h : ∀ i < n,u i=v i) :
    harmonic r n m u = harmonic r n m v := by
  have eq (a : ℕ) (ha : a ≤ n) : ∑ i ∈ range a,u i = ∑ i ∈ range a,v i :=
    sum_congr rfl fun i hi => h i ((mem_range.mp hi).trans_le ha)
  apply sum_congr rfl
  intro k hk
  rw [eq _ (hm k (mem_range_succ_iff.mp hk)),eq _ (Nat.sub_le n k)]

theorem harmonic_scale (r n : ℕ) (m : ℕ → ℕ) (w : ℕ → K) (D : K) :
    harmonic r n m (fun i => D * w i) = D * harmonic r n m w := by
  unfold harmonic
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  rw [← mul_sum,← mul_sum]
  ring


private theorem to_weight {D : ℕ} (hd : ∀ i < n, i+1 ∣ D) (i : ℕ) (hi : i < n) :
    (D:ℚ) * reciprocalWeight i = ((D/(i+1):ℕ):ℚ) := by
  apply mul_right_cancel₀ (show ((i+1:ℕ):ℚ) ≠ 0 by positivity)
  rw [reciprocalWeight,mul_assoc,inv_mul_cancel₀ (by positivity),mul_one,
    ←Nat.cast_mul,Nat.div_mul_cancel (hd i hi)]

theorem lift_marked (hp : p.Prime) (hn : n < p) (r d : ℕ) :
    ∃ z : ℤ, (den p:ℚ)^d * coeff d (markedRow r n 1 reciprocalWeight) = z ∧
      (z:R p) = coeff d (marked (-1) r n (den p:R p) (shortWeights p)) := by
  let w (i : ℕ) : ℤ := (den p/(i+1):ℕ)
  refine ⟨coeff d (markedRow r n (den p:ℤ) w),?_,?_⟩
  · rw [←coeff_rescale,marked_rescale]
    have hm := coeff_map (Int.castRingHom ℚ) d (markedRow r n (den p:ℤ) w)
    simp only [marked_map,Int.coe_castRingHom,Int.cast_natCast,w] at hm
    rw [← hm,marked_congr r n (den p : ℚ) _ _
      (to_weight (fun _ hi => den_clears hp (by omega)))]
  · have hm := coeff_map (Int.castRingHom (R p)) d (markedRow r n (den p:ℤ) w)
    simp only [marked_map,Int.coe_castRingHom,Int.cast_natCast,w] at hm
    rw [← hm]
    simp [markedRow,marked,shortWeights,OrdinarySquare.term,OrdinarySquare.A,mul_assoc]
    rfl

theorem lift_correction (hp : p.Prime) (hn : n < p) (r : ℕ)
    (m : ℕ → ℕ) (hm : ∀ k ≤ n, m k ≤ n) :
    ∃ z : ℤ, (den p:ℚ) * harmonic r n m reciprocalWeight = z ∧
      (z:R p) = (den p:R p) * harmonic r n m (inv p) := by
  let w (i : ℕ) : ℤ := (den p/(i+1):ℕ)
  refine ⟨harmonic r n m w,?_,?_⟩
  · have h := harmonic_map r n m w (Int.castRingHom ℚ)
    simp only [w,Int.coe_castRingHom,Int.cast_natCast] at h
    rw [h,←harmonic_scale]
    exact harmonic_congr r n m hm _ _ (to_weight (fun _ hi => den_clears hp (by omega)))
  · have h := harmonic_map r n m w (Int.castRingHom (R p))
    simp only [w,Int.coe_castRingHom,Int.cast_natCast] at h
    rw [h,←harmonic_scale]
    apply harmonic_congr r n m hm
    intro i hi
    have hu := unit hp (Nat.succ_pos i) (show i+1 < p by omega)
    apply hu.mul_left_cancel
    simp only [inv]
    rw [mul_left_comm ((i+1:ℕ):R p) (den p:R p), ZMod.mul_inv_of_unit _ hu, mul_one,
      ← Nat.cast_mul, Nat.mul_div_cancel' (den_clears hp (by omega : i+1 < p))]

def evenH (r n : ℕ) := harmonic r n (fun _ => n) reciprocalWeight
def oddH (r n : ℕ) := harmonic r n id reciprocalWeight

theorem clear_square_signed {p d : ℕ} (hp : p.Prime)
    {x y y' h h' : ℚ} {z u u' v v' f : ℤ}
    (hx : (modulus p:ℚ)^d * x = z) (hy : (den p:ℚ)^d * y = u)
    (hy' : (den p:ℚ)^d * y' = u')
    (hh : (den p:ℚ) * h = v) (hh' : (den p:ℚ) * h' = v')
    (he : (den p:R p)*z = (u:R p)*((den p:R p)*f+(p:R p)*v) + (u':R p)*p*v') :
    padicNorm p (((p:ℚ)^d * x - y*(f:ℚ)) / p - (y*h+y'*h')) < 1 := by
  let : Fact p.Prime := ⟨hp⟩
  have hdiv : ((p^2:ℕ):ℤ) ∣ (den p:ℤ)*z-(u*((den p:ℤ)*f+(p:ℤ)*v)+u'*p*v') := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simpa only [Int.cast_sub,Int.cast_add,Int.cast_mul,Int.cast_natCast,sub_eq_zero] using he
  obtain ⟨w,hw⟩ := hdiv
  have hq : (den p:ℚ)*z-(u*((den p:ℚ)*f+(p:ℚ)*v)+u'*p*v') = (p:ℚ)^2*w := by exact_mod_cast hw
  rw [← hx, ← hy, ← hy', ← hh, ← hh', ← prime_den hp, Nat.cast_mul, mul_pow] at hq
  have heq : (den p:ℚ)^(d+1) * (((p:ℚ)^d*x - y*(f:ℚ)) / p - (y*h+y'*h')) =
      ((p:ℤ)*w:ℤ) := by
    have hpq : (p:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    rw [pow_succ,div_sub' hpq,← mul_div_assoc,div_eq_iff hpq]
    push_cast
    linear_combination hq
  have hunit : padicNorm p ((den p:ℚ)^(d+1)) = 1 := by
    simpa only [Nat.cast_pow] using (padicNorm.nat_eq_one_iff (den p^(d+1))).mpr
      (fun h ↦ den_unit hp (hp.dvd_of_dvd_pow h))
  have hn := (padicNorm.int_lt_one_iff _).mpr (dvd_mul_right (p:ℤ) w)
  rwa [← heq, padicNorm.mul, hunit, one_mul] at hn

theorem correction_digits {a b r : ℕ} (d : ℕ) (hp : p.Prime) (ho : 2 < p)
    (ha : a < p) (hb : b < p) (hr : 2 ≤ r) :
    padicNorm p (((p:ℚ)^d * coeff d (row (-1) r (p*a+b) reciprocalWeight) -
      coeff d (row (-1) r a reciprocalWeight) * (LucasRelations.signedRow r b:ℚ)) / p -
      (coeff d (row (-1) r a reciprocalWeight) * (a*evenH r b) +
        coeff d (markedRow r a 1 reciprocalWeight) * oddH r b)) < 1 := by
  obtain ⟨z,hz,hred⟩ := lift_long (-1) r d ha hb
  obtain ⟨u,hu,hured⟩ := lift_short (-1) r d hp ha
  obtain ⟨u',hu',hured'⟩ := lift_marked hp ha r d
  obtain ⟨v,hv,hvred⟩ := lift_correction hp hb r (fun _ => b) (fun _ _ => le_rfl)
  obtain ⟨v',hv',hvred'⟩ := lift_correction hp hb r id (fun _ h => h)
  have hv'₀ : (den p:ℚ) * (a*evenH r b) = ((a:ℤ)*v:ℤ) := by
    rw [evenH,mul_left_comm, hv, Int.cast_mul, Int.cast_natCast]
  apply clear_square_signed hp hz hu hu' hv'₀ hv'
  have he : harmonic r b (fun _ => b) (inv p) = correction (-1) p r b := by
    simp [harmonic,correction,OrdinarySquare.A,B,H]
  have ho' : harmonic r b id (inv p) = Q p r b := by
    simp [harmonic,Q,OddBlocks.A,T,H]
  rw [hred,signed_uniform hp ho hr ha hb,map_add,coeff_C_mul,coeff_C_mul,hured,hured',
    Int.cast_mul,Int.cast_natCast,hvred,hvred',he,ho']
  ring

end
end BinomialPowerSums.SignedFreedom.Digits
