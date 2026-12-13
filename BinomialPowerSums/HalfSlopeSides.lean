import BinomialPowerSums.HalfPrime

/-! # Cancellation of the non-pole factors modulo the square

Reflect the first half of the non-pole factors into the second.
The corresponding cleared weights are opposite modulo the square of
the prime, and both have square zero. Thus each pair cancels. After
multiplication by the prime, only the pole remains modulo the cube.
-/

namespace BinomialPowerSums.Companions

open Finset PowerSeries
noncomputable section

private theorem geometric_reflected {R : Type*} [CommRing R] {u : R} (hu : u^2 = 0) :
    geometric (-u) = 1 - C u * X := by
  rw [sub_eq_add_neg, ← neg_mul, ← map_neg]
  have hn : (-u)^2 = 0 := by rwa [neg_sq]
  ext n
  cases n with
  | zero => simp
  | succ n =>
    cases n with
    | zero => simp [PowerSeries.coeff_one]
    | succ n => simp [PowerSeries.coeff_one, pow_add (-u) n 2, hn]

private theorem side_reflected {R : Type*} [CommRing R] (w : ℕ → R) (n : ℕ)
    (hsq : ∀ i < n, (w i)^2 = 0)
    (hpair : ∀ i < n, w (n + (n-1-i)) = -w i) :
    side w (n+n+1) = geometric (w (n+n)) := by
  have h : side w (n+n) = 1 := by
    rw [side,prod_range_add,← prod_range_reflect (fun i ↦ geometric (w (n+i))) n,
      ← prod_mul_distrib]
    apply prod_eq_one
    intro i hi
    rw [hpair i (mem_range.mp hi),geometric_reflected (hsq i (mem_range.mp hi)),
      geometric_mul_one_sub]
  rw [side,prod_range_succ,← side,h,one_mul]

private theorem slope_sides_square {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    let M := Nat.lcmUpto (p+1)
    let D : ZMod (p^2) := (M/p : ℕ)
    let w (i : ℕ) : ZMod (p^2) := (M/(i+1) : ℕ)
    side (fun i ↦ -w i) p = geometric (-D) ∧ side w p = geometric D := by
  let M := Nat.lcmUpto (p+1)
  let w (i : ℕ) : ZMod (p^2) := (M/(i+1) : ℕ)
  have hpM : p ∣ M := dvd_lcm (f := id)
    (mem_Icc.mpr ⟨hp.pos, by omega⟩ : p ∈ Icc 1 (p+1))
  have hnon (i : ℕ) (hi : i+1 < p) : ¬p ∣ i+1 :=
    fun h ↦ hi.not_ge (Nat.le_of_dvd (Nat.succ_pos _) h)
  have hd (i : ℕ) (hi : i+1 < p) : p ∣ M/(i+1) := by
    have hm : p ∣ M/(i+1)*(i+1) := by
      rwa [Nat.div_mul_cancel (succ_dvd_rowLCM (N := p+1) (i := i) (by omega))]
    exact (hp.dvd_mul.mp hm).resolve_right (hnon i hi)
  have hw (i : ℕ) (hi : i+1 < p) :
      ((i+1 : ℕ) : ZMod (p^2))*w i = (M : ZMod (p^2)) := by
    rw [show w i = ((M/(i+1) : ℕ) : ZMod (p^2)) from rfl,← Nat.cast_mul,
      Nat.mul_div_cancel' (succ_dvd_rowLCM (N := p+1) (i := i) (by omega))]
  have hz (i : ℕ) (hi : i+1 < p) : (p : ZMod (p^2))*w i = 0 := by
    rw [show w i = ((M/(i+1) : ℕ) : ZMod (p^2)) from rfl,← Nat.cast_mul,
      ZMod.natCast_eq_zero_iff,pow_two]
    exact Nat.mul_dvd_mul_left p (hd i hi)
  obtain ⟨n,hn⟩ := hp.odd_of_ne_two hp2
  have he : p = n+n+1 := by omega
  have hsq (i : ℕ) (hi : i < n) : (w i)^2 = 0 := by
    rw [show w i = ((M/(i+1) : ℕ) : ZMod (p^2)) from rfl,← Nat.cast_pow,
      ZMod.natCast_eq_zero_iff]
    exact pow_dvd_pow_of_dvd (hd i (by omega)) _
  have hpair (i : ℕ) (hi : i < n) : w (n+(n-1-i)) = -w i := by
    let k := n+(n-1-i)
    have hi' : i+1 < p := by omega
    have hk : k+1 < p := by dsimp [k]; omega
    have hu : IsUnit ((i+1 : ℕ) : ZMod (p^2)) :=
      (ZMod.isUnit_natCast_iff_not_dvd_pow hp (by decide)).mpr (hnon i hi')
    have hc : ((i+1 : ℕ) : ZMod (p^2)) = (p : ZMod (p^2)) - ((k+1 : ℕ) : ZMod (p^2)) := by
      rw [eq_sub_iff_add_eq, ← Nat.cast_add, show i+1+(k+1) = p by dsimp [k]; omega]
    change w k = -w i
    apply hu.mul_left_cancel
    rw [mul_neg,hw i hi',hc,sub_mul,hz k hk,hw k hk,zero_sub]
  have hneg := side_reflected (fun i ↦ -w i) n
    (fun i hi ↦ by rw [neg_sq,hsq i hi]) (fun i hi ↦ congrArg Neg.neg (hpair i hi))
  have hpos := side_reflected w n hsq hpair
  have hlast : w (n+n) = ((M/p : ℕ) : ZMod (p^2)) := by
    unfold w
    rw [← he]
  rw [← he,hlast] at hneg hpos
  exact ⟨hneg,hpos⟩

private abbrev reduceCube (p : ℕ) : ZMod (p^3) →+* ZMod (p^2) :=
  ZMod.castHom (pow_dvd_pow p (by decide : 2 ≤ 3)) (ZMod (p^2))

private theorem scaled_of_square {p : ℕ} (hp : p.Prime) {u v : PowerSeries (ZMod (p^3))}
    (h : PowerSeries.map (reduceCube p) u = PowerSeries.map (reduceCube p) v) :
    (p : PowerSeries (ZMod (p^3)))*u = (p : PowerSeries (ZMod (p^3)))*v := by
  let : NeZero (p^3) := ⟨pow_ne_zero _ hp.ne_zero⟩
  ext k
  have hc := congrArg (PowerSeries.coeff k) h
  simp only [PowerSeries.coeff_map] at hc
  let x := PowerSeries.coeff k u
  let y := PowerSeries.coeff k v
  have hh : (x.val : ZMod (p^2)) = (y.val : ZMod (p^2)) := by
    simpa only [← map_natCast (reduceCube p), ZMod.natCast_zmod_val] using hc
  have hmod := ((ZMod.natCast_eq_natCast_iff _ _ _).mp hh).mul_left' p
  have hv : ((p*x.val : ℕ) : ZMod (p^3)) = ↑(p*y.val) :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mpr (by simpa only [show p^3 = p*p^2 by ring] using hmod)
  rw [show (p : PowerSeries (ZMod (p^3))) = C (p : ZMod (p^3)) by simp,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul]
  simpa only [Nat.cast_mul,ZMod.natCast_zmod_val] using hv

/-- Both side products reduce to the single pole, after multiplication
by the prime. No bound on the exponent is needed. -/
theorem slope_sides {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (r : ℕ) :
    let M := Nat.lcmUpto (p+1)
    let D : ZMod (p^3) := (M/p : ℕ)
    let w (i : ℕ) : ZMod (p^3) := (M/(i+1) : ℕ)
    (p : PowerSeries (ZMod (p^3))) * side (fun i ↦ -w i) p ^ r =
      (p : PowerSeries (ZMod (p^3))) * geometric (-D)^r ∧
    (p : PowerSeries (ZMod (p^3))) * side w p ^ r =
      (p : PowerSeries (ZMod (p^3))) * geometric D^r := by
  dsimp only
  obtain ⟨hneg,hpos⟩ := slope_sides_square hp hp2
  constructor
  · apply scaled_of_square hp
    simp only [map_pow,side,map_prod,map_geometric,map_neg,map_natCast]
    exact congrArg (· ^ r) hneg
  · apply scaled_of_square hp
    simp only [map_pow,side,map_prod,map_geometric,map_natCast]
    exact congrArg (· ^ r) hpos

end
end BinomialPowerSums.Companions
