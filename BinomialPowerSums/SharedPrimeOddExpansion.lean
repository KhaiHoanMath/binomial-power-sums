import BinomialPowerSums.SharedPrimeOddBlocks
import Mathlib.NumberTheory.Padics.PadicNorm

/-!
# The first-order factors in a shifted odd block

Write the even row number as `p+b` with `b` odd and `b < p`. For exponent
at least two only the two endpoint blocks survive modulo `p²`. The low block
has a vanishing constant term in its expansion in `p`. Reflection shows
that its two remaining first-order sums differ by a factor of two.
The deformation sum is precisely the first coefficient of the short
signed row. This yields the half-prime congruence at every even degree.
-/

namespace BinomialPowerSums.Companions.OddBlocks

open Finset PowerSeries
open scoped PowerSeries
noncomputable section

variable {p b k : ℕ}

/-- Undeformed coefficient, binomial correction and deformation correction. -/
def A (p r b k : ℕ) : R p := (-1)^k * (b.choose k : R p)^r
def B (p r b k : ℕ) : R p := r * (H p b - H p (b-k))
def T (p r b k : ℕ) : R p := r * (H p k - H p (b-k))
def Q (p r b : ℕ) : R p := ∑ k ∈ range (b+1), A p r b k * T p r b k

theorem reflect (hodd : Odd b) (hk : k ≤ b) (p r : ℕ) :
    A p r b (b-k) = -A p r b k := by
  have he : (-1 : R p)^(b-k) = -(-1)^k := by
    have h : (-1 : R p)^(b-k) * ((-1 : R p)^k * (-1)^k) = -(-1)^k := by
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hk, hodd.neg_one_pow, neg_one_mul]
    rwa [← pow_add, Even.neg_one_pow (show Even (k+k) from ⟨k,rfl⟩), mul_one] at h
  rw [A, A, he, Nat.choose_symm hk, neg_mul]

/-- The binomial correction contributes half the deformation correction. -/
theorem double_sum (hodd : Odd b) (p r : ℕ) :
    2 * (∑ k ∈ range (b+1), A p r b k * B p r b k) = Q p r b := by
  let f := fun k ↦ A p r b k * B p r b k
  have h : ∑ k ∈ range (b+1), f (b-k) = ∑ k ∈ range (b+1), f k := by
    simpa using sum_range_reflect f (b+1)
  rw [two_mul]
  change (∑ k ∈ range (b+1), f k) + (∑ k ∈ range (b+1), f k) = _
  nth_rw 1 [← h]
  rw [← sum_add_distrib, Q]
  apply sum_congr rfl
  intro k hk
  have hkb := mem_range_succ_iff.mp hk
  dsimp only [f, B, T]
  rw [reflect hodd hkb, Nat.sub_sub_self hkb]
  ring

theorem zero_sum (hodd : Odd b) (p r : ℕ) :
    (∑ k ∈ range (b+1), A p r b k) = 0 := by
  have h := congrArg (PowerSeries.coeff (R := ℤ) 0)
    (row_reflection (-1) (by norm_num) r b (fun _ => (0 : ℤ)))
  simp only [PowerSeries.coeff_rescale, pow_zero, one_mul,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, map_intCast,
    constantCoeff_row, Int.cast_id, hodd.neg_one_pow, neg_one_mul] at h
  have hh : (∑ k ∈ range (b+1), (-1 : ℤ)^k * (b.choose k : ℤ)^r) = 0 := by omega
  simpa [A] using congrArg (Int.cast : ℤ → R p) hh

private theorem side_zero {S : Type*} [CommRing S] (w : ℕ → S) (k : ℕ) :
    constantCoeff (side w k) = 1 := by simp [side]

private theorem side_one {S : Type*} [CommRing S] (w : ℕ → S) (k : ℕ) :
    coeff 1 (side w k) = ∑ i ∈ range k, w i := by
  induction k with
  | zero => simp [side, coeff_one]
  | succ k ih =>
    rw [show side w (k+1) = side w k * geometric (w k) by simp [side, prod_range_succ],
      coeff_one_mul, ih, side_zero, constantCoeff_geometric, coeff_geometric, pow_one,
      sum_range_succ, mul_one, mul_one]

theorem coeff_one_row (r b : ℕ) (D : R p) :
    coeff 1 (row (-1) r b (fun i ↦ D * inv p i)) = D * Q p r b := by
  rw [row, map_sum, Q, Finset.mul_sum]
  apply sum_congr rfl
  intro k _
  rw [show ((((-1:ℤ)^k * (b.choose k : ℤ)^r : ℤ) : PowerSeries (R p))) =
      C (A p r b k) by simp [A], coeff_C_mul, coeff_one_pow, coeff_one_mul]
  simp only [side_one, side_zero, map_mul, mul_one, one_pow, Finset.sum_neg_distrib,
    ← Finset.mul_sum, T, H]
  ring

private theorem coeff_linear (u : R p) (f : PowerSeries (R p)) (hu : u^2 = 0) :
    rescale u f = C (constantCoeff f) + C (u * coeff 1 f) * X := by
  ext n
  cases n with
  | zero => simp
  | succ n =>
    cases n with
    | zero => simp [coeff_C]
    | succ n => simp [pow_add u n 2, hu]

private theorem rescale_side (u : R p) (w : ℕ → R p) (n : ℕ) :
    rescale u (side w n) = side (fun i ↦ u * w i) n := by
  simp [side, rescale_geometric]

/-- The short sides reduce to a single linear term. -/
theorem short (r k l : ℕ) (D : R p) :
    (side (fun i ↦ p * D * inv p i) k * side (fun i ↦ -(p * D * inv p i)) l)^r =
      1 + C ((p:R p) * D * (r * (H p k - H p l))) * X := by
  let f := (side (inv p) k * side (fun i ↦ -inv p i) l)^r
  have h := coeff_linear ((p:R p)*D) f (by rw [mul_pow, nil, zero_mul])
  simp only [f, map_pow, map_mul, rescale_side, mul_neg, side_zero, one_pow,
    map_one, coeff_one_pow, coeff_one_mul, side_one, mul_one, Finset.sum_neg_distrib] at h
  simpa only [H, sub_eq_add_neg, map_mul] using h

def term (r n : ℕ) (w : ℕ → R p) (k : ℕ) : PowerSeries (R p) :=
  C (A p r n k) * (side w k * side (fun i ↦ -w i) (n-k))^r

private theorem reflected {n : ℕ} (he : Even n) (hk : k ≤ n) (w : ℕ → R p) :
    term r n w (n-k) = rescale (-1 : R p) (term r n w k) := by
  have h : (-1 : R p)^(n-k) = (-1)^k := by
    have h' : (-1 : R p)^(n-k) * ((-1 : R p)^k * (-1)^k) = (-1)^k := by
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hk, he.neg_one_pow, one_mul]
    rwa [← pow_add, Even.neg_one_pow (show Even (k+k) from ⟨k,rfl⟩), mul_one] at h'
  simp [term, A, side, rescale_geometric, Nat.choose_symm hk, h, Nat.sub_sub_self hk,
    mul_comm]

/-- The high block is obtained from the low block by negating the
formal variable. The interior binomial coefficients vanish after powering. -/
theorem two_blocks (hp : p.Prime) (hr : 2 ≤ r) (hb : b < p) (he : Even (p+b)) (w : ℕ → R p) :
    row (-1) r (p+b) w =
      (∑ k ∈ range (b+1), term r (p+b) w k) +
      rescale (-1 : R p) (∑ k ∈ range (b+1), term r (p+b) w k) := by
  let f := term r (p+b) w
  have h : row (-1) r (p+b) w = ∑ k ∈ range (p+(b+1)), f k := by
    simp [row, f, term, A, Nat.add_assoc]
  have hcut : ∑ k ∈ range p, f k = ∑ k ∈ range (b+1), f k := by
    symm
    apply sum_subset (range_mono hb)
    intro k hk hn
    have hk' := mem_range.mp hk
    simp only [mem_range] at hn
    have hc : p ∣ (p+b).choose k := hp.dvd_choose (by omega) (by omega) (by omega)
    have hd : p^2 ∣ ((p+b).choose k)^r := (pow_dvd_pow p hr).trans (pow_dvd_pow_of_dvd hc r)
    have hz : ((p+b).choose k : R p)^r = 0 := by
      rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]; exact hd
    simp only [f, term, A, hz, mul_zero, map_zero, zero_mul]
  rw [h, sum_range_add, hcut, map_sum]
  congr 1
  rw [← sum_range_reflect (fun k ↦ f (p+k)) (b+1), Nat.add_sub_cancel]
  apply sum_congr rfl
  intro k hk
  have hkb := mem_range_succ_iff.mp hk
  rw [show p+(b-k) = p+b-k by omega]
  exact reflected he (by omega) w

private theorem short_sides (hk : k ≤ b)
    (w : ℕ → R p) (D : R p) (r : ℕ)
    (h : ∀ i < b, w i = p*D*inv p i ∧ w (p+i) = p*D*inv p i) :
    (side w k * side (fun i ↦ -w i) (p+b-k))^r =
      (side (fun i ↦ -w i) p)^r * (1 + C ((p:R p)*D*T p r b k) * X) := by
  have h₁ : side w k = side (fun i ↦ p*D*inv p i) k := by
    apply prod_congr rfl
    intro i hi
    rw [(h i ((mem_range.mp hi).trans_le hk)).1]
  have h₂ : side (fun i ↦ -w i) (p+b-k) = side (fun i ↦ -w i) p *
      side (fun i ↦ -(p*D*inv p i)) (b-k) := by
    rw [show p+b-k = p+(b-k) by omega]
    unfold side
    rw [Finset.prod_range_add]
    congr 1
    apply prod_congr rfl
    intro i hi
    dsimp only
    rw [(h i ((mem_range.mp hi).trans_le (Nat.sub_le _ _))).2]
  rw [h₁, h₂, mul_left_comm, mul_pow, short, T]

private theorem term_eq (hp : p.Prime) (hb : b < p) (hk : k ≤ b)
    (w : ℕ → R p) (D : R p) (r : ℕ)
    (h : ∀ i < b, w i = p*D*inv p i ∧ w (p+i) = p*D*inv p i) :
    term r (p+b) w k = side (fun i ↦ -w i) p ^ r *
      (C (A p r b k) + C (p:R p) * C (A p r b k * B p r b k) +
        C ((p:R p)*D) * C (A p r b k * T p r b k) * X) := by
  have he : A p r (p+b) k = A p r b k * (1 + p * B p r b k) := by
    rw [A, A, choose_shift_pow hp hb hk]
    unfold B
    ring
  have hnil : C (p : R p)^2 = 0 := by rw [← map_pow, nil, map_zero]
  rw [term, he, short_sides hk w D r h]
  simp only [map_mul, map_add, map_one]
  linear_combination
    (C (A p r b k) * C (B p r b k) * C D * C (T p r b k) * X *
      side (fun i ↦ -w i) p ^ r) * hnil

theorem low_block (hp : p.Prime) (hb : b < p) (hodd : Odd b)
    (w : ℕ → R p) (D : R p) (r : ℕ)
    (h : ∀ i < b, w i = p*D*inv p i ∧ w (p+i) = p*D*inv p i) :
    2 * (∑ k ∈ range (b+1), term r (p+b) w k) =
      C ((p : R p) * Q p r b) *
        (side (fun i ↦ -w i) p ^ r * (1 + 2*C D*X)) := by
  rw [sum_congr rfl (fun k hk ↦ term_eq hp hb (mem_range_succ_iff.mp hk) w D r h)]
  rw [← Finset.mul_sum, sum_add_distrib, sum_add_distrib, ← Finset.sum_mul,
    ← Finset.mul_sum, ← Finset.mul_sum, ← map_sum, ← map_sum, ← map_sum, zero_sum hodd]
  have hh := congrArg (C (R := R p)) (double_sum hodd p r)
  rw [map_mul, map_ofNat] at hh
  rw [← Q, map_zero, map_mul, map_mul]
  linear_combination (C (p:R p) * side (fun i ↦ -w i) p ^ r) * hh

private theorem full_block (hp : p.Prime) (hr : 2 ≤ r) (hb : b < p)
    (hodd : Odd b) (he : Even (p+b)) (w : ℕ → R p) (D : R p)
    (h : ∀ i < b, w i = p*D*inv p i ∧ w (p+i) = p*D*inv p i) :
    2 * row (-1) r (p+b) w =
      C ((p:R p) * Q p r b) * (side (fun i ↦ -w i) p ^ r * (1 + 2*C D*X) +
        side w p ^ r * (1 - 2*C D*X)) := by
  let g := ∑ k ∈ range (b+1), term r (p+b) w k
  have hl := low_block hp hb hodd w D r h
  have hh : 2 * rescale (-1:R p) g = C ((p:R p)*Q p r b) *
      (side w p ^ r * (1 - 2*C D*X)) := by
    have hz : rescale (-1 : R p) (side (fun i ↦ -w i) p) = side w p := by
      simp [side, rescale_geometric]
    rw [← map_ofNat (rescale (-1:R p)) 2, ← map_mul]
    unfold g
    rw [hl]
    have hc (a : R p) : rescale (-1 : R p) (C a) = C a := by
      ext n
      cases n <;> simp [coeff_C]
    have htwo : rescale (-1:R p) 2 = 2 := map_ofNat _ _
    simp only [map_mul, map_pow, map_add, map_one, hz, hc, htwo, rescale_X]
    simp [sub_eq_add_neg]
  rw [two_blocks hp hr hb he w, mul_add, hl, hh, ← mul_add]

private abbrev reduceSq (p : ℕ) : ZMod (p^2) →+* ZMod p :=
  ZMod.castHom (dvd_pow_self p (by decide)) (ZMod p)

/-- Equal reductions modulo `p` become equal modulo `p²` after multiplying by `p`. -/
private theorem mul_prime_of_same_reduction (p : ℕ) (hp : p.Prime) {u v : PowerSeries (ZMod (p^2))}
    (h : PowerSeries.map (reduceSq p) u = PowerSeries.map (reduceSq p) v) :
    (p : PowerSeries (ZMod (p^2)))*u = (p : PowerSeries (ZMod (p^2)))*v := by
  let : NeZero (p^2) := ⟨pow_ne_zero _ hp.ne_zero⟩
  ext k
  have hc := congrArg (PowerSeries.coeff k) h
  simp only [PowerSeries.coeff_map] at hc
  let x := PowerSeries.coeff k u
  let y := PowerSeries.coeff k v
  have hh : (x.val : ZMod p) = (y.val : ZMod p) := by
    simpa only [← map_natCast (reduceSq p), ZMod.natCast_zmod_val] using hc
  have hmod := ((ZMod.natCast_eq_natCast_iff _ _ _).mp hh).mul_left' p
  have hv : ((p*x.val : ℕ) : ZMod (p^2)) = ↑(p*y.val) :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mpr (by simpa [sq] using hmod)
  rw [show (p : PowerSeries (ZMod (p^2))) = C (p : ZMod (p^2)) by simp,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul]
  simpa only [Nat.cast_mul, ZMod.natCast_zmod_val] using hv

/-- Both long sides contract to the unique pole at the index `p`.
The factor `p` outside allows this step to be checked modulo `p`. -/
theorem full_geometric (hp : p.Prime) (hr : 2 ≤ r) (hb : b < p) (hodd : Odd b)
    (he : Even (p+b)) :
    let M := Nat.lcmUpto (p+b)
    let D : R p := (M/p : ℕ)
    let w (i : ℕ) : R p := (M/(i+1) : ℕ)
    2 * row (-1) r (p+b) w =
      C ((p:R p) * Q p r b) * (geometric (-D) ^ r * (1 + 2*C D*X) +
        geometric D ^ r * (1 - 2*C D*X)) := by
  dsimp only
  let M := Nat.lcmUpto (p+b)
  let D : R p := (M/p : ℕ)
  let w (i : ℕ) : R p := (M/(i+1) : ℕ)
  have hpM : p ∣ M := Finset.dvd_lcm (f := id)
    (mem_Icc.mpr ⟨hp.pos, by omega⟩ : p ∈ Icc 1 (p+b))
  rw [full_block hp hr hb hodd he w D (fun _ hi ↦ weight_short hp hb hi),
    map_mul, map_natCast, mul_comm (p : PowerSeries (R p))]
  simp only [mul_assoc (C (Q p r b))]
  apply congrArg (fun x ↦ C (Q p r b) * x)
  apply mul_prime_of_same_reduction p hp
  let v (i : ℕ) : ZMod p := (M/(i+1) : ℕ)
  have hw : ∀ i < p, i+1 ≠ p → v i = 0 := by
    intro i hi hn
    apply (ZMod.natCast_eq_zero_iff _ _).mpr
    have hd' := succ_dvd_rowLCM (N := p+b) (i := i) (by omega)
    have hh : p ∣ (M/(i+1))*(i+1) := by rwa [Nat.div_mul_cancel hd']
    exact (hp.dvd_mul.mp hh).resolve_right fun h => (by omega : ¬p ≤ i+1) (Nat.le_of_dvd (by omega) h)
  have hw' : ∀ i < p, i+1 ≠ p → -v i = 0 := fun i hi hn => by simp [hw i hi hn]
  have hlast' : v (p-1) = reduceSq p D := by simp [v, D, Nat.sub_add_cancel hp.pos]
  have hside : PowerSeries.map (reduceSq p) (side w p) =
      PowerSeries.map (reduceSq p) (geometric D) := by
    simp only [side, map_prod, map_geometric, w, map_natCast]
    simpa only [side, if_pos le_rfl, hlast'] using side_sparse hp.pos le_rfl v hw
  have hneg : PowerSeries.map (reduceSq p) (side (fun i => -w i) p) =
      PowerSeries.map (reduceSq p) (geometric (-D)) := by
    simp only [side, map_prod, map_geometric, w, map_natCast, map_neg]
    simpa only [side, if_pos le_rfl, hlast'] using side_sparse hp.pos le_rfl (fun i => -v i) hw'
  simp only [map_add, map_mul, map_sub, map_pow, hside, hneg]
  rfl

end

end BinomialPowerSums.Companions.OddBlocks

namespace BinomialPowerSums.Companions

open Filter PowerSeries Finset

noncomputable section

namespace OddBlocks

variable {p b s : ℕ}

private theorem first_lift (hp : p.Prime) (hb : b < p) (r : ℕ) :
    let D := Nat.lcmUpto (p+b) / p
    ∃ h : ℤ, (D : ℚ) * coeff 1 (row (-1) r b reciprocalWeight) = h ∧
      (h : R p) = (D:R p) * Q p r b := by
  let M := Nat.lcmUpto (p+b)
  let D := M/p
  have hpM : p ∣ M := Finset.dvd_lcm (f := id)
    (mem_Icc.mpr ⟨hp.pos, by omega⟩ : p ∈ Icc 1 (p+b))
  have hd : ∀ i < b, i+1 ∣ D := by
    intro i hi
    have hc := hp.coprime_iff_not_dvd.mpr (show ¬p ∣ i+1 from
      fun h ↦ (by omega : i+1 < p).not_ge (Nat.le_of_dvd (by omega) h))
    apply hc.symm.dvd_of_dvd_mul_left
    rw [show p*D = M from Nat.mul_div_cancel' hpM]
    exact succ_dvd_rowLCM (by omega)
  let v (i : ℕ) := ((D/(i+1) : ℕ):ℤ)
  let g := row (-1) r b v
  refine ⟨coeff 1 g, ?_, ?_⟩
  · have h := rescale_row_eq_integer (-1) r b D hd
    simpa only [coeff_rescale, pow_one, coeff_map, Int.coe_castRingHom, g, v] using
      congrArg (coeff 1) h
  · have h : PowerSeries.map (Int.castRingHom (R p)) g =
        row (-1) r b (fun i ↦ (D:R p)*inv p i) := by
      rw [show g = row (-1) r b v by rfl, map_row]
      apply row_congr_weights
      intro i hi
      have hu := unit hp (Nat.succ_pos i) (show i+1 < p by omega)
      apply hu.mul_left_cancel
      simp only [Int.coe_castRingHom, v, Int.cast_natCast, inv]
      rw [mul_left_comm ((i+1:ℕ):R p) (D:R p), ZMod.mul_inv_of_unit _ hu, mul_one,
        ← Nat.cast_mul, Nat.mul_div_cancel' (hd i hi)]
    simpa only [coeff_map, Int.coe_castRingHom, coeff_one_row] using congrArg (coeff 1) h

private theorem second_lift (j : ℕ) (hp : p.Prime) (hb : b < p) (hs : 1 ≤ s)
    (hodd : Odd b) (he : Even (p+b)) :
    let M := Nat.lcmUpto (p+b)
    let D : R p := (M/p : ℕ)
    ∃ z : ℤ, (M:ℚ)^(2*j) * coeff (2*j) (row (-1) (s+1) (p+b) reciprocalWeight) = z ∧
      2 * (z : R p) = (p:R p) * Q p (s+1) b * (D^(2*j) * (halfPrimeCoefficient s j : R p)) := by
  let M := Nat.lcmUpto (p+b)
  let D : R p := (M/p : ℕ)
  let w (i : ℕ) := ((M/(i+1) : ℕ):ℤ)
  let g := row (-1) (s+1) (p+b) w
  refine ⟨coeff (2*j) g, ?_, ?_⟩
  · have h := rescale_row_eq_integer (-1) (s+1) (p+b) M (fun _ hi ↦ succ_dvd_rowLCM hi)
    simpa only [coeff_rescale, coeff_map, Int.coe_castRingHom, g, w] using congrArg (coeff (2*j)) h
  · have h := full_geometric hp (by omega : 2 ≤ s+1) hb hodd he
    have hmap : PowerSeries.map (Int.castRingHom (R p)) g =
        row (-1) (s+1) (p+b) (fun i ↦ ((M/(i+1) : ℕ) : R p)) := by
      simp only [g, w, map_row, Int.coe_castRingHom, Int.cast_natCast]
    dsimp only at h
    rw [← hmap, two_mul] at h
    have hc := congrArg (coeff (2*j)) h
    rw [map_add, ← two_mul, coeff_map, coeff_C_mul, coeff_halfPrime_series] at hc
    exact hc

private theorem remove_square (hp : p.Prime) (ho : 2 < p) {D d : ℕ} (hD : ¬p ∣ D)
    {x y : ℚ} {z h e : ℤ}
    (hx : (((p*D:ℕ):ℚ))^(d+1) * x = z) (hy : (D:ℚ) * y = h)
    (hr : 2 * (z:R p) = (p:R p) * (D:R p)^d * (e:R p) * (h:R p)) :
    padicNorm p ((p:ℚ)^d*x - ((e:ℚ)/2)*y) < 1 := by
  let : Fact p.Prime := ⟨hp⟩
  have hd : ((p^2:ℕ) : ℤ) ∣ 2*z - (p:ℤ)*(D:ℤ)^d*e*h := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simpa only [Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_natCast, Int.cast_ofNat, sub_eq_zero] using hr
  obtain ⟨u,hu⟩ := hd
  have hq : (2:ℚ)*z - (p:ℚ)*(D:ℚ)^d*e*h = (p:ℚ)^2*u := by exact_mod_cast hu
  have he : (2:ℚ)*(D:ℚ)^(d+1) * ((p:ℚ)^d*x - ((e:ℚ)/2)*y) = ((p:ℤ)*u:ℤ) := by
    apply mul_left_cancel₀ (show (p:ℚ) ≠ 0 from Nat.cast_ne_zero.mpr hp.ne_zero)
    rw [← hx, ← hy, Nat.cast_mul, mul_pow, pow_succ (p:ℚ) d, pow_succ (D:ℚ) d] at hq
    rw [pow_succ (D:ℚ) d]
    push_cast
    linear_combination hq
  have hn := (padicNorm.int_lt_one_iff _).mpr (dvd_mul_right (p:ℤ) u)
  have hh : ¬ p ∣ 2*D^(d+1) := by
    intro hh
    rcases hp.dvd_mul.mp hh with h2|hd'
    · exact ho.not_ge (Nat.le_of_dvd (by decide) h2)
    · exact hD (hp.dvd_of_dvd_pow hd')
  have hunit : padicNorm p (2*(D:ℚ)^(d+1)) = 1 := by
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using (padicNorm.nat_eq_one_iff _).mpr hh
  rwa [← he, padicNorm.mul, hunit, one_mul] at hn

/-- The unnormalized signed rows at `p+b` and `b` are linked by a
single rational scalar in each positive even degree. -/
theorem half_raw {j : ℕ} (hj : 0 < j) (hp : p.Prime) (ho : 2 < p) (hb : b < p) (hs : 1 ≤ s)
    (hodd : Odd b) (he : Even (p+b)) :
    padicNorm p ((p:ℚ)^(2*j-1) * coeff (2*j) (row (-1) (s+1) (p+b) reciprocalWeight) -
      ((halfPrimeCoefficient s j : ℚ)/2) * coeff 1 (row (-1) (s+1) b reciprocalWeight)) < 1 := by
  let M := Nat.lcmUpto (p+b)
  let D := M/p
  have hpM : p ∣ M := Finset.dvd_lcm (f := id)
    (mem_Icc.mpr ⟨hp.pos, by omega⟩ : p ∈ Icc 1 (p+b))
  have hD : ¬p ∣ D := by
    have h := primePower_lcm_unit (a := 1) (N := p+b) hp (by simp) (by
      rw [show 1+1=2 by rfl]; nlinarith)
    rwa [pow_one] at h
  obtain ⟨h,hy,hq⟩ := first_lift hp hb (s+1)
  obtain ⟨z,hx,hz⟩ := second_lift j hp hb hs hodd he
  have hx' : (((p * D : ℕ):ℚ))^(2*j-1+1) * coeff (2*j) (row (-1) (s+1) (p+b) reciprocalWeight) = z := by
    rwa [show 2*j-1+1 = 2*j by omega, show p*D = M from Nat.mul_div_cancel' hpM]
  apply remove_square hp ho hD (e := halfPrimeCoefficient s j) hx' hy
  · rw [hq, hz]
    unfold D M
    have hpow (a : R p) : a^(2*j) = a^(2*j-1) * a := by
      rw [← pow_succ, show 2*j-1+1 = 2*j by omega]
    rw [hpow]
    ring

end OddBlocks

/-- The shifted half-prime congruence for the positive even deformation coefficients. -/
theorem alternating_all_half (s j : ℕ) (hs : 1 ≤ s) (hj : 0 < j) (b : ℕ) :
    ∀ᶠ p : ℕ in atTop, p.Prime →
      padicNorm p ((p:ℚ)^(2*j-1) * alternatingCompanion (s+1) j ((p+1)/2+b) -
        (-1:ℚ)^((p+1)/2) * ((halfPrimeCoefficient s j : ℚ)/2) * oddCompanion (s+1) b) < 1 := by
  filter_upwards [eventually_gt_atTop (2*b+3)] with p hlarge hp
  let : Fact p.Prime := ⟨hp⟩
  have ho := hp.odd_of_ne_two (by omega)
  have hn : 2*((p+1)/2+b) = p+(2*b+1) := by obtain ⟨m,hm⟩ := ho; omega
  have hh := OddBlocks.half_raw hj hp (by omega) (by omega : 2*b+1 < p) hs
    ⟨b,by omega⟩ ⟨(p+1)/2+b,by omega⟩
  let n := (p+1)/2+b
  have hsign : padicNorm p ((-1:ℚ)^n) = 1 := by
    rcases neg_one_pow_eq_or ℚ n with h|h <;> rw [h] <;> simp
  have hx (x : ℚ) (h : padicNorm p x < 1) : padicNorm p ((-1:ℚ)^n*x) < 1 := by
    rwa [padicNorm.mul, hsign, one_mul]
  apply lt_of_eq_of_lt _ (hx _ hh)
  congr 1
  unfold alternatingCompanion alternatingSeries oddCompanion n
  rw [hn, show (-1 : PowerSeries ℚ)^((p+1)/2+b) = C ((-1:ℚ)^((p+1)/2+b)) by simp,
    coeff_C_mul, pow_add]
  ring

/-- The shifted half-prime congruence for the degree-two companion. -/
theorem alternating_one_half (s : ℕ) (hs : 1 ≤ s) (b : ℕ) :
    ∀ᶠ p : ℕ in atTop, p.Prime →
      padicNorm p ((p:ℚ) * alternatingCompanion (s+1) 1 ((p+1)/2+b) -
        (-1:ℚ)^((p+1)/2) * ((halfPrimeCoefficient s 1 : ℚ)/2) * oddCompanion (s+1) b) < 1 := by
  simpa using alternating_all_half s 1 hs (by decide) b

end

end BinomialPowerSums.Companions
