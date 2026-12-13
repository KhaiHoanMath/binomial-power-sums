import BinomialPowerSums.SharedPrimeOddExpansion

/-!
# The complete first ordinary prime block modulo the square

The first-order correction to the ordinary Lucas block is the binomially
weighted harmonic difference. The antisymmetric deformation correction
cancels after summing the short row.
-/

namespace BinomialPowerSums.Coincident.OrdinarySquare

open Finset PowerSeries Companions Companions.OddBlocks
open scoped PowerSeries
noncomputable section

def A (p r b k : ℕ) : R p := (b.choose k : R p)^r
def S (p r b : ℕ) : R p := ∑ k ∈ range (b+1), A p r b k * B p r b k

theorem deformation_zero (p r b : ℕ) :
    (∑ k ∈ range (b+1), A p r b k * T p r b k) = 0 := by
  have h := sum_range_reflect (fun k ↦ A p r b k * (r:R p) * H p k) (b+1)
  simp only [Nat.add_sub_cancel] at h
  have he : (∑ k ∈ range (b+1), A p r b k * (r:R p) * H p (b-k)) =
      ∑ k ∈ range (b+1), A p r b k * (r:R p) * H p k := by
    rw [← h]
    apply sum_congr rfl
    intro k hk
    rw [A, A, Nat.choose_symm (mem_range_succ_iff.mp hk)]
  simp only [T, mul_sub, sum_sub_distrib]
  simpa only [mul_assoc] using sub_eq_zero.mpr he.symm

def term (r n : ℕ) (w : ℕ → R p) (k : ℕ) : PowerSeries (R p) :=
  C (A p r n k) * (side w k * side (fun i ↦ -w i) (n-k))^r

private theorem reflected {n : ℕ} (hk : k ≤ n) (w : ℕ → R p) :
    term r n w (n-k) = rescale (-1 : R p) (term r n w k) := by
  simp [term, A, side, rescale_geometric, Nat.choose_symm hk, Nat.sub_sub_self hk,
    mul_comm]

theorem two_blocks (hp : p.Prime) (hr : 2 ≤ r) (hb : b < p) (w : ℕ → R p) :
    row 1 r (p+b) w =
      (∑ k ∈ range (b+1), term r (p+b) w k) +
      rescale (-1 : R p) (∑ k ∈ range (b+1), term r (p+b) w k) := by
  let f := term r (p+b) w
  have h : row 1 r (p+b) w = ∑ k ∈ range (p+(b+1)), f k := by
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
    simp only [f, term, A, hz, map_zero, zero_mul]
  rw [h, sum_range_add, hcut, map_sum]
  congr 1
  rw [← sum_range_reflect (fun k ↦ f (p+k)) (b+1), Nat.add_sub_cancel]
  apply sum_congr rfl
  intro k hk
  have hkb := mem_range_succ_iff.mp hk
  rw [show p+(b-k) = p+b-k by omega]
  exact reflected (by omega) w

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

theorem low_block (hp : p.Prime) (hb : b < p)
    (w : ℕ → R p) (D : R p) (r : ℕ)
    (h : ∀ i < b, w i = p*D*inv p i ∧ w (p+i) = p*D*inv p i) :
    (∑ k ∈ range (b+1), term r (p+b) w k) =
      side (fun i ↦ -w i) p ^ r * C ((ordinary r b : R p) + p*S p r b) := by
  rw [sum_congr rfl (fun k hk ↦ term_eq hp hb (mem_range_succ_iff.mp hk) w D r h)]
  rw [← Finset.mul_sum, sum_add_distrib, sum_add_distrib, ← Finset.sum_mul,
    ← Finset.mul_sum, ← Finset.mul_sum, ← map_sum, ← map_sum, ← map_sum,
    deformation_zero, map_zero, mul_zero, zero_mul, add_zero]
  congr 1
  rw [← map_mul, ← map_add]
  congr 1
  simp only [S, A, ordinary, Nat.cast_sum, Nat.cast_pow]

theorem row_square (hp : p.Prime) (hr : 2 ≤ r) (hb : b < p)
    (w : ℕ → R p) (D : R p)
    (h : ∀ i < b, w i = p*D*inv p i ∧ w (p+i) = p*D*inv p i) :
    row 1 r (p+b) w = C ((ordinary r b : R p) + p*S p r b) *
      (side (fun i ↦ -w i) p ^ r + side w p ^ r) := by
  rw [two_blocks hp hr hb w, low_block hp hb w D r h]
  simp only [map_mul, map_pow]
  have hs : rescale (-1 : R p) (side (fun i ↦ -w i) p) = side w p := by
    simp [side, rescale_geometric]
  rw [hs]
  have hc (a : R p) : rescale (-1:R p) (C a) = C a := by
    ext n
    cases n <;> simp [coeff_C]
  rw [hc]
  ring

/-- Pairing complementary nonzero residues kills the first harmonic
sum after multiplication by the prime, already over `ℤ/p²ℤ`. -/
theorem prime_harmonic (hp : p.Prime) (ho : 2 < p) :
    (p:R p) * H p (p-1) = 0 := by
  have hi (k : ℕ) (hk : k < p-1) :
      (p:R p) * inv p (p-2-k) = -((p:R p) * inv p k) := by
    have hu := unit hp (Nat.succ_pos k) (show k+1 < p by omega)
    have hv := unit hp (Nat.succ_pos (p-2-k)) (show p-2-k+1 < p by omega)
    have he : ((p-2-k+1:ℕ):R p) + ((k+1:ℕ):R p) = (p:R p) := by
      rw [← Nat.cast_add, show (p-2-k+1)+(k+1)=p by omega]
    apply eq_neg_iff_add_eq_zero.mpr
    apply hu.mul_left_cancel
    apply hv.mul_left_cancel
    rw [mul_zero, mul_zero]
    calc
      ((p-2-k+1:ℕ):R p) * (((k+1:ℕ):R p) *
          ((p:R p)*inv p (p-2-k)+(p:R p)*inv p k)) =
          (p:R p) * (((k+1:ℕ):R p) *
            (((p-2-k+1:ℕ):R p)*inv p (p-2-k)) +
            ((p-2-k+1:ℕ):R p) * (((k+1:ℕ):R p)*inv p k)) := by ring
      _ = (p:R p) * (((k+1:ℕ):R p)+((p-2-k+1:ℕ):R p)) := by
        rw [inv, inv, ZMod.mul_inv_of_unit _ hu, ZMod.mul_inv_of_unit _ hv,
          mul_one, mul_one]
      _ = 0 := by rw [add_comm, he, ← sq, nil]
  have hs := sum_range_reflect (fun k ↦ (p:R p)*inv p k) (p-1)
  have hs' : -(∑ k ∈ range (p-1), (p:R p)*inv p k) =
      ∑ k ∈ range (p-1), (p:R p)*inv p k := by
    calc
      _ = ∑ k ∈ range (p-1), (p:R p)*inv p (p-1-1-k) := by
        rw [← sum_neg_distrib]
        apply sum_congr rfl
        intro k hk
        simpa only [show p-1-1=p-2 by omega] using (hi k (mem_range.mp hk)).symm
      _ = _ := hs
  apply (unit hp (by decide : 0 < 2) ho).mul_left_cancel
  rw [mul_zero, H, Finset.mul_sum]
  linear_combination -hs'

/-- The long side has only its unique singular factor modulo the square. -/
theorem side_geometric (hp : p.Prime) (ho : 2 < p) :
    let M := Nat.lcmUpto (p+b)
    let D : R p := (M/p : ℕ)
    let w (i : ℕ) : R p := (M/(i+1) : ℕ)
    side w p = geometric D := by
  dsimp only
  let M := Nat.lcmUpto (p+b)
  let D : R p := (M/p : ℕ)
  let w (i : ℕ) : R p := (M/(i+1) : ℕ)
  have hpM : p ∣ M := Finset.dvd_lcm (f := id)
    (mem_Icc.mpr ⟨hp.pos, by omega⟩ : p ∈ Icc 1 (p+b))
  have hw (i : ℕ) (hi : i < p-1) : w i = p*D*inv p i := by
    have hu := unit hp (Nat.succ_pos i) (show i+1 < p by omega)
    have hd : i+1 ∣ M := succ_dvd_rowLCM (N := p+b) (by omega)
    apply hu.mul_left_cancel
    rw [mul_left_comm ((i+1:ℕ):R p) (p*D), inv, ZMod.mul_inv_of_unit _ hu, mul_one]
    simp only [w, D, ← Nat.cast_mul, Nat.succ_eq_add_one, Nat.mul_div_cancel' hpM,
      Nat.mul_div_cancel' hd]
  have hside : side w (p-1) = side (fun i ↦ p*D*inv p i) (p-1) := by
    apply prod_congr rfl
    intro i hi
    rw [hw i (mem_range.mp hi)]
  have hshort := short (p := p) 1 (p-1) 0 D
  simp only [side, range_zero, prod_empty, mul_one, pow_one, H, sum_empty,
    Nat.cast_one, sub_zero, one_mul] at hshort
  have hz : (p:R p)*D*(∑ i ∈ range (p-1), inv p i) = 0 := by
    rw [mul_right_comm, ← H, prime_harmonic hp ho, zero_mul]
  rw [hz, map_zero, zero_mul, add_zero] at hshort
  have hunit : side w (p-1) = 1 := by
    rw [hside]
    exact hshort
  change side w p = geometric D
  calc
    side w p = side w ((p-1)+1) := congrArg (side w) (by omega)
    _ = side w (p-1)*geometric (w (p-1)) := by simp only [side, prod_range_succ]
    _ = geometric D := by
      rw [hunit, one_mul]
      congr 1
      simp only [w, D, Nat.sub_add_cancel hp.pos]

/-- Every even deformation degree has the same scalar correction to the
ordinary first prime block. -/
theorem full_geometric (hp : p.Prime) (ho : 2 < p) (hr : 2 ≤ r) (hb : b < p) :
    let M := Nat.lcmUpto (p+b)
    let D : R p := (M/p : ℕ)
    let w (i : ℕ) : R p := (M/(i+1) : ℕ)
    row 1 r (p+b) w = C ((ordinary r b : R p) + p*S p r b) *
      (geometric (-D)^r + geometric D^r) := by
  dsimp only
  let M := Nat.lcmUpto (p+b)
  let D : R p := (M/p : ℕ)
  let w (i : ℕ) : R p := (M/(i+1) : ℕ)
  have hpos : side w p = geometric D := side_geometric (b := b) hp ho
  have hneg : side (fun i ↦ -w i) p = geometric (-D) := by
    have h := congrArg (rescale (-1:R p)) hpos
    simpa only [side, map_prod, rescale_geometric, neg_one_mul] using h
  rw [row_square hp hr hb w D (fun _ hi ↦ weight_short hp hb hi), hpos, hneg]

end
end BinomialPowerSums.Coincident.OrdinarySquare
