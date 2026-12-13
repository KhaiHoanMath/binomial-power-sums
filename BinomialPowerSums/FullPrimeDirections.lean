import BinomialPowerSums.FullPrimeProduct

/-! # Two derivations detected by full-prime coefficients

The second block alone has a cross term. Subtracting the iterated
first block from twice the second gives a second Leibniz rule.
We use graphs of operations, so no global domain invariant under
the first operation is required.
-/
namespace BinomialPowerSums.FullPrimeBlocks
open PowerSeries Filter Finset ArithmeticTransfer PrimeJet Companions
open scoped PowerSeries
noncomputable section

variable {x y a b c d : ℚ⟦X⟧}

def Directions (x a b : ℚ⟦X⟧) : Prop :=
  ∃ z v, Both x a z ∧ First a v ∧ b = 2*z-v

theorem Directions.zero (h : Directions 0 a b) : a = 0 ∧ b = 0 := by
  obtain ⟨z,v,hz,hv,rfl⟩ := h
  have ha := hz.val.zero
  subst a
  rw [hz.second.zero,hv.val.zero]
  simp

theorem Directions.add (h : Directions x a b) (g : Directions y c d) :
    Directions (x+y) (a+c) (b+d) := by
  obtain ⟨z,v,hz,hv,rfl⟩ := h
  obtain ⟨u,t,hu,ht,rfl⟩ := g
  exact ⟨_,_,hz.add hu,hv.add ht,by ring⟩

theorem Directions.mul (h : Directions x a b) (g : Directions y c d) :
    Directions (x*y) (a*y+x*c) (b*y+x*d) := by
  obtain ⟨z,v,hz,hv,rfl⟩ := h
  obtain ⟨u,t,hu,ht,rfl⟩ := g
  exact ⟨_,_,hz.mul hu,(hv.mul hu.toFirst).add (hz.toFirst.mul ht),by ring⟩

private theorem coeff_integral (h : x ∈ rationalRing window 0) (d : ℕ) :
    ∀ᶠ p : ℕ in atTop, p.Prime → ∀ n ≤ 2*p+d, padicNorm p (coeff n x) ≤ 1 := by
  filter_upwards [h d,eventually_gt_atTop (3*d)] with p g hg hp n hn
  have he := g hp (by dsimp [window]; omega) n hn
  simp [allowance] at he
  have hd : ¬ p ∣ (coeff n x).den := by
    intro hd
    have ht := hp.factorization_pos_of_dvd (Rat.den_ne_zero _) hd
    exact (Nat.ne_of_gt ht) he
  let : Fact p.Prime := ⟨hp⟩
  exact (by
    rw [← Rat.num_div_den (coeff n x), padicNorm.div, (padicNorm.nat_eq_one_iff _).mpr hd,div_one]
    exact padicNorm.of_int _)

theorem Both.const (h : x ∈ rationalRing window 0) : Both x 0 0 := by
  have hall (k : ℕ) (hk : 1 ≤ k) (hu : k ≤ 2) : AtBlock k x 0 := by
    intro n
    unfold Tracks
    filter_upwards [coeff_integral h n] with p g hp
    let : Fact p.Prime := ⟨hp⟩
    have hi : k*m p+n ≤ 2*p+n := by
      have := Nat.mul_le_mul_right (m p) hu
      unfold m at *
      omega
    simp only [map_zero,sub_zero]
    have ht : padicNorm p (w p ^ k) < 1 := by
      interval_cases k
      · simpa using w_small hp
      · rw [sq,padicNorm.mul]
        exact (mul_le_of_le_one_right (padicNorm.nonneg _) (w_small hp).le).trans_lt (w_small hp)
    rw [padicNorm.mul]
    exact (mul_le_of_le_one_right (padicNorm.nonneg _) (g hp _ hi)).trans_lt ht
  refine ⟨⟨?_,hall 1 le_rfl (by decide)⟩,hall 2 (by decide) le_rfl⟩
  filter_upwards [coeff_integral h 0] with p g hp
  let : Fact p.Prime := ⟨hp⟩
  unfold m
  constructor
  · intro n hn
    exact g hp n (by omega)
  · intro n hn
    rw [padicNorm.mul]
    exact mul_le_one₀ (w_small hp).le (padicNorm.nonneg _) (g hp n (by omega))

theorem Directions.const (h : x ∈ rationalRing window 0) : Directions x 0 0 :=
  ⟨_,_,Both.const h,(Both.const (zero_mem (rationalRing window 0))).toFirst,by simp⟩

end
end BinomialPowerSums.FullPrimeBlocks
