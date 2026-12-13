import BinomialPowerSums.SharedPrimeAdjacent
import BinomialPowerSums.SharedPrimeIndependence
import BinomialPowerSums.CompanionJetsTower

/-!
# Two ordinary exponents at every positive stage

The adjacent-row congruence separates the pair at index `j` already over
all the seed derivatives and all the derivatives of ordinary companions of
smaller index. Thus the two ordinary exponents can be chosen independently
at every positive index. No upper cutoff in the index is necessary.
-/

namespace BinomialPowerSums.PrimeJet.SharedPrime

open Filter Companions CompanionJets PowerSeries
open scoped PowerSeries LaurentSeries RatFunc

noncomputable section

/-- Derivatives of all lower ordinary companions, with unrestricted exponent. -/
def lower (j : ℕ) : Set (LaurentSeries ℂ) :=
  {y | ∃ s i d, i < j ∧ jet (ordinaryCompanion (s+1) i) d = y}

/-- Arithmetic bound for arbitrary degree, including beyond the companion basis. -/
theorem ordinary_profile (s i d : ℕ) :
    Profile (.ordinary 0) i d ((PowerSeries.derivative ℚ)^[d] (U s i)) := by
  induction d with
  | zero =>
    filter_upwards with p hp n
    simp only [Function.iterate_zero_apply, U, coeff_mk, scale, one_mul, add_zero]
    have hd : (ordinaryCompanion (s+1) i n).den ∣ Nat.lcmUpto n ^ (2*i) := by
      apply den_dvd_of_clear
      simpa using ordinaryCompanion_integral (s+1) i n
    have hu := ord_mono (Rat.den_nz _) (pow_ne_zero _ (Nat.lcmUpto_ne_zero _)) hd p
    simpa [denExponent, Nat.factorization_pow, Nat.factorization_lcmUpto n hp] using hu
  | succ d ih =>
    rw [Function.iterate_succ_apply']
    exact ih.derivative

variable {s t j k : ℕ}

/-- The window can move up to one place to the right of `p`. -/
theorem lower_supported {M : ℕ → ℕ} (hM : ∀ p, M p ≤ p+1) (hk : 2*(j-1) ≤ k) :
    ∀ y ∈ seeds ∪ lower j, Supported M k y := by
  rintro y (hy | ⟨r,i,d,hi,rfl⟩)
  · exact seeds_uniform _ _ _ hy
  refine ⟨_, ?_, lift_derivatives (ordinaryCompanion (r+1) i) d⟩
  intro e
  filter_upwards [ordinary_profile r i d, eventually_gt_atTop (6*(e+d+1))]
    with p hp hlarge pp _ n hn
  apply (hp pp n).trans
  rw [scale, one_mul]
  by_cases h : n+d < p
  · rw [Nat.log_of_lt h, mul_zero]
    exact Nat.zero_le _
  have hm := hM p
  have hpow : n+d < p^2 := by
    apply lt_of_le_of_lt (by omega : n+d ≤ 2*p)
    rw [sq]
    exact Nat.mul_lt_mul_of_pos_right (by omega) pp.pos
  have hlog : p.log (n+d) < 2 :=
    (Nat.log_lt_iff_lt_pow pp.one_lt (by omega : n+d ≠ 0)).mpr hpow
  rw [allowance, if_neg (by omega)]
  exact (Nat.mul_le_mul_left _ (show p.log (n+d) ≤ 1 by omega)).trans (by rw [mul_one]; omega)

/-- The two successive jumps separate equal-index companions over every
lower ordinary companion, including their derivatives. -/
theorem ordinary_pair_over_lower (hs : 2 ≤ s) (hst : s < t) (hj : 0 < j) :
    AlgebraicIndependent (field (seeds ∪ lower j))
      ![series (ordinaryCompanion (s+1) j), series (ordinaryCompanion (t+1) j)] := by
  apply recover_pair hs hst (IntermediateField.adjoin.mono _ _ _ Set.subset_union_left)
  apply pair
  · exact (W_weak (by omega : 1 ≤ s) hst hj).over_field (tendsto_pivot s t j)
      (lower_supported (fun p ↦ (pivot_bounds _ _ _ p).2) le_rfl)
  · apply over_adjoin
    apply (U_jump s hj).over_field tendsto_id
    rintro y (hy | hy)
    · exact lower_supported (j := j) (M := id) (fun p ↦ Nat.le_succ p) (by omega) _ hy
    · rw [Set.mem_singleton_iff] at hy
      rw [hy]
      exact W_supported _ _ hj

/-- The pair at positive degree `2*(i+1)`; its exponents are `s+1,t+1`. -/
def block (s t i : ℕ) : Fin 2 → LaurentSeries ℂ :=
  ![series (ordinaryCompanion (s+1) (i+1)), series (ordinaryCompanion (t+1) (i+1))]

/-- A choice of two exponents at each positive index. -/
def paired (S T : ℕ → ℕ) (a : Σ _ : ℕ, Fin 2) :=
  block (S a.1) (T a.1) a.1 a.2

/-- Independence of the full two-exponent tower. Exponents are allowed
to vary with the stage, and only the two at the same stage must differ. -/
theorem paired_independent (S T : ℕ → ℕ) (hs : ∀ i, 2 ≤ S i) (hst : ∀ i, S i < T i) :
    AlgebraicIndependent (field seeds) (paired S T) := by
  let E (i : ℕ) : IntermediateField (field seeds) (LaurentSeries ℂ) :=
    IntermediateField.extendScalars (show field seeds ≤ field (seeds ∪ lower (i+1)) from
      IntermediateField.adjoin.mono _ _ _ Set.subset_union_left)
  apply independent_blocks (s := fun _ : ℕ ↦ 2) (fun i ↦ block (S i) (T i) i)
    E id Function.injective_id
  · intro i l hli a
    change l < i at hli
    change _ ∈ field (seeds ∪ lower (i+1))
    apply IntermediateField.subset_adjoin
    apply Set.mem_union_right
    fin_cases a
    · exact ⟨S l,l+1,0,by omega,rfl⟩
    · exact ⟨T l,l+1,0,by omega,rfl⟩
  · intro i
    exact ordinary_pair_over_lower (hs i) (hst i) (Nat.succ_pos i)

/-- In particular, all positive companions at any two fixed ordinary
exponents are simultaneously algebraically independent. -/
theorem two_exponents (hs : 2 ≤ s) (hst : s < t) :
    AlgebraicIndependent (field seeds) (paired (fun _ ↦ s) (fun _ ↦ t)) :=
  paired_independent _ _ (fun _ ↦ hs) (fun _ ↦ hst)

end

end BinomialPowerSums.PrimeJet.SharedPrime
