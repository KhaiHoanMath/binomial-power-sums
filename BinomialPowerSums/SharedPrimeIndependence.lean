import BinomialPowerSums.SharedPrimeBlocks

/-!
# Algebraic independence of two companions of equal positive index

The two-block determinant gives a nonintegral coefficient of the cancelling
combination `W` no later than `2*p`. Its first nonintegral coefficient is a
jump over the field of all seed derivatives. The entire first prime block of
`W` satisfies the smaller denominator bound needed to then adjoin a single
ordinary companion of the original weight. These two successive jumps
separate a pair of exponents without monodromy hypotheses.
-/

namespace BinomialPowerSums.PrimeJet.SharedPrime

open Companions PowerSeries Filter CompanionJets
open scoped PowerSeries LaurentSeries RatFunc

noncomputable section

variable {s t j : ℕ}

/-- Every seed derivative has an integral window along *any* index function. -/
theorem seeds_uniform (M : ℕ → ℕ) (k : ℕ) :
    ∀ y ∈ seeds, Supported M k y := by
  rintro _ ⟨f,i,hi,d,rfl⟩
  refine ⟨_, ?_, lift_derivatives (f.companion i) d⟩
  intro e
  filter_upwards [(companion_row f i).profile_derivatives d] with p hp pp _ n _
  have h := hp pp n
  rw [hi, mul_zero, zero_mul] at h
  exact h.trans (Nat.zero_le _)

/-- A variable upper bound for the first nonintegral coefficient suffices
when all elements in the generating set satisfy integral windows. -/
theorem jump_of_peak {x : ℚ⟦X⟧}
    (h : ∀ᶠ p : ℕ in atTop, p.Prime →
      (∀ n < p, denExponent p (coeff n x) = 0) ∧ ∃ n, 0 < denExponent p (coeff n x)) :
    ∃ M : ℕ → ℕ, Tendsto M atTop atTop ∧ Jump M 0 x := by
  classical
  let P (p n : ℕ) := p ≤ n ∧ 0 < denExponent p (coeff n x)
  let M (p : ℕ) := if he : ∃ n, P p n then Nat.find he else p
  have hM (p : ℕ) : p ≤ M p := by
    unfold M
    split
    · exact (Nat.find_spec ‹∃ n, P p n›).1
    · exact le_rfl
  refine ⟨M, tendsto_atTop_mono hM tendsto_id, ?_⟩
  filter_upwards [h] with p hp pp
  obtain ⟨hsmall,n,hn⟩ := hp pp
  have he : ∃ n, P p n := ⟨n, le_of_not_gt fun hlt ↦ hn.ne' (hsmall n hlt), hn⟩
  rw [show M p = Nat.find he from dif_pos he]
  refine ⟨?_, (Nat.find_spec he).2⟩
  intro i hi
  by_cases hip : i < p
  · exact hsmall i hip
  · exact Nat.eq_zero_of_not_pos fun hpos ↦ Nat.find_min he hi ⟨le_of_not_gt hip,hpos⟩

theorem W_transcendental (hst : s < t) (hj : 0 < j) :
    Transcendental (field seeds) (liftQ (W s t j) : LaurentSeries ℂ) := by
  have h : ∀ᶠ p : ℕ in atTop, p.Prime →
      (∀ n < p, denExponent p (coeff n (W s t j)) = 0) ∧
        ∃ n, 0 < denExponent p (coeff n (W s t j)) := by
    filter_upwards [eventually_gt_atTop 2, eventually_gt_atTop (det s t j).natAbs]
      with p ho hd hp
    exact ⟨fun _ hn ↦ W_before _ _ _ hp hn,
      2*p, lt_of_lt_of_le (by omega : 0 < 2*j) (W_peak hst hp ho hj hd)⟩
  obtain ⟨M,hM,hj'⟩ := jump_of_peak h
  exact hj'.over_field hM (seeds_uniform M 0)

theorem W_supported (s t : ℕ) (hj : 0 < j) :
    Supported id (2*j-1) (liftQ (W s t j) : LaurentSeries ℂ) := by
  refine ⟨_, ?_, rfl⟩
  intro d
  filter_upwards [eventually_gt_atTop 2] with p ho hp hd n hn
  simp only [id] at hd hn ⊢
  unfold allowance
  split
  · exact le_of_eq (W_before s t j hp (by omega))
  · have h := W_drop s t hp ho hj (show n < 2*p by omega)
    omega

theorem U_jump (s : ℕ) (hj : 0 < j) : Jump id (2*j-1) (U s j) := by
  filter_upwards [eventually_gt_atTop (2 * (s+2*j).choose s)] with p hgt hp
  refine ⟨fun n hn ↦ before s j hp hn, ?_⟩
  have hpos : 0 < 2 * (s+2*j).choose s := Nat.mul_pos (by decide) (Nat.choose_pos (by omega))
  have hgood : ¬p ∣ 2 * (s+2*j).choose s := fun h ↦ hgt.not_ge (Nat.le_of_dvd hpos h)
  have he := ordinaryCompanion_primePower_exponent hp s j 1 hgood
  rw [pow_one, mul_one] at he
  rw [id, U, coeff_mk, he]
  omega

theorem pair {K L : Type*} [Field K] [Field L] [Algebra K L] {x y : L}
    (hx : Transcendental K x) (hy : Transcendental (Algebra.adjoin K ({x} : Set L)) y) :
    AlgebraicIndependent K ![x,y] := by
  rw [AlgebraicIndependent.iff_transcendental_adjoin_image 1]
  constructor
  · let : Subsingleton {i : Fin 2 // i ≠ 1} :=
      ⟨by rintro ⟨i,hi⟩ ⟨k,hk⟩; apply Subtype.ext; dsimp; omega⟩
    exact (algebraicIndependent_singleton_iff (⟨0,by decide⟩ : {i : Fin 2 // i ≠ 1})).mpr hx
  · rw [show ({1}ᶜ : Set (Fin 2)) = {0} by ext i; fin_cases i <;> simp, Set.image_singleton]
    exact hy

/-- The cancelling combination and an original companion are independent,
even with every seed derivative in the ground field. -/
theorem W_U_independent (hst : s < t) (hj : 0 < j) :
    AlgebraicIndependent (field seeds)
      ![(liftQ (W s t j) : LaurentSeries ℂ), (liftQ (U s j) : LaurentSeries ℂ)] := by
  apply pair (W_transcendental hst hj)
  apply over_adjoin
  apply (U_jump s hj).over_field tendsto_id
  rintro y (hy | hy)
  · exact seeds_uniform _ _ _ hy
  · rw [Set.mem_singleton_iff] at hy
    rw [hy]
    exact W_supported _ _ hj

theorem seed_mem (hs : 2 ≤ s) :
    (liftQ (F s) : LaurentSeries ℂ) ∈ field seeds := by
  obtain ⟨k,rfl⟩ : ∃ k, s = k+2 := ⟨s-2,by omega⟩
  apply IntermediateField.subset_adjoin
  refine ⟨.ordinary k, ⟨0,by simp [Label.width]⟩, rfl, 0, ?_⟩
  rw [F, lift_mk]
  change series (ordinaryCompanion (k+3) 0) = _
  congr 1
  funext n
  exact ordinaryCompanion_zero (k+3) n

/-- Convert independence of the cancelling combination and one companion
to independence of the two original companions over a larger field. -/
theorem recover_pair {S : Set (LaurentSeries ℂ)} (hs : 2 ≤ s) (hst : s < t)
    (hS : field seeds ≤ field S)
    (h : AlgebraicIndependent (field S)
      ![(liftQ (W s t j) : LaurentSeries ℂ), (liftQ (U s j) : LaurentSeries ℂ)]) :
    AlgebraicIndependent (field S)
      ![series (ordinaryCompanion (s+1) j), series (ordinaryCompanion (t+1) j)] := by
  rw [← lift_mk, ← lift_mk]
  let y := ![(liftQ (U s j) : LaurentSeries ℂ), (liftQ (U t j) : LaurentSeries ℂ)]
  let A := Algebra.adjoin (field S) (Set.range y)
  have hu : (liftQ (U s j) : LaurentSeries ℂ) ∈ A :=
    Algebra.subset_adjoin (Set.mem_range_self (f := y) 0)
  have hv : (liftQ (U t j) : LaurentSeries ℂ) ∈ A :=
    Algebra.subset_adjoin (Set.mem_range_self (f := y) 1)
  have hf (r : ℕ) (hr : 2 ≤ r) : (liftQ (F r) : LaurentSeries ℂ) ∈ A :=
    A.algebraMap_mem (⟨_, hS (seed_mem hr)⟩ : field S)
  change AlgebraicIndependent (field S) y
  apply independent_of_mem_adjoin h
  intro i
  fin_cases i
  · change (liftQ (W s t j) : LaurentSeries ℂ) ∈ A
    let L := (algebraMap ℂ⟦X⟧ (LaurentSeries ℂ)).comp liftQ
    change L (W s t j) ∈ A
    simp only [W, map_sub, map_mul, map_natCast]
    exact sub_mem (mul_mem (natCast_mem A _) (mul_mem (hf s hs) hv))
      (mul_mem (natCast_mem A _) (mul_mem (hf t (by omega)) hu))
  · exact hu

/-- Two ordinary companions of the same positive index and distinct
exponents `s+1,t+1 ≥ 3` are algebraically independent over the field
generated by every derivative of every seed of both families. -/
theorem ordinary_pair (hs : 2 ≤ s) (hst : s < t) (hj : 0 < j) :
    AlgebraicIndependent (field seeds)
      ![series (ordinaryCompanion (s+1) j), series (ordinaryCompanion (t+1) j)] :=
  recover_pair hs hst le_rfl (W_U_independent hst hj)

end

end BinomialPowerSums.PrimeJet.SharedPrime
