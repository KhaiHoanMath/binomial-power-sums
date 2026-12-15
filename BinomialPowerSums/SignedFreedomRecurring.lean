import BinomialPowerSums.SignedFreedomPair

/-!
# Repeated signed companions starting at the first positive index

The full-prime correction is polynomial in the normalized first
companion and its odd velocity. At the first stage the two indicated
exponents are scheduled for later indices. Their velocities are
therefore available for this polynomial change of variables.
-/

namespace BinomialPowerSums.SignedFreedom

open Finset PowerSeries Filter Companions Coincident HarmonicDigits SignedHarmonicDigits
  SignedPrescribed CompanionJets PrimeJet SharedPrime WeightedHalfPrimeBlocks
  Digits Tower
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

local notation "E" => field seeds
local notation "L" => LaurentSeries ℂ
variable {ι κ : Type*}

theorem correct_mem (s : ℕ) (hs : 3 ≤ s) (A : Subalgebra E L)
    (hx : rationalLift (HalfBlocks.row s 1) ∈ A)
    (hu : rationalLift (halfReduced s) ∈ A) :
    rationalLift (corrected s) ∈ A := by
  have hc (q : ℚ) : rationalLift (C q) ∈ A := by
    rw [rationalLift_C]
    exact A.algebraMap_mem (⟨_,SubfieldClass.ratCast_mem E q⟩ : E)
  have hI : rationalLift (halfInverse s) ∈ A :=
    A.algebraMap_mem (⟨_,half_inverse_field s (by omega)⟩ : E)
  have hX : rationalLift (X : ℚ⟦X⟧) ∈ A := by
    have h : rationalLift (X : ℚ⟦X⟧) ∈ E := by
      simpa only [rationalLift_apply,liftQ,PowerSeries.map_X] using
        FullPrimeBlocks.seedCoefficientRing_field FullPrimeBlocks.seedCoefficientRing_X
    exact A.algebraMap_mem (⟨_,h⟩ : E)
  have hH : rationalLift (halfNormalized s) ∈ A := by
    have h : C ((s:ℚ)+1) * halfReduced s = halfNormalized s := by
      rw [halfReduced,←mul_assoc,←map_mul,mul_one_div_cancel (by positivity),map_one,one_mul]
    rw [←h,map_mul]
    exact A.mul_mem (hc _) hu
  simp only [corrected,Digits.Y,map_mul,map_sub,map_pow]
  exact A.mul_mem (hc _) (A.sub_mem (A.mul_mem (hc _) (A.mul_mem hI hx))
    (A.mul_mem (A.mul_mem (A.sub_mem (hc _) (hc _)) hX) (A.pow_mem hH _)))

theorem replace_two (f : ι → L) (v w : Fin 2 → L)
    (h : AlgebraicIndependent E (Sum.elim f v))
    (hm : ∀ i, ∀ A : Subalgebra E L, w i ∈ A → (∀ i, f i ∈ A) → v i ∈ A) :
    AlgebraicIndependent E (Sum.elim f w) := by
  let q : Option (Option ι) → ι ⊕ Fin 2
    | none => .inr 0
    | some none => .inr 1
    | some (some i) => .inl i
  have hq : Function.Bijective q := by
    constructor
    · rintro (_|(_|i)) (_|(_|j)) he <;> simp [q] at he ⊢; exact he
    · rintro (i|i)
      · exact ⟨some (some i),rfl⟩
      · fin_cases i
        · exact ⟨none,rfl⟩
        · exact ⟨some none,rfl⟩
  let g (x y : L) := fun o : Option (Option ι) =>
    o.elim x (fun a => a.elim y f)
  have he (a : Fin 2 → L) : Sum.elim f a ∘ q = g (a 0) (a 1) := by
    funext z
    rcases z with _|(_|i) <;> rfl
  have h₀ := h.comp q hq.1
  rw [he] at h₀
  have h₁ : AlgebraicIndependent E (g (w 0) (v 1)) :=
    replace_one _ _ _ h₀ (fun B hx hB => hm 0 B hx (fun i => hB (some i)))
  let swap : Option (Option ι) → Option (Option ι)
    | none => some none
    | some none => none
    | some (some i) => some (some i)
  have hswap : Function.Involutive swap := by rintro (_|(_|i)) <;> rfl
  have exchange (x y : L) (hh : AlgebraicIndependent E (g x y)) :
      AlgebraicIndependent E (g y x) := by
    have hfun : g y x = g x y ∘ swap := by
      funext z
      rcases z with _|(_|i) <;> rfl
    rw [hfun]
    exact hh.comp swap hswap.injective
  have h₂ : AlgebraicIndependent E (g (w 1) (w 0)) :=
    replace_one _ _ _ (exchange _ _ h₁) (fun B hx hB => hm 1 B hx (fun i => hB (some i)))
  apply (algebraicIndependent_equiv (Equiv.ofBijective q hq)).mp
  change AlgebraicIndependent E (Sum.elim f w ∘ q)
  rw [he]
  exact exchange _ _ h₂

def firstRows (s t : ℕ) := ![HalfBlocks.row s 1, HalfBlocks.row t 1]

theorem first_pair (s j : ι → ℕ) (hs : ∀ i,3 ≤ s i) (hsi : Function.Injective s)
    (hj : ∀ i,0 < j i) (a b : ι) (hab : s a < s b) (ha : 1 < j a) (hb : 1 < j b) :
    AlgebraicIndependent E (Sum.elim (fun i => rationalLift (Tower.stage s j 1 i))
      (fun i => rationalLift (firstRows (s a) (s b) i))) := by
  have hv (i : Fin 2) : First 1 (Digits.pair (s a) (s b) i) 0 := by
    fin_cases i
    · exact corrected_fixed (hs a)
    · exact corrected_fixed (hs b)
  have h := start s j hs hj _ hv (corrected_pair (hs a) hab s hs hsi)
  refine replace_two _ _ _ h ?_
  intro i A hx hA
  have hu (z) (hz : 1 < j z) : rationalLift (halfReduced (s z)) ∈ A := by
    have hu' := hA z
    rwa [Tower.stage,if_neg hz.not_ge] at hu'
  fin_cases i
  · exact correct_mem _ (hs a) _ hx (hu a ha)
  · exact correct_mem _ (hs b) _ hx (hu b hb)

theorem first_claim (s : ℕ) (hs : 3 ≤ s) :
    ∀ m,0 < m → ∃ u,First (2*m-1) (HalfBlocks.row s 1) u := by
  intro m hm
  have hX : First 1 X 0 := by
    apply First.const (by decide)
    apply of_integral
    intro n
    rw [coeff_X]
    split
    · exact ⟨1,by simp⟩
    · exact ⟨0,by simp⟩
  have h := (shifted_first s 1 (by omega) (by decide)).mul hX
  rw [shifted_row_eq s 1 (by decide)] at h
  by_cases he : m=1
  · subst m
    exact ⟨_,h⟩
  · exact ⟨0,h.raise (by omega)⟩


/-- Two extra signed rows can recur at every positive level, including
one, before their terminal indices. The exponents chosen at different
levels may be unrelated. -/
theorem signed_repeated (e j : ι → ℕ) (he : Function.Injective e)
    (hj : ∀ i,0 < j i) (hw : ∀ i,j i < e i/2)
    (q w : ι) (hqw : e q < e w) (hq : 1 < j q) (hw' : 1 < j w)
    (a b : κ → ι) (k : κ → ℕ) (hab : ∀ i,e (a i) < e (b i))
    (hk : ∀ i,2 ≤ k i) (ha : ∀ i,k i < j (a i)) (hb : ∀ i,k i < j (b i))
    (hki : Function.Injective k) :
    AlgebraicIndependent E
      (Sum.elim (fun i => series (alternatingCompanion (e i) (j i)))
        (Sum.elim (fun z : κ × Bool => series (alternatingCompanion
          (e (Tower.choose a b z)) (index k z)))
          (fun i : Fin 2 => series (alternatingCompanion (e (![q,w] i)) 1)))) := by
  let s := fun i => e i - 1
  have hs (i) : 3 ≤ s i := by dsimp [s]; have := hj i; have := hw i; omega
  have heq (i) : s i + 1 = e i := by dsimp [s]; have := hj i; have := hw i; omega
  have hsi : Function.Injective s := by
    intro i l hil
    apply he
    rw [← heq i,← heq l,hil]
  have lt (i l : ι) (h : e i < e l) : s i < s l := by
    rw [←heq,←heq] at h
    exact Nat.lt_of_succ_lt_succ h
  have hv (m : ℕ) (hm : 0 < m) (i : Fin 2) :
      ∃ u,First (2*m-1) (firstRows (s q) (s w) i) u := by
    fin_cases i
    · exact first_claim _ (hs q) m hm
    · exact first_claim _ (hs w) m hm
  have h := pairs_of_start s j hs hj (fun i => by rw [heq]; exact hw i) a b k
    (fun i => lt _ _ (hab i)) hk ha hb hki _
    hv (first_pair s j hs hsi hj q w (lt _ _ hqw) hq hw')
  have hrow (i m) : rationalLift (HalfBlocks.row (s i) m) =
      series (alternatingCompanion (e i) m) := by
    rw [HalfBlocks.row,heq,rationalLift_apply,lift_mk]
  have hfirst : (fun i => rationalLift (firstRows (s q) (s w) i)) =
      (fun i : Fin 2 => series (alternatingCompanion (e (![q,w] i)) 1)) := by
    funext i
    fin_cases i
    · exact hrow q 1
    · exact hrow w 1
  simpa only [Tower.rows,hrow,hfirst] using h

end
end BinomialPowerSums.SignedFreedom
