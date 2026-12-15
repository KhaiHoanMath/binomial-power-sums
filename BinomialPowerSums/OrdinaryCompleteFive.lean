import BinomialPowerSums.OrdinaryCompleteConvex

/-!
# A block of five coordinates with three repeated exponents

The three lower rows and both independent differences of upper rows
are separated by the three Euler directions, the odd prime velocity
and the weight direction.
-/

namespace BinomialPowerSums.Coincident.DigitTangent.Triples

open Finset PowerSeries HarmonicDigits AperyConstants WeightedPrimeBlocks
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section

local notation "R" => ℚ⟦X⟧

variable (s : Fin 3 → ℕ)

def lower (i : Fin 3) := unitRow (s i) 1
def upper (i : Fin 3) := unitRow (s i) 2
def labels (i : Fin 3) := s i + 1
def harmonics (i : Fin 3) := normalized (labels s i)
def five := values (lower s) (upper s)

private theorem unit_law (hs : ∀ i, 2 ≤ s i) (i : Fin 3) (j : ℕ) :
    Law (labels s) (2*j) (unitRow (s i) j)
      (fun k ↦ if k=i then euler (unitRow (s i) j) else 0) := by
  have hh := (Law.quotient (e:=labels s) i
    (by have := hs i; unfold labels; omega) (2*j)).smul (HigherIndex.amplitude (s i) j)⁻¹
  simp only [PowerSeries.smul_eq_C_mul,labels] at hh
  unfold unitRow ratio
  convert hh using 1
  funext k
  rw [DigitTangent.euler_mul,show euler (C (HigherIndex.amplitude (s i) j)⁻¹) = 0 by simp [euler]]
  split_ifs <;> simp

private theorem law_sub {e : Fin 3 → ℕ} {d : ℕ} {x y : R} {t u : Fin 3 → R}
    (hx : Law e d x t) (hy : Law e d y u) : Law e d (x-y) (t-u) := by
  convert hx.add (hy.smul (-1)) using 1
  · simp [sub_eq_add_neg]
  · funext i
    simp [sub_eq_add_neg]

theorem five_law (hs : ∀ i, 2 ≤ s i) (j : Fin 5) :
    Law (labels s) (weights j) (five s j) (derivatives (lower s) (upper s) j) := by
  fin_cases j
  · convert unit_law s hs 0 1 using 1 <;> try rfl
    funext i
    fin_cases i <;> simp [derivatives,lower]
  · convert unit_law s hs 1 1 using 1 <;> try rfl
    funext i
    fin_cases i <;> simp [derivatives,lower]
  · convert unit_law s hs 2 1 using 1 <;> try rfl
    funext i
    fin_cases i <;> simp [derivatives,lower]
  · convert law_sub (unit_law s hs 1 2) (unit_law s hs 0 2) using 1 <;> try rfl
    funext i
    fin_cases i <;> simp [derivatives,upper]
  · convert law_sub (unit_law s hs 2 2) (unit_law s hs 0 2) using 1 <;> try rfl
    funext i
    fin_cases i <;> simp [derivatives,upper]

theorem five_first (hs : ∀ i, 2 ≤ s i) (j : Fin 5) :
    First 3 (five s j) (odd (harmonics s) j) := by
  have h (i : Fin 3) : 1 ≤ s i := le_trans (by decide) (hs i)
  fin_cases j
  · exact low_first (s 0)
  · exact low_first (s 1)
  · exact low_first (s 2)
  · exact difference_first _ _ (h 1) (h 0)
  · exact difference_first _ _ (h 2) (h 0)

theorem five_zero (j : Fin 5) : constantCoeff (five s j) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply]
  have hl (i) : coeff 0 (lower s i) = 0 := (unit_normal _ _ (by decide : 0 < 1)).1
  have hu (i) : coeff 0 (upper s i) = 0 := (unit_normal _ _ (by decide : 0 < 2)).1
  simp only [coeff_zero_eq_constantCoeff_apply] at hl hu ⊢
  fin_cases j <;> simp [five,values,hl,hu]

theorem five_independent (hs : ∀ i, 2 ≤ s i) (hm : StrictMono s) :
    AlgebraicIndependent ℚ (five s) := by
  have he : Function.Injective (labels s) := fun _ _ h ↦ hm.injective (Nat.succ.inj h)
  have hr : ∀ i,3 ≤ labels s i := fun i ↦ Nat.succ_le_succ (hs i)
  apply gradient_test (five_zero s)
  intro P hp
  have hd := direction_zero he hr (five_law s hs) P hp
  apply trivial_kernel (x:=lower s) (y:=upper s) (H:=harmonics s)
    (fun i ↦ unit_normal (s i) 1 (by decide))
    (fun i ↦ unit_normal (s i) 2 (by decide)) (fun i ↦ normalized_zero _) ?_
    (fun j ↦ MvPolynomial.aeval (five s) (MvPolynomial.pderiv j P))
    (fun i ↦ congrFun hd i) (weight_gradient (five_law s hs) P hp)
    (prime_gradient (by decide : 0 < 3) (five_first s hs) P hp)
  simp only [harmonics,normalized_one,labels,lower,second_coeff]
  exact bend_minor (Nat.succ_pos _) (Nat.succ_lt_succ (hm (by decide : (0:Fin 3) < 1)))
    (Nat.succ_lt_succ (hm (by decide : (1:Fin 3) < 2)))

end
end BinomialPowerSums.Coincident.DigitTangent.Triples
