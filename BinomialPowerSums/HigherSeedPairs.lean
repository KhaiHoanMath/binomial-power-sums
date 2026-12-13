import BinomialPowerSums.HigherJetIndependence
import BinomialPowerSums.HigherJetRatioRational
import BinomialPowerSums.PrimeJetFranelJets
import BinomialPowerSums.SeedArithmeticLower
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
# Algebraic independence of higher seed-derivative pairs

For every exponent at least three in either family, two seed derivatives
are algebraically independent exactly when they are linearly independent
over the rational-function field. Lucas reduction makes algebraic
quotients rational, and projective scaling excludes additional relations.

Every pair below the actual least differential order is therefore
independent. The established arithmetic order bound supplies an explicit
unconditional range in both families; the range can be empty at the
smallest widths. These are pairwise statements; they do not assert
independence of a full higher jet.
-/

namespace BinomialPowerSums.LucasRelations

open CompanionJets PrimeJet DifferentialBound
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section
set_option backward.isDefEq.respectTransparency false

local notation "K" => RatFunc ℂ
local notation "L" => LaurentSeries ℂ

/-- The constant term of every higher seed derivative is nonzero. -/
theorem seed_derivative_constant_ne_zero (f : Label) (k : ℕ) :
    PowerSeries.constantCoeff ((PowerSeries.derivative ℤ)^[k] (seed f)) ≠ 0 := by
  rw [PowerSeries.constantCoeff_iterate_derivative]
  apply mul_ne_zero
  · exact_mod_cast Nat.factorial_ne_zero k
  · cases f with
    | ordinary s =>
      simp only [seed,PowerSeries.coeff_mk]
      change (ordinary (s+3) k : ℤ) ≠ 0
      exact_mod_cast (ordinary_pos (s+3) k).ne'
    | alternating s =>
      simp only [seed,PowerSeries.coeff_mk]
      change alternating (s+3) k ≠ 0
      exact (TorusSymbol.alternating_pos (by omega : 2 ≤ s+3) k).ne'

private def complexPolynomial (P : Polynomial ℤ) : K :=
  algebraMap (Polynomial ℂ) K (P.map (Int.castRingHom ℂ))

private theorem complexPolynomial_ne_zero {P : Polynomial ℤ} (hP : P ≠ 0) :
    complexPolynomial P ≠ 0 := by
  apply (map_ne_zero_iff _ (RatFunc.algebraMap_injective ℂ)).mpr
  simpa only [Polynomial.map_zero] using
    (Polynomial.map_injective (Int.castRingHom ℂ)
      (fun a b h => Int.cast_injective (α := ℂ) h)).ne hP

private theorem complexSeries_polynomial (P : Polynomial ℤ) :
    complexSeries (P : ℤ⟦X⟧) = algebraMap K L (complexPolynomial P) := by
  change (PowerSeries.map (Int.castRingHom ℂ) (P : ℤ⟦X⟧) : L) =
    ((P.map (Int.castRingHom ℂ) : K) : L)
  rw [← Polynomial.polynomial_map_coe,← RatFunc.coe_coe]

private theorem seed_quotient_rational_of_le (f : Label) (k l : ℕ) (hkl : k ≤ l)
    (ha : IsAlgebraic K
      (jet (f.companion f.seedIndex) l / jet (f.companion f.seedIndex) k)) :
    ∃ a : K, jet (f.companion f.seedIndex) l =
      (a : L)*jet (f.companion f.seedIndex) k := by
  have ha' : IsAlgebraic K
      (complexSeries ((PowerSeries.derivative ℤ)^[l] (seed f)) /
        complexSeries ((PowerSeries.derivative ℤ)^[k] (seed f))) := by
    simpa only [complex_seed_derivative] using ha
  obtain ⟨U,V,hU,he⟩ := (seed_digits f).derivative_quotient_rational k l hkl
    (seed_derivative_constant_ne_zero f k) ha'
  have hm := congrArg complexSeries he
  simp only [map_mul,complexSeries_polynomial,complex_seed_derivative] at hm
  have hUn : (complexPolynomial U : L) ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap K L).injective).mpr (complexPolynomial_ne_zero hU)
  refine ⟨complexPolynomial V / complexPolynomial U,?_⟩
  calc
    jet (f.companion f.seedIndex) l =
        ((complexPolynomial U : L)*jet (f.companion f.seedIndex) l) /
          (complexPolynomial U : L) := (mul_div_cancel_left₀ _ hUn).symm
    _ = ((complexPolynomial V : L)*jet (f.companion f.seedIndex) k) /
          (complexPolynomial U : L) := by rw [hm]
    _ = _ := by rw [map_div₀]; ring

/-- An algebraic ratio of any two derivatives of an actual seed is a
rational function. The derivative orders are arbitrary. -/
theorem seed_jet_quotient_rational (f : Label) (k l : ℕ)
    (ha : IsAlgebraic K
      (jet (f.companion f.seedIndex) l / jet (f.companion f.seedIndex) k)) :
    ∃ a : K, jet (f.companion f.seedIndex) l =
      (a : L)*jet (f.companion f.seedIndex) k := by
  by_cases hkl : k ≤ l
  · exact seed_quotient_rational_of_le f k l hkl ha
  have ha' : IsAlgebraic K
      (jet (f.companion f.seedIndex) k / jet (f.companion f.seedIndex) l) := by
    simpa only [inv_div] using ha.inv
  obtain ⟨a,he⟩ := seed_quotient_rational_of_le f l k (by omega) ha'
  have han : (a : L) ≠ 0 := by
    intro hz
    exact seed_jet_ne_zero f k (by rw [he,hz,zero_mul])
  refine ⟨a⁻¹,?_⟩
  rw [map_inv₀,he,inv_mul_cancel_left₀ han]

private theorem derivative_ratio_mem_projective (f : Label) (k l : ℕ) :
    jet (f.companion f.seedIndex) l / jet (f.companion f.seedIndex) k ∈
      allProjectiveSeedJets := by
  have he : jet (f.companion f.seedIndex) l / jet (f.companion f.seedIndex) k =
      projectiveSeedJet f l / projectiveSeedJet f k := by
    unfold projectiveSeedJet
    field_simp [seed_series_ne_zero f,seed_jet_ne_zero f k]
  rw [he]
  exact allProjectiveSeedJets.div_mem
    (IntermediateField.subset_adjoin K _ (Set.mem_range_self (f,l)))
    (IntermediateField.subset_adjoin K _ (Set.mem_range_self (f,k)))

/-- Projective scaling reduces independence of a derivative pair to
transcendence of its quotient. -/
theorem seed_jet_pair_of_transcendental_ratio (f : Label) (k l : ℕ)
    (ht : Transcendental K
      (jet (f.companion f.seedIndex) l / jet (f.companion f.seedIndex) k)) :
    AlgebraicIndependent K
      ![jet (f.companion f.seedIndex) k,jet (f.companion f.seedIndex) l] := by
  let q := jet (f.companion f.seedIndex) l / jet (f.companion f.seedIndex) k
  let E := IntermediateField.adjoin K ({q} : Set L)
  have hle : E ≤ allProjectiveSeedJets := by
    apply IntermediateField.adjoin_le_iff.mpr
    intro x hx
    have hx' : x = q := Set.mem_singleton_iff.mp hx
    rw [hx']
    exact derivative_ratio_mem_projective f k l
  have hg : Transcendental allProjectiveSeedJets (jet (f.companion f.seedIndex) k) :=
    (selected_seed_jets_over_all_projective id Function.injective_id (fun _ => k)).transcendental f
  have hge : Transcendental E (jet (f.companion f.seedIndex) k) :=
    hg.of_tower_top_of_subalgebra_le hle
  apply pair_independent _ (1 : K) q ht _ hge
  simp [q]

/-- For any two higher derivatives of either seed family, linear
independence and algebraic independence over ℂ(z) are equivalent. -/
theorem seed_jet_pair_iff_linearIndependent (f : Label) (k l : ℕ) :
    AlgebraicIndependent K
      ![jet (f.companion f.seedIndex) k,jet (f.companion f.seedIndex) l] ↔
    LinearIndependent K
      ![jet (f.companion f.seedIndex) k,jet (f.companion f.seedIndex) l] := by
  constructor
  · exact AlgebraicIndependent.linearIndependent
  intro hi
  apply seed_jet_pair_of_transcendental_ratio f k l
  intro ha
  obtain ⟨a,he⟩ := seed_jet_quotient_rational f k l ha
  apply (LinearIndependent.pair_iff' (seed_jet_ne_zero f k)).mp hi a
  simpa only [Algebra.smul_def] using he.symm

end
end BinomialPowerSums.LucasRelations

namespace BinomialPowerSums.LucasRelations

open CompanionJets DifferentialBound
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section

local notation "K" => RatFunc ℂ
local notation "L" => LaurentSeries ℂ

/-- A rational proportionality between two distinct jets gives an
annihilator of order at most the later derivative. -/
theorem complex_order_of_two_jets (u : ℕ → ℚ) {k l : ℕ} (hkl : k < l) (a : K)
    (he : jet u l = (a : L)*jet u k) :
    HasComplexOrderAtMost l (PowerSeries.mk u) := by
  let ik : Fin (l+1) := ⟨k,by omega⟩
  let il : Fin (l+1) := Fin.last l
  let R (i : Fin (l+1)) : K := (if i=il then 1 else 0) - (if i=ik then a else 0)
  have hne : il ≠ ik := by
    intro h
    have hh := congrArg Fin.val h
    simp only [il,ik,Fin.val_last] at hh
    omega
  refine ⟨R,⟨il,by simp [R,hne]⟩,?_⟩
  have hmap : PowerSeries.map (Rat.castHom ℂ) (PowerSeries.mk u) =
      PowerSeries.mk (fun n => (u n : ℂ)) := by
    ext n
    simp
  rw [hmap]
  change (∑ i : Fin (l+1), (R i : L)*jet u i.val) = 0
  have hR (i : Fin (l+1)) : (R i : L) =
      (if i=il then 1 else 0) - (if i=ik then (a : L) else 0) := by
    dsimp only [R]
    split_ifs <;> simp
  simp_rw [hR]
  simp only [sub_mul,ite_mul,one_mul,zero_mul,Finset.sum_sub_distrib,
    Finset.sum_ite_eq',Finset.mem_univ,if_true]
  exact sub_eq_zero.mpr he

/-- Any two distinct derivatives below the actual least differential
order are algebraically independent. No predicted higher order is used. -/
theorem seed_jet_pair_below_order (f : Label) {k l : ℕ} (hkl : k < l)
    (ho : ¬ HasComplexOrderAtMost l (PowerSeries.mk (f.companion f.seedIndex))) :
    AlgebraicIndependent K
      ![jet (f.companion f.seedIndex) k,jet (f.companion f.seedIndex) l] := by
  apply seed_jet_pair_of_transcendental_ratio f k l
  intro ha
  obtain ⟨a,he⟩ := seed_jet_quotient_rational f k l ha
  exact ho (complex_order_of_two_jets _ hkl a he)

/-- The established arithmetic lower bound supplies an unconditional
pair theorem for every exponent in both families. -/
theorem seed_jet_pair_below_arithmetic_bound (f : Label) {k l : ℕ} (hkl : k < l)
    (hl : l < 2*(f.width-1)) :
    AlgebraicIndependent K
      ![jet (f.companion f.seedIndex) k,jet (f.companion f.seedIndex) l] :=
  seed_jet_pair_below_order f hkl
    (fun h => hl.not_ge (SeedArithmeticLower.seed_complex_order f h))

end
end BinomialPowerSums.LucasRelations
