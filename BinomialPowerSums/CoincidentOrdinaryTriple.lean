import BinomialPowerSums.CoincidentOrdinaryBlocks
import BinomialPowerSums.CoincidentConvexity
import BinomialPowerSums.FullPrimeField

/-!
# Three ordinary companions at the same first positive index

The first correction modulo `p²` and the second full-prime block give
two independent directions for the cancelling combinations. The original
weight-two companion then supplies a third transcendental extension.
-/

namespace BinomialPowerSums.Coincident.OrdinaryBlocks
open Finset Filter PowerSeries Companions ArithmeticTransfer PrimeJet SharedPrime FullPrimeBlocks
open CompanionJets CoincidentConvexity
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section

theorem beta_height (s : ℕ) : β s = α s*(height (s+1)+9/4) := by
  rw [beta_formula, alpha_formula]
  have hden : (s:ℚ)+2 ≠ 0 := by positivity
  simp only [height, Nat.cast_add, Nat.cast_one]
  field_simp
  ring

theorem determinant_scalar_pos {s t u : ℕ} (hst : s < t) (htu : t < u) :
    0 < δ s t*(2*γ s u-δ s u)-(2*γ s t-δ s t)*δ s u := by
  have h := secant_det_pos (s := s+1) (r := t+1) (t := u+1) (by omega) (by omega) (by omega)
  simp only [Nat.cast_add, Nat.cast_one, add_sub_add_right_eq_sub] at h
  have ha (a : ℕ) : 0 < α a := by rw [alpha_formula]; positivity
  have he : δ s t*(2*γ s u-δ s u)-(2*γ s t-δ s t)*δ s u =
      32*(α s)^2*α t*α u*
        (((t:ℚ)-s)*(height (u+1)-height (s+1))-
          ((u:ℚ)-s)*(height (t+1)-height (s+1))) := by
    simp only [δ, γ, first_alpha, beta_height]
    ring
  rw [he]
  have hs := ha s
  have ht := ha t
  have hu := ha u
  exact mul_pos (by positivity) h

theorem directions_det_ne {s t u : ℕ} (hst : s < t) (htu : t < u) :
    A s t*(C (2*γ s u-δ s u)*(F s*F u)) ≠
      (C (2*γ s t-δ s t)*(F s*F t))*A s u := by
  intro he
  have hh := congrArg (coeff 1) he
  have hz (v : ℕ) : constantCoeff (A s v) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply]
    exact A_zero s v
  have hc (q : ℚ) (v : ℕ) : constantCoeff (C q*(F s*F v)) = q := by
    simp [F]
  have hl : coeff 1 (A s t*(C (2*γ s u-δ s u)*(F s*F u))) =
      δ s t*(2*γ s u-δ s u) := by
    rw [coeff_one_mul, A_one, hz, hc, mul_zero, add_zero]
  have hr : coeff 1 ((C (2*γ s t-δ s t)*(F s*F t))*A s u) =
      (2*γ s t-δ s t)*δ s u := by
    rw [coeff_one_mul, A_one, hz, hc, mul_zero, zero_add]
    ring
  rw [hl, hr] at hh
  have hp := determinant_scalar_pos hst htu
  rw [hh, sub_self] at hp
  exact hp.false

theorem cancelling_pair {s t u : ℕ} (hs : 1 ≤ s) (hst : s < t) (htu : t < u) :
    AlgebraicIndependent (field seeds)
      ![(liftQ (W s t 1) : LaurentSeries ℂ), (liftQ (W s u 1) : LaurentSeries ℂ)] := by
  exact independent_of_det (W_directions s t hs (by omega))
    (W_directions s u hs (by omega)) (directions_det_ne hst htu)
    (W_transcendental hst (by decide))

/-- Every ordered triple of ordinary first companions is algebraically
independent over the field of all seed derivatives of both families. -/
theorem ordinary_triple {s t u : ℕ} (hs : 2 ≤ s) (hst : s < t) (htu : t < u) :
    AlgebraicIndependent (field seeds)
      ![series (ordinaryCompanion (s+1) 1), series (ordinaryCompanion (t+1) 1),
        series (ordinaryCompanion (u+1) 1)] := by
  let x := ![(liftQ (W s t 1) : LaurentSeries ℂ), (liftQ (W s u 1) : LaurentSeries ℂ)]
  let a := (liftQ (U s 1) : LaurentSeries ℂ)
  have hx : AlgebraicIndependent (field seeds) x := cancelling_pair (by omega) hst htu
  have ha : Transcendental (Algebra.adjoin (field seeds) (Set.range x)) a := by
    apply over_adjoin
    apply (U_jump s (by decide : 0 < 1)).over_field tendsto_id
    rintro y (hy | ⟨i,rfl⟩)
    · exact seeds_uniform _ _ _ hy
    · fin_cases i
      · exact W_supported s t (by decide : 0 < 1)
      · exact W_supported s u (by decide : 0 < 1)
  have hopt : AlgebraicIndependent (field seeds) (fun o : Option (Fin 2) ↦ o.elim a x) :=
    (hx.option_iff_transcendental a).mpr ha
  let y : Option (Fin 2) → LaurentSeries ℂ := fun o ↦
    o.elim a ![(liftQ (U t 1) : LaurentSeries ℂ), (liftQ (U u 1) : LaurentSeries ℂ)]
  let B := Algebra.adjoin (field seeds) (Set.range y)
  have hUs : a ∈ B := Algebra.subset_adjoin (Set.mem_range_self (f := y) none)
  have hUt : (liftQ (U t 1) : LaurentSeries ℂ) ∈ B :=
    Algebra.subset_adjoin (Set.mem_range_self (f := y) (some 0))
  have hUu : (liftQ (U u 1) : LaurentSeries ℂ) ∈ B :=
    Algebra.subset_adjoin (Set.mem_range_self (f := y) (some 1))
  have hF (v : ℕ) (hv : 2 ≤ v) : (liftQ (F v) : LaurentSeries ℂ) ∈ B :=
    B.algebraMap_mem (⟨_,seed_mem hv⟩ : field seeds)
  have hW (v : ℕ) (hv : 2 ≤ v) (hUv : (liftQ (U v 1) : LaurentSeries ℂ) ∈ B) :
      (liftQ (W s v 1) : LaurentSeries ℂ) ∈ B := by
    let L := (algebraMap ℂ⟦X⟧ (LaurentSeries ℂ)).comp liftQ
    change L (W s v 1) ∈ B
    simp only [W, map_sub, map_mul, map_natCast]
    exact sub_mem (mul_mem (natCast_mem B _) (mul_mem (hF s hs) hUv))
      (mul_mem (natCast_mem B _) (mul_mem (hF v hv) hUs))
  have hy : AlgebraicIndependent (field seeds) y := by
    apply independent_of_mem_adjoin hopt
    intro o
    cases o with
    | none => exact hUs
    | some i =>
      fin_cases i
      · exact hW t (by omega) hUt
      · exact hW u (by omega) hUu
  have hfin := hy.comp (finSuccEquiv 2) (finSuccEquiv 2).injective
  convert hfin using 1
  funext i
  fin_cases i <;> simp only [Function.comp_apply, y, a, U, lift_mk] <;> rfl

/-- The first new concrete collision case: ordinary exponents three,
four and five at the same companion index. -/
theorem ordinary_three_four_five :
    AlgebraicIndependent (field seeds)
      ![series (ordinaryCompanion 3 1), series (ordinaryCompanion 4 1),
        series (ordinaryCompanion 5 1)] := ordinary_triple (by decide) (by decide) (by decide)

end
end BinomialPowerSums.Coincident.OrdinaryBlocks
