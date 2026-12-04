import BinomialPowerSums.CommonBasis
import BinomialPowerSums.DeformedSummation
import BinomialPowerSums.AlternatingShiftedLifting
import BinomialPowerSums.ShiftedLifting

/-! # Complex bases of the constructed common recurrences -/

namespace BinomialPowerSums.CompanionSolutionSpaces

open Polynomial Filter Finset CommonBasis Companions DeformationBridge

/-- Rational polynomial coefficients act on the complex-valued representatives
of rational solutions after scalar extension. -/
theorem solves_cast {m : ℕ} {P : Fin (m+1) → Polynomial ℚ} {u : ℕ → ℚ}
    (h : SolvesBackward P u) :
    SolvesBackward (fun i => (P i).map (Rat.castHom ℂ)) (fun n => (u n:ℂ)) := by
  let f := Rat.castHom ℂ
  have he i (n : ℕ) : ((P i).map f).eval (n:ℂ) = f ((P i).eval (n:ℚ)) := by
    simpa only [map_natCast] using Polynomial.eval_map_apply (f := f) (p := P i) (n : ℚ)
  filter_upwards [h] with n hn
  change ∑ i, ((P i).map f).eval (n:ℂ) * (u (n-i.val):ℂ) = 0
  simp only [he]
  simpa only [map_sum, map_mul, map_zero, f, Rat.coe_castHom] using congrArg f hn

/-- A single rational polynomial recurrence has the ordinary companions
as its full complex solution space of eventual germs. -/
theorem ordinary_common_basis (s : ℕ) :
    ∃ P : Fin (((s+1)+1)/2+1) → Polynomial ℚ, (∃ i, P i ≠ 0) ∧
      (∀ j : Fin (((s+1)+1)/2), SolvesBackward P (ordinaryCompanion (s+1) j.val)) ∧
      ∀ v : ℕ → ℂ, SolvesBackward (fun i => (P i).map (Rat.castHom ℂ)) v →
        (v : Germ (atTop : Filter ℕ) ℂ) ∈ Submodule.span ℂ (Set.range
          (fun j : Fin (((s+1)+1)/2) =>
            ((fun n => (ordinaryCompanion (s+1) j.val n : ℂ)) : Germ (atTop : Filter ℕ) ℂ))) := by
  obtain ⟨P,hP,h⟩ := ordinary_common_recurrence (r := s+1) (by omega)
  have hh (j : Fin (((s+1)+1)/2)) : SolvesBackward P (ordinaryCompanion (s+1) j.val) :=
    h j.val (by have := j.isLt; omega)
  refine ⟨P,hP,hh,?_⟩
  obtain ⟨a,ha⟩ := hP
  apply span_of_common_backward _ ⟨a,Polynomial.map_ne_zero ha⟩ _ (fun j => solves_cast (hh j))
    (ordinaryCompanion_linearIndependent s _)

/-- The alternating companions in the indicated range likewise span all
complex solution germs of one common rational recurrence. -/
theorem alternating_common_basis (s : ℕ) :
    ∃ P : Fin ((s+1)/2+1) → Polynomial ℚ, (∃ i, P i ≠ 0) ∧
      (∀ j : Fin ((s+1)/2), SolvesBackward P (alternatingCompanion (s+1) j.val)) ∧
      ∀ v : ℕ → ℂ, SolvesBackward (fun i => (P i).map (Rat.castHom ℂ)) v →
        (v : Germ (atTop : Filter ℕ) ℂ) ∈ Submodule.span ℂ (Set.range
          (fun j : Fin ((s+1)/2) =>
            ((fun n => (alternatingCompanion (s+1) j.val n : ℂ)) : Germ (atTop : Filter ℕ) ℂ))) := by
  obtain ⟨P,hP,h⟩ := alternating_common_recurrence (r := s+1) (by omega)
  have hh (j : Fin ((s+1)/2)) : SolvesBackward P (alternatingCompanion (s+1) j.val) :=
    h j.val (by have := j.isLt; omega)
  refine ⟨P,hP,hh,?_⟩
  obtain ⟨a,ha⟩ := hP
  apply span_of_common_backward _ ⟨a,Polynomial.map_ne_zero ha⟩ _ (fun j => solves_cast (hh j))
    (alternatingCompanion_linearIndependent s)

end BinomialPowerSums.CompanionSolutionSpaces
