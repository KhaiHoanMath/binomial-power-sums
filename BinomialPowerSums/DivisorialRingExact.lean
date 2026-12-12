import BinomialPowerSums.DivisorialRingSequence
import BinomialPowerSums.LogKatzOdaExact
import BinomialPowerSums.DivisorialAdaptedBasis

/-! # Exactness of the logarithmic Katz–Oda sequence

Test the positive-degree presheaf sequence on adapted affine charts.
In degree zero the projection is already an isomorphism. This proves
short exactness on sheaves simultaneously for every filtration term
and for the unrestricted logarithmic lattice.
-/

namespace BinomialPowerSums.DivisorialLog.RingComplex
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite
open UniversalExterior ParameterCotangent SchemeForms
open scoped ExteriorAlgebra ZeroObject
noncomputable section
local notation "K" => RatFunc ℚ
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 5000
set_option maxHeartbeats 700000

variable {X : Scheme.{0}} (p : X ⟶ Spec (.of K)) (U : Opens X) (b : Option ℕ)

private abbrev R := regularAlgebras p

private theorem previous_bound (n : ℕ) (V : Opens X) :
    ringWeight (toPuncturedRing p U (op V)) n (bound b (n+1)) ≤ term (R p) U b n (op V) := by
  cases b with
  | some _ => exact le_rfl
  | none => exact ringWeight_le_degree _ _ _

/-- The sequence in positive degree on the level of presheaves. -/
def positive (n : ℕ) := ShortComplex.mk (dzP (R p) U b n) (projP (R p) U b (n+1))
    (dzP_projP (R p) U b n)

theorem positive_shortExact {V : Opens X} (C : Adapted p U V) (n : ℕ) :
    ((positive p U b n).map
      ((evaluation (Opens X)ᵒᵖ (ModuleCat.{0} ℚ)).obj (op V))).ShortExact := by
  obtain ⟨hi,he⟩ := C.ringWeight_exact n (bound b (n+1))
  refine ShortComplex.ShortExact.mk' ?_ ((ModuleCat.mono_iff_injective _).mpr ?_)
    ((ModuleCat.epi_iff_surjective _).mpr (projP_surjective (R p) U b (n+1) (op V)))
  · rw [ShortComplex.moduleCat_exact_iff]
    intro x hx
    obtain ⟨z,hz,heq⟩ := he x.val x.2 (congrArg
      (fun y : term (R p) U b (n+1) (op V) => y.val) hx)
    exact ⟨⟨z, previous_bound p U b n V hz⟩,Subtype.ext heq⟩
  · intro x y h
    exact Subtype.ext (hi (congrArg
      (fun z : term (lower (R p)) U b (n+1) (op V) => z.val) h))

/-- Short exactness with an arbitrary logarithmic bound. -/
theorem sequence_shortExact
    (h : ∀ x : X, ∃ V : Opens X, x ∈ V ∧ Nonempty (Adapted p U V)) :
    (sequence (regularAlgebras p) U b).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro n
  cases n with
  | zero =>
    have := proj_iso_zero (R p) U b
    refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
    · apply (ShortComplex.exact_iff_mono _ (by rfl)).mpr
      exact inferInstanceAs (Mono ((proj (R p) U b).f 0))
    · constructor
      intro Y g k _
      exact (isZero_zero _).eq_of_tgt g k
    · exact inferInstanceAs (Epi ((proj (R p) U b).f 0))
  | succ n =>
    let B := {V : Opens X // Nonempty (Adapted p U V)}
    apply BasisSheafification.shortExact_of_basis (fun V : B => V.val) (adapted_isBasis p U h)
      (positive p U b n)
    intro V
    exact positive_shortExact p U b (Classical.choice V.property) n

end
end BinomialPowerSums.DivisorialLog.RingComplex
