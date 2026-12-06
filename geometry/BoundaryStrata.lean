import BoundaryResolution
import Hironaka.Resolution.Algebraic.Snc.DictionaryComponents
import Hironaka.Resolution.Algebraic.Kol07.Thm35.Disjoin.Center

namespace BinomialPowerSums.BoundaryResolution
open AlgebraicGeometry CategoryTheory Scheme Scheme.IdealSheafData
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {k : Type} [Field k] [CharZero k] {U X : Scheme}

/-- The scheme-theoretic intersection of the reduced components specified
by their generic points. This definition also applies before choosing an
enumeration of all the components. -/
def componentIntersection (E : X.IdealSheafData) {ι : Type} (i : ι → E.support.genericPoints) :
    X.IdealSheafData :=
  ⨆ a, vanishingIdeal (TopologicalSpace.Closeds.closure {(i a : X)})

/-- The closed subscheme cut out by any nonempty finite list of boundary components
is smooth and proper. The sum of their ideal sheaves gives the scheme-theoretic
intersection, including for a list with repeated components. -/
theorem intersection_smooth_proper (f : X ⟶ Spec (.of k)) [Smooth f] [IsProper f]
    (E : X.IdealSheafData) (h : E.IsSncBoundary) (m : ℕ)
    (i : Fin (m+1) → E.support.genericPoints) :
    let J := componentIntersection E i
    Smooth (J.subschemeι ≫ f) ∧ IsProper (J.subschemeι ≫ f) := by
  classical
  let := f.isNoetherian_of_field
  let F := E.componentFamily
  let G := fun a ↦ F.component (i a)
  have hF : F.IsSnc := (Hironaka.Sequence.isSncBoundary_iff_isSnc_componentFamily f E).mp h
  have hs := Hironaka.Sequence.smooth_disjoinCenter f hF G (fun a ↦ ⟨i a, rfl⟩) m
    (Hironaka.Sequence.meetLocus_eq_bot_of_card_lt G (by simp))
  have hpow : (Finset.univ : Finset (Fin (m+1))).powersetCard (m+1) = {Finset.univ} := by
    simpa using Finset.powersetCard_self (Finset.univ : Finset (Fin (m+1)))
  have hJ : Hironaka.Sequence.disjoinCenter G (m+1) = ⨆ a, G a := by
    simp [Hironaka.Sequence.disjoinCenter, hpow]
  rw [hJ] at hs
  exact ⟨hs, inferInstanceAs (IsProper ((componentIntersection E i).subschemeι ≫ f))⟩

namespace ResolvedOpen
variable {j : U ⟶ X} [IsOpenImmersion j] {f : X ⟶ Spec (.of k)} (R : ResolvedOpen j f)

/-- The actual strata on the residue page are smooth and proper, for all intersection depths. -/
theorem strata (m : ℕ) (i : Fin (m+1) → R.boundary.support.genericPoints) :
    let J := componentIntersection R.boundary i
    Smooth (J.subschemeι ≫ R.toBase) ∧ IsProper (J.subschemeι ≫ R.toBase) := by
  have := R.smooth
  have := R.proper
  exact intersection_smooth_proper R.toBase R.boundary R.snc m i

end ResolvedOpen
end
end BinomialPowerSums.BoundaryResolution
