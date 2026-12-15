import BinomialPowerSums.JetOrbitExact
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure

/-!
# Replacing the fields in a family of maximal joint degree

A finite compositum whose transcendence degree is the sum of the
individual degrees retains that property upon replacing each field
by any intermediate field. We prove this by choosing and extending
transcendence bases separately in each factor.
-/

namespace BinomialPowerSums.CompositumDegree

open Set
open scoped Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 550000

variable {K L I : Type} [Field K] [Field L] [Algebra K L]

theorem image_algebraic {J F E : Type} [Field F] [Field E] [Algebra K F] [Algebra K E]
    (x : J → F) (hb : IsTranscendenceBasis K x) (φ : F →ₐ[K] E) (t : Set E)
    (ht : ∀ j, φ (x j) ∈ t) (u : F) :
    IsAlgebraic (Algebra.adjoin K t) (φ u) := by
  have hi := hb.1.map' (f := φ) φ.injective
  apply IsAlgebraic.tower_top_of_subalgebra_le
    (Algebra.adjoin_mono (R := K) (show range (φ ∘ x) ⊆ t from by
      rintro _ ⟨j,rfl⟩; exact ht j))
  by_contra hn
  have h := (hi.option_iff_transcendental (φ u)).mpr hn
  have he : (fun j : Option J => j.elim (φ u) (φ ∘ x)) =
      φ ∘ (fun j : Option J => j.elim u x) := by funext j; cases j <;> rfl
  rw [he] at h
  exact ((hb.1.option_iff_transcendental u).mp (AlgebraicIndependent.of_comp φ h))
    (hb.isAlgebraic.1 u)

variable (F : I → IntermediateField K L) {J : I → Type}
    (x : ∀ i, J i → F i) (hb : ∀ i, IsTranscendenceBasis K (x i))

def row (p : Σ i, J i) : ↥(⨆ i, F i) :=
  IntermediateField.inclusion (le_iSup F p.1) (x p.1 p.2)

include hb in
theorem row_algebraic :
    Algebra.IsAlgebraic (Algebra.adjoin K (range (row F x))) ↥(⨆ i, F i) := by
  let U := ⨆ i, F i
  let T := IntermediateField.adjoin K (range (row F x))
  let C := algebraicClosure T U
  have he : U ≤ (C.restrictScalars K).map U.val := by
    apply iSup_le
    intro i a ha
    let y : F i := ⟨a,ha⟩
    let φ : (F i) →ₐ[K] U := IntermediateField.inclusion (le_iSup F i)
    have hc : φ y ∈ C := by
      apply mem_algebraicClosure_iff.mpr
      apply IntermediateField.isAlgebraic_adjoin_iff.mpr
      exact image_algebraic (x i) (hb i) φ (range (row F x)) (fun j => ⟨⟨i,j⟩,rfl⟩) y
    exact ⟨φ y,hc,rfl⟩
  constructor
  intro y
  obtain ⟨u,hu,hu'⟩ := he y.prop
  apply IntermediateField.isAlgebraic_adjoin_iff.mp
  apply mem_algebraicClosure_iff.mp
  change y ∈ C
  exact (show u = y from Subtype.ext hu') ▸ (show u ∈ C from hu)

variable [Fintype I] [∀ i, Fintype (J i)] (d : I → ℕ)
    (hd : ∀ i, Algebra.trdeg K (F i) = d i)

include hb hd

theorem row_card : Cardinal.mk (Σ i, J i) = ↑(∑ i, d i) := by
  rw [Cardinal.mk_fintype,Fintype.card_sigma]
  apply congrArg Nat.cast
  apply Finset.sum_congr rfl
  intro i _
  have he := (hb i).cardinalMk_eq_trdeg.trans (hd i)
  rwa [Cardinal.mk_fintype,Nat.cast_inj] at he

theorem row_basis (ht : Algebra.trdeg K ↥(⨆ i, F i) = ↑(∑ i, d i)) :
    IsTranscendenceBasis K (row F x) := by
  have := row_algebraic F x hb
  exact Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite K _
    ((row_card F x hb d hd).trans ht.symm).le

theorem row_trdeg (hi : AlgebraicIndependent K (row F x)) :
    Algebra.trdeg K ↥(⨆ i, F i) = ↑(∑ i, d i) := by
  have hb' := hi.isTranscendenceBasis_iff_isAlgebraic.mpr (row_algebraic F x hb)
  exact hb'.cardinalMk_eq_trdeg.symm.trans (row_card F x hb d hd)

end
end BinomialPowerSums.CompositumDegree
