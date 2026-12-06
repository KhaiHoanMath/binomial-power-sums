import BinomialPowerSums.KatzOdaSheafComplex
import Mathlib.Algebra.Homology.DerivedCategory.ShortExact

/-! # The connecting morphism of the Katz–Oda sequence

After extension by zero to negative degrees, the short exact sequence
gives its canonical distinguished triangle in the derived category
of sheaves of rational vector spaces. Its third arrow is the
Katz–Oda connecting morphism. -/

namespace BinomialPowerSums.UniversalExterior
open CategoryTheory Limits Opposite AlgebraicGeometry TopologicalSpace
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] HasDerivedCategory.standard
local notation "K" => RatFunc ℚ
private abbrev emb := ComplexShape.embeddingUpNat

private theorem shortExact_extend {C : Type*} [Category* C] [Abelian C]
    (S : ShortComplex (CochainComplex C ℕ)) (h : S.ShortExact) :
    (S.map (emb.extendFunctor C)).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro j
  let T := (S.map (emb.extendFunctor C)).map (HomologicalComplex.eval C (.up ℤ) j)
  change T.ShortExact
  cases j with
  | ofNat n =>
    let T' := S.map (HomologicalComplex.eval C (.up ℕ) n)
    let e : T ≅ T' := ShortComplex.isoMk
      (S.X₁.extendXIso emb (i := n) rfl) (S.X₂.extendXIso emb (i := n) rfl)
      (S.X₃.extendXIso emb (i := n) rfl)
      (by
        change _ = (HomologicalComplex.extendMap S.f emb).f (n : ℤ) ≫ _
        erw [HomologicalComplex.extendMap_f _ emb (i := n) (i' := (n : ℤ)) rfl]
        simp [T'])
      (by
        change _ = (HomologicalComplex.extendMap S.g emb).f (n : ℤ) ≫ _
        erw [HomologicalComplex.extendMap_f _ emb (i := n) (i' := (n : ℤ)) rfl]
        simp [T'])
    exact ShortComplex.shortExact_of_iso e.symm ((HomologicalComplex.shortExact_iff_degreewise_shortExact S).1 h n)
  | negSucc n =>
    have hn (i : ℕ) : emb.f i ≠ Int.negSucc n := by change (i : ℤ) ≠ _; omega
    have h₁ : IsZero T.X₁ := S.X₁.isZero_extend_X emb _ hn
    have h₂ : IsZero T.X₂ := S.X₂.isZero_extend_X emb _ hn
    have h₃ : IsZero T.X₃ := S.X₃.isZero_extend_X emb _ hn
    exact ShortComplex.ShortExact.mk' ((T.exact_iff_mono (h₁.eq_of_src _ _)).2 (h₂.mono _))
      (h₁.mono _) (h₃.epi _)

variable {X : Scheme.{0}} (p : X ⟶ Spec (CommRingCat.of K)) [Smooth p]

/-- The Katz–Oda sequence as a short exact sequence of ℤ-graded complexes. -/
theorem katzOda_extended_shortExact :
    ((katzOdaSequence p).map (emb.extendFunctor _)).ShortExact :=
  shortExact_extend _ (katzOdaSequence_shortExact p)

/-- The connecting arrow produced by the standard mapping-cone construction. -/
def katzOdaDerivedBoundary :=
  DerivedCategory.triangleOfSESδ (katzOda_extended_shortExact p)

/-- The triangle containing the global Katz–Oda connecting morphism is distinguished. -/
theorem katzOdaTriangle_distinguished :
    DerivedCategory.triangleOfSES (katzOda_extended_shortExact p) ∈
      distTriang _ :=
  DerivedCategory.triangleOfSES_distinguished (katzOda_extended_shortExact p)

end
end BinomialPowerSums.UniversalExterior
