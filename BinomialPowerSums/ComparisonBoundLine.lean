import BinomialPowerSums.ComparisonBoundCycles

/-!
# A line with distinct rational sections removed

The punctures can move with the base parameter. We need no restriction
on their differences beyond nonvanishing in the function field, and
the algebra is allowed to be a quotient of the localization.
-/

namespace BinomialPowerSums.AffineComparison

open GeometricObstruction.Ramified.Arithmetic QuarticJet QuarticJet.Frobenius Filter
open CategoryTheory
open UniversalExterior KaehlerDifferential RelativePeriodAlgebra PeriodSubquotient
open scoped ExteriorAlgebra Classical
noncomputable section
local notation "K" => RatFunc ℚ
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance 2500] AffineKatzOda.rationalTower
attribute [local instance] baseAlgebra HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
set_option maxRecDepth 5000

namespace PartialFractions

variable {A : Type} [CommRing A] [Algebra K A] {I : Type}


def generators (x : A) (y : I → A) : Option I → A
  | none => x
  | some i => y i

/-- A quotient of the rational affine line punctured at the sections aᵢ. -/
structure Line (a : I → K) (x : A) (y : I → A) : Prop where
  injective : Function.Injective a
  inverse : ∀ i, y i * (x - algebraMap K A (a i)) = 1
  span : Algebra.adjoin K (Set.range (generators x y)) = ⊤

variable {a : I → K} {x : A} {y : I → A} (h : Line a x y)
include h

private theorem coordinate (i : I) : y i * x = 1 + a i • y i := by
  have he := h.inverse i
  rw [mul_sub] at he
  rw [Algebra.smul_def,mul_comm (algebraMap K A (a i))]
  exact sub_eq_iff_eq_add.mp he

private theorem poles (i j : I) (hij : i ≠ j) :
    y i * y j = (a i - a j)⁻¹ • y i + (-(a i - a j)⁻¹) • y j := by
  have he : (a i - a j) • (y i * y j) = y i - y j := by
    rw [Algebra.smul_def,map_sub]
    linear_combination (y i) * (h.inverse j) - (y j) * (h.inverse i)
  have hn := sub_ne_zero.mpr (h.injective.ne hij)
  rw [neg_smul,← sub_eq_add_neg,← smul_sub,← he,inv_smul_smul₀ hn]

theorem Line.formula : PairFormula (generators x y) := by
  rintro (_|i) (_|j)
  · exact ⟨0,0,0,fun h => (h rfl).elim⟩
  · refine ⟨1,0,a j,fun _ => ?_⟩
    simp only [generators,one_smul,zero_smul,add_zero,mul_comm x,coordinate h]
  · refine ⟨1,a i,0,fun _ => ?_⟩
    simp only [generators,one_smul,zero_smul,add_zero,coordinate h]
  · refine ⟨0,(a i - a j)⁻¹,-(a i - a j)⁻¹,fun hij => ?_⟩
    simp only [generators,zero_smul,zero_add]
    exact poles h i j fun he => hij (congrArg some he)

theorem Line.derivative (u : A) : ∃ b : A, D K A u = b • D K A x := by
  have hu : u ∈ Algebra.adjoin K (Set.range (generators x y)) := by rw [h.span]; trivial
  induction hu using Algebra.adjoin_induction with
  | mem z hz =>
    obtain ⟨i,rfl⟩ := hz
    cases i with
    | none => exact ⟨1,(one_smul A _).symm⟩
    | some i => exact ⟨_,inverse_derivative (h.inverse i)⟩
  | algebraMap c => exact ⟨0,by rw [Derivation.map_algebraMap,zero_smul]⟩
  | add _ _ _ _ hb hc =>
    obtain ⟨b,hb⟩ := hb
    obtain ⟨c,hc⟩ := hc
    exact ⟨b+c,by rw [map_add,hb,hc,add_smul]⟩
  | mul z w _ _ hb hc =>
    obtain ⟨b,hb⟩ := hb
    obtain ⟨c,hc⟩ := hc
    exact ⟨z*c + w*b,by rw [Derivation.leibniz,hb,hc,smul_smul,smul_smul,add_smul]⟩

theorem Line.higher (k : ℕ) (u : Fin (k+2) → A) : exactWedge K u = 0 := by
  choose b hb using fun i => h.derivative (u i)
  have he := (exteriorPower.ιMulti A (k+2)).toMultilinearMap.map_smul_univ b
    (fun _ => D K A x)
  have hz := (exteriorPower.ιMulti A (k+2)).map_eq_zero_of_eq (fun _ => D K A x)
    rfl (show (0 : Fin (k+2)) ≠ 1 from Fin.zero_ne_one)
  change exteriorPower.ιMulti A (k+2) (fun i => b i • D K A x) =
    _ • exteriorPower.ιMulti A (k+2) (fun _ => D K A x) at he
  simp only [exactWedge,hb,he,hz,smul_zero]

end PartialFractions

end
end BinomialPowerSums.AffineComparison
