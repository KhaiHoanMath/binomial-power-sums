import BinomialPowerSums.HalfPairData
import BinomialPowerSums.SharedPrimeIndependence

/-! # The field step for two higher alternating companions

Temporarily include both odd rows in the base. Their denominator
exponents are at most one. The cancelling combination and the
second companion then give successive jumps. Both are polynomials
in the two companion values over the enlarged base.
-/
namespace BinomialPowerSums.HalfBlocks
open PrimeJet PowerSeries CompanionJets Companions Filter
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section

private abbrev imageQ := (algebraMap ℂ⟦X⟧ (LaurentSeries ℂ)).comp liftQ

private def pairBase (s t j : ℕ) :=
  (seeds ∪ earlier (.alternating 0) j) ∪ {imageQ (H s), imageQ (H t)}

variable {s t j : ℕ}

private theorem raise_support {a b : ℕ} (hab : a ≤ b) {z : LaurentSeries ℂ}
    (h : Supported edge a z) : Supported edge b z := by
  obtain ⟨x,hx,rfl⟩ := h
  refine ⟨x,?_,rfl⟩
  intro d
  filter_upwards [hx d] with p hp pp hd n hn
  exact (hp pp hd n hn).trans (by unfold allowance; split <;> omega)

private theorem pair_supported (s t : ℕ) (hj : 2 ≤ j) :
    ∀ z ∈ pairBase s t j, Supported edge (2*j-3) z := by
  rintro z (hz|hz)
  · exact earlier_sharp j hj z hz
  apply raise_support (by omega : 1 ≤ 2*j-3)
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hz
  rcases hz with rfl|rfl
  · exact ⟨_,H_support s 0,rfl⟩
  · exact ⟨_,H_support t 0,rfl⟩

private theorem cross_and_right (ht : 3 ≤ t) (hj : 2 ≤ j) (hjt : j < (t+1)/2)
    (h₁ : WeakJump edge (2*j-3) (cross s t j))
    (h₂ : cross s t j ∈ rationalRing edge (2*j-2)) :
    AlgebraicIndependent (field (pairBase s t j))
      ![imageQ (cross s t j),imageQ (row t j)] := by
  apply SharedPrime.pair (h₁.over_field (tendsto_front _) (pair_supported s t hj))
  apply over_adjoin
  apply (row_jump ht hj hjt).over_field (tendsto_front _)
  rintro z (hz|hz)
  · exact raise_support (by omega : 2*j-3 ≤ 2*j-2) (pair_supported s t hj z hz)
  rw [Set.mem_singleton_iff] at hz
  exact ⟨_,h₂,hz.symm⟩

private theorem image_C_mem (B : IntermediateField (RatFunc ℂ) (LaurentSeries ℂ)) (q : ℚ) :
    imageQ (C q) ∈ B := by
  let z := algebraMap (Polynomial ℂ) (RatFunc ℂ) (Polynomial.C (q:ℂ))
  have he : algebraMap (RatFunc ℂ) (LaurentSeries ℂ) z = imageQ (C q) := by
    change (((Polynomial.C (q:ℂ) : Polynomial ℂ) : RatFunc ℂ) : LaurentSeries ℂ) = _
    rw [← RatFunc.coe_coe,Polynomial.coe_C]
    simp [imageQ,liftQ]
  rw [← he]
  exact B.algebraMap_mem _

/-- The two bounds on the cancelling combination suffice to separate
the two alternating rows over all seed derivatives and all earlier jets. -/
theorem higher_pair_of_cross (hs : 3 ≤ s) (hst : s < t) (hj : 2 ≤ j) (hj' : j < (s+1)/2)
    (h₁ : WeakJump edge (2*j-3) (cross s t j))
    (h₂ : cross s t j ∈ rationalRing edge (2*j-2)) :
    AlgebraicIndependent (field (seeds ∪ earlier (.alternating 0) j))
      ![series (alternatingCompanion (s+1) j),series (alternatingCompanion (t+1) j)] := by
  let y := ![imageQ (row s j), imageQ (row t j)]
  let B := field (pairBase s t j)
  let A := Algebra.adjoin B (Set.range y)
  have hm {u : LaurentSeries ℂ} (hu : u ∈ B) : u ∈ A := A.algebraMap_mem (⟨_,hu⟩ : B)
  have hs' : imageQ (H s) ∈ A := hm (IntermediateField.subset_adjoin _ _
    (Set.mem_union_right _ (Set.mem_insert _ _)))
  have ht' : imageQ (H t) ∈ A := hm (IntermediateField.subset_adjoin _ _
    (Set.mem_union_right _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
  have hu : imageQ (row s j) ∈ A := Algebra.subset_adjoin (Set.mem_range_self (f := y) 0)
  have hv : imageQ (row t j) ∈ A := Algebra.subset_adjoin (Set.mem_range_self (f := y) 1)
  have ht : AlgebraicIndependent B y := by
    apply independent_of_mem_adjoin (cross_and_right (hs.trans hst.le) hj (by omega) h₁ h₂)
    intro i
    fin_cases i
    · change imageQ (cross s t j) ∈ A
      simp only [cross,map_sub,map_mul]
      exact A.sub_mem (A.mul_mem (hm (image_C_mem B _)) (A.mul_mem hu ht'))
        (A.mul_mem (hm (image_C_mem B _)) (A.mul_mem hv hs'))
    · exact hv
  let E := field (seeds ∪ earlier (.alternating 0) j)
  have hle : E ≤ B := IntermediateField.adjoin.mono _ _ _ Set.subset_union_left
  let B' := IntermediateField.extendScalars hle
  have he : AlgebraicIndependent B' y := ht
  rw [← lift_mk,← lift_mk]
  exact he.restrictScalars (algebraMap E B').injective

end
end BinomialPowerSums.HalfBlocks
