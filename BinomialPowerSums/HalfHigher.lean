import BinomialPowerSums.HalfCancellation
import BinomialPowerSums.HalfEarlier
import BinomialPowerSums.SharedPrimeOddExpansion
import BinomialPowerSums.SharedPrimeIndependence

/-! # Two independent jets at every higher alternating index

Adjoin the odd harmonic series and its first derivative temporarily.
Both cost at most one denominator power. The translated Wronskian and
the companion then give two successive strict jumps.
-/
namespace BinomialPowerSums.HalfBlocks
open PowerSeries PrimeJet CompanionJets Companions Filter AperyConstants
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section

private abbrev emb := (algebraMap ℂ⟦X⟧ (LaurentSeries ℂ)).comp liftQ
private def lower (j : ℕ) := seeds ∪ earlier (.alternating 0) j
private def enlarged (s j : ℕ) :=
  lower j ∪ {emb (H s),emb (derivative ℚ (H s))}

variable {s j : ℕ}

private theorem enlarge_bound {k l : ℕ} (hk : k ≤ l) {z : LaurentSeries ℂ}
    (h : Supported edge k z) : Supported edge l z := by
  obtain ⟨x,hx,rfl⟩ := h
  refine ⟨x,?_,rfl⟩
  intro d
  filter_upwards [hx d] with p hp pp hd n hn
  exact (hp pp hd n hn).trans (by unfold allowance; split <;> omega)

private theorem enlarged_supported (s : ℕ) (hj : 2 ≤ j) :
    ∀ z ∈ enlarged s j, Supported edge (2*j-3) z := by
  rintro z (hz|hz)
  · exact earlier_sharp j hj _ hz
  apply enlarge_bound (show 1 ≤ 2*j-3 by omega)
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hz
  rcases hz with rfl|rfl
  · exact ⟨_,H_support s 0,rfl⟩
  · exact ⟨_,H_support s 1,rfl⟩

private theorem raw_pair (hs : 3 ≤ s) (hj : 2 ≤ j) (hj' : j < (s+1)/2) :
    AlgebraicIndependent (field (enlarged s j))
      ![emb (skew (mk (alternatingCompanion (s+1) j)) (H s)),
        emb (mk (alternatingCompanion (s+1) j))] := by
  let x := mk (alternatingCompanion (s+1) j)
  let k := 2*j-3
  have hk : 1 ≤ k := by unfold k; omega
  have hx : Jump edge (k+1) x := by
    rw [show k+1=2*(j-1) by unfold k; omega]
    obtain ⟨a,rfl⟩ : ∃ a, s=a+2 := ⟨s-2,by omega⟩
    let i : Fin (Label.alternating a).width := ⟨j,hj'⟩
    exact (companion_row _ i).jump (show 0 < j by omega)
  have hh : H s ∈ rationalRing edge 1 := H_support s 0
  have hu : coeff 0 (H s) ≠ 0 := by
    rw [coeff_zero_eq_constantCoeff,H_zero]
    exact mul_ne_zero (by norm_num) (by positivity)
  apply SharedPrime.pair ((skew_jump hk hx hh hu).over_field (tendsto_front _) (enlarged_supported s hj))
  apply over_adjoin
  apply hx.over_field (tendsto_front _)
  rintro z (hz|hz)
  · exact enlarge_bound (Nat.le_succ k) (enlarged_supported s hj _ hz)
  rw [Set.mem_singleton_iff] at hz
  subst z
  refine ⟨_,?_,rfl⟩
  let q := (halfPrimeCoefficient s j : ℚ)/2
  apply skew_supported hk hx hh (fun p ↦ (-1:ℚ)^((p+1)/2)*q)
  · filter_upwards [(ArithmeticTransfer.Tracks.const q).integral] with p h hp
    rcases neg_one_pow_eq_or ℚ ((p+1)/2) with e|e
    · rw [e,one_mul]; exact h hp
    · rw [e,neg_one_mul,padicNorm.neg]; exact h hp
  · intro b
    rw [show k+2=2*j-1 by unfold k; omega]
    simp only [x,H,coeff_mk]
    exact alternating_all_half s j (by omega) (by omega) b

private theorem X_mem (s j : ℕ) : emb X ∈ field (enlarged s j) := by
  let z : RatFunc ℂ := algebraMap (Polynomial ℂ) (RatFunc ℂ) Polynomial.X
  have e : algebraMap (RatFunc ℂ) (LaurentSeries ℂ) z = emb X := by
    change (((Polynomial.X : Polynomial ℂ) : RatFunc ℂ) : LaurentSeries ℂ) = _
    rw [← RatFunc.coe_coe,Polynomial.coe_X]
    simp [emb,liftQ]
  rw [← e]
  exact (field (enlarged s j)).algebraMap_mem _

theorem alternating_jet_pair (hs : 3 ≤ s) (hj : 2 ≤ j) (hj' : j < (s+1)/2) :
    AlgebraicIndependent (field (seeds ∪ earlier (.alternating 0) j))
      (fun k : Fin 2 => jet (alternatingCompanion (s+1) j) k.val) := by
  let y (k : Fin 2) := jet (alternatingCompanion (s+1) j) k.val
  let B := field (enlarged s j)
  let A := Algebra.adjoin B (Set.range y)
  have hm {u : LaurentSeries ℂ} (hu : u ∈ B) : u ∈ A :=
    A.algebraMap_mem (⟨u,hu⟩ : B)
  let x := mk (alternatingCompanion (s+1) j)
  have hu : emb x ∈ A := Algebra.subset_adjoin (Set.mem_range.mpr
    ⟨(0 : Fin 2),(lift_derivatives _ 0).symm⟩)
  have hd : emb (derivative ℚ x) ∈ A := Algebra.subset_adjoin (Set.mem_range.mpr
    ⟨(1 : Fin 2),(lift_derivatives _ 1).symm⟩)
  have ha : emb (H s) ∈ A := hm (IntermediateField.subset_adjoin _ _
    (Set.mem_union_right _ (Set.mem_insert _ _)))
  have hb : emb (derivative ℚ (H s)) ∈ A := hm (IntermediateField.subset_adjoin _ _
    (Set.mem_union_right _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
  have hz := hm (X_mem s j)
  have ht : AlgebraicIndependent B y := by
    apply independent_of_mem_adjoin (raw_pair hs hj hj')
    intro i
    fin_cases i
    · change emb (skew x (H s)) ∈ A
      simp only [skew,euler,map_ofNat,map_mul,map_sub]
      exact sub_mem (mul_mem (sub_mem (mul_mem (ofNat_mem A 2) (mul_mem hz hd)) hu) ha)
        (mul_mem hu (mul_mem (ofNat_mem A 2) (mul_mem hz hb)))
    · exact hu
  have hle : field (lower j) ≤ B := IntermediateField.adjoin.mono _ _ _ Set.subset_union_left
  let E := IntermediateField.extendScalars hle
  have he : AlgebraicIndependent E y := ht
  have hres := he.restrictScalars (algebraMap (field (lower j)) E).injective
  exact hres

end
end BinomialPowerSums.HalfBlocks
