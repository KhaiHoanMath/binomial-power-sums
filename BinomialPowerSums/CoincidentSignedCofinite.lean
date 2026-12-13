import BinomialPowerSums.CoincidentPrescribedExtension
import BinomialPowerSums.CoincidentOddRank
import BinomialPowerSums.CoincidentSignedRecovery
import BinomialPowerSums.AlgebraicCofiniteExtension


/-! # Cofinite extension of prescribed alternating harmonic families

The odd-row asymptotics show that every sufficiently large actual signed
parameter escapes every finite-dimensional rational power-series subspace.
This strengthens the existence of an infinite selected family. The result
does not assert that an arbitrary initial signed family is independent.
-/

namespace BinomialPowerSums.Coincident.SignedPrescribed
open Finset Filter PowerSeries Submodule HarmonicRank SignedHarmonicDigits PrimeJet HarmonicDigits
open scoped Topology PowerSeries LaurentSeries RatFunc
noncomputable section

theorem combination_eventually_ne_zero
    (s : Finset ℕ) (a : ℕ → ℚ) (ha : ∃ i ∈ s,a i ≠ 0) :
    ∀ᶠ r in atTop,∑ j ∈ s,a j*coeff (j+1) (halfAffine (r+4)) ≠ 0 := by
  have h := Prescribed.combination_eventually_ne_zero
    (fun n r ↦ ((coeff (n+1) (halfAffine (r+4)):ℚ):ℝ))
    (fun n ↦ (peak (2*(n+1)+1):ℝ))
    (fun n ↦ OddHarmonicRank.leading (n+1)*(peak (2*(n+1)+1):ℝ)^5)
    (by
      intro i j hij
      change (peak (2*(i+1)+1):ℝ) < (peak (2*(j+1)+1):ℝ)
      exact_mod_cast peak_strictMonoOn (by change 1 ≤ 2*(i+1)+1; omega)
        (by change 1 ≤ 2*(j+1)+1; omega) (by omega : 2*(i+1)+1 < 2*(j+1)+1))
    (fun n ↦ by exact_mod_cast peak_pos (2*(n+1)+1))
    OddHarmonicRank.shifted_leading_ne_zero OddHarmonicRank.shifted_affine_limit
    s (fun n ↦ (a n:ℝ)) (by
      obtain ⟨i,hi,hai⟩ := ha
      exact ⟨i,hi,by exact_mod_cast hai⟩)
  filter_upwards [h] with r hr
  intro hz
  apply hr
  exact_mod_cast hz

theorem eventually_halfAffine_not_mem (V : Submodule ℚ ℚ⟦X⟧) [Module.Finite ℚ V] :
    ∀ᶠ r in atTop,halfAffine r ∉ V := by
  classical
  let n := Module.finrank ℚ (V →ₗ[ℚ] ℚ)+1
  let row : Fin n → V →ₗ[ℚ] ℚ := fun i ↦ (coeff (i.val+1)).comp V.subtype
  have hdep : ¬LinearIndependent ℚ row := by
    intro h
    have hd := h.fintype_card_le_finrank
    simp only [Fintype.card_fin] at hd
    dsimp only [n] at hd
    omega
  obtain ⟨a,ha,i,hai⟩ := Fintype.not_linearIndependent_iff.mp hdep
  let aa : ℕ → ℚ := fun j ↦ if hj : j<n then a ⟨j,hj⟩ else 0
  have haa : ∃ i ∈ range n,aa i ≠ 0 := by
    refine ⟨i.val,mem_range.mpr i.isLt,?_⟩
    simpa only [aa,dif_pos i.isLt] using hai
  have hev := combination_eventually_ne_zero (range n) aa haa
  have hshift : ∀ᶠ r in atTop,halfAffine (r+4) ∉ V := by
    filter_upwards [hev] with r hr
    intro hmem
    apply hr
    let x : V := ⟨halfAffine (r+4),hmem⟩
    have hh := LinearMap.congr_fun ha x
    simp only [LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.zero_apply,
      row,LinearMap.comp_apply,Submodule.subtype_apply,smul_eq_mul,x] at hh
    rw [← Fin.sum_univ_eq_sum_range]
    simpa [aa] using hh
  obtain ⟨N,hN⟩ := eventually_atTop.mp hshift
  filter_upwards [eventually_ge_atTop (N+4)] with r hr
  have hr4 : 4 ≤ r := by omega
  simpa only [Nat.sub_add_cancel hr4] using hN (r-4) (by omega)

/-- Every infinite prescribed set of signed parameters contains an infinite
independent subsequence of its actual harmonic corrections. -/
theorem exists_independent_on_infinite (T : Set ℕ) (hT : T.Infinite) :
    ∃ e : ℕ → ℕ,Function.Injective e ∧ (∀ n,e n ∈ T) ∧
      LinearIndependent ℚ (fun n ↦ halfAffine (e n)) := by
  classical
  let v : T → ℚ⟦X⟧ := fun r ↦ halfAffine r.val
  let V := Submodule.span ℚ (Set.range v)
  have hnot : ¬Module.Finite ℚ V := by
    intro hfinite
    let : Module.Finite ℚ V := hfinite
    obtain ⟨N,hN⟩ := eventually_atTop.mp (eventually_halfAffine_not_mem V)
    obtain ⟨r,hr,hrN⟩ := hT.exists_gt N
    exact hN r hrN.le (Submodule.subset_span ⟨(⟨r,hr⟩ : T),rfl⟩)
  obtain ⟨κ,a,ha,hspan,hli⟩ := exists_linearIndependent' ℚ v
  have hκ : ¬Finite κ := by
    intro hfinite
    let : Finite κ := hfinite
    have h := Module.Finite.span_of_finite ℚ (Set.finite_range (v ∘ a))
    rw [hspan] at h
    exact hnot h
  let : Infinite κ := not_finite_iff_infinite.mp hκ
  let e := Infinite.natEmbedding κ
  refine ⟨fun n ↦ (a (e n)).val,?_,fun n ↦ (a (e n)).property,?_⟩
  · intro i j hij
    exact e.injective (ha (Subtype.ext hij))
  · exact hli.comp e e.injective

theorem eventually_halfAffine_extension {ι : Type*} [Finite ι]
    (e : ι → ℕ) (he : LinearIndependent ℚ (fun i ↦ halfAffine (e i))) :
    ∀ᶠ r in atTop,LinearIndependent ℚ
      (fun o : Option ι ↦ o.elim (halfAffine r) (fun i ↦ halfAffine (e i))) := by
  let V := Submodule.span ℚ (Set.range fun i ↦ halfAffine (e i))
  have : Module.Finite ℚ V := Module.Finite.span_of_finite ℚ (Set.finite_range _)
  filter_upwards [eventually_halfAffine_not_mem V] with r hr
  simpa only [Option.casesOn'_eq_elim] using he.option hr

/-- An already independent finite signed harmonic collection can be
extended by every sufficiently large parameter at any fixed positive
companion index. The actual exponent is `parameter + 1`. -/
theorem eventually_companion_extension {ι : Type*} [Finite ι]
    (j : ℕ) (hj : 0 < j) (e : ι → ℕ) (he : ∀ i,2 ≤ e i)
    (hje : ∀ i,j < (e i+1)/2)
    (hlin : LinearIndependent ℚ (fun i ↦ halfAffine (e i))) :
    ∀ᶠ r in atTop,AlgebraicIndependent (field seeds)
      (fun o : Option ι ↦ o.elim (rationalLift (HalfBlocks.row r j))
        (fun i ↦ rationalLift (HalfBlocks.row (e i) j))) := by
  filter_upwards [eventually_halfAffine_extension e hlin,
    eventually_ge_atTop (2*j+2)] with r hr hlarge
  have hr' : LinearIndependent ℚ (fun o : Option ι ↦ halfAffine (o.elim r e)) := by
    convert hr using 1
    funext o
    cases o <;> rfl
  have h := companions_of_linearIndependent j hj (fun o : Option ι ↦ o.elim r e)
    (by
      rintro (_|i)
      · change 2 ≤ r
        omega
      · exact he i)
    (by
      rintro (_|i)
      · change j < (r+1)/2
        omega
      · exact hje i) hr'
  convert h using 1
  funext o
  cases o <;> rfl

end
end BinomialPowerSums.Coincident.SignedPrescribed


/-! # Every sufficiently large alternating exponent extends a finite family

Any infinite prescribed set of signed parameters contains infinitely many
independent harmonic corrections. Arithmetic recovery transfers those to
the actual companions at a fixed positive index. Consequently only
finitely many candidate exponents can become algebraic after adjoining
any fixed finite set of Laurent series to the field of all seed derivatives.
-/

namespace BinomialPowerSums.Coincident.SignedPrescribed
open Filter PowerSeries PrimeJet HarmonicDigits SignedHarmonicDigits CompanionJets Companions
open scoped Topology PowerSeries LaurentSeries RatFunc
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

theorem independent_companions_in_infinite_set (j : ℕ) (hj : 0 < j)
    (T : Set ℕ) (hT : T.Infinite) :
    ∃ e : ℕ → ℕ,(∀ n,e n ∈ T) ∧ AlgebraicIndependent (field seeds)
      (fun n ↦ rationalLift (HalfBlocks.row (e n) j)) := by
  obtain ⟨e,_,he,hlin⟩ := exists_independent_on_infinite
    (T \ Set.Iio (2*j+2)) (hT.sdiff (Set.finite_Iio _))
  have hlarge (n : ℕ) : 2*j+2 ≤ e n := by
    have h := (he n).2
    simpa only [Set.mem_Iio,not_lt] using h
  refine ⟨e,fun n ↦ (he n).1,?_⟩
  exact companions_of_linearIndependent j hj e
    (fun n ↦ by have := hlarge n; omega)
    (fun n ↦ by have := hlarge n; omega) hlin

/-- At a fixed positive index, every sufficiently large actual alternating
parameter is transcendental over the field generated by all seed
derivatives and any prescribed finite set of Laurent series. -/
theorem eventually_transcendental_over_finite (j : ℕ) (hj : 0 < j)
    (S : Set (LaurentSeries ℂ)) (hS : S.Finite) :
    ∀ᶠ r in atTop,Transcendental (IntermediateField.adjoin (field seeds) S)
      (rationalLift (HalfBlocks.row r j)) :=
  AlgebraicSelection.eventually_transcendental_field_of_infinite_subsets
    (K := field seeds) (E := LaurentSeries ℂ)
    (fun r ↦ rationalLift (HalfBlocks.row r j))
    (independent_companions_in_infinite_set j hj) S hS

/-- The previously adjoined family may mix signs and companion indices.
Every sufficiently large alternating parameter extends it, provided the
initial finite family is algebraically independent over the seed field. -/
theorem eventually_extends_finite_family {ι : Type*} [Finite ι]
    (j : ℕ) (hj : 0 < j) (g : ι → LaurentSeries ℂ)
    (hg : AlgebraicIndependent (field seeds) g) :
    ∀ᶠ r in atTop,AlgebraicIndependent (field seeds)
      (fun o : Option ι ↦ o.elim (rationalLift (HalfBlocks.row r j)) g) :=
  AlgebraicSelection.eventually_independent_option_of_infinite_subsets
    (K := field seeds) (E := LaurentSeries ℂ)
    (fun r ↦ rationalLift (HalfBlocks.row r j))
    (independent_companions_in_infinite_set j hj) g hg

/-- The cofinite theorem in the manuscript's actual exponent, without
the internal `parameter + 1` convention. -/
theorem eventually_actual_alternating_transcendental (j : ℕ) (hj : 0 < j)
    (S : Set (LaurentSeries ℂ)) (hS : S.Finite) :
    ∀ᶠ r in atTop,Transcendental (IntermediateField.adjoin (field seeds) S)
      (series (alternatingCompanion r j)) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (eventually_transcendental_over_finite j hj S hS)
  filter_upwards [eventually_ge_atTop (N+1)] with r hr
  have h := hN (r-1) (by omega)
  simpa only [HalfBlocks.row,rationalLift_apply,lift_mk,
    Nat.sub_add_cancel (by omega : 1 ≤ r)] using h

theorem eventually_actual_alternating_extension {ι : Type*} [Finite ι]
    (j : ℕ) (hj : 0 < j) (g : ι → LaurentSeries ℂ)
    (hg : AlgebraicIndependent (field seeds) g) :
    ∀ᶠ r in atTop,AlgebraicIndependent (field seeds)
      (fun o : Option ι ↦ o.elim (series (alternatingCompanion r j)) g) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (eventually_extends_finite_family j hj g hg)
  filter_upwards [eventually_ge_atTop (N+1)] with r hr
  have h := hN (r-1) (by omega)
  simpa only [HalfBlocks.row,rationalLift_apply,lift_mk,
    Nat.sub_add_cancel (by omega : 1 ≤ r)] using h

end
end BinomialPowerSums.Coincident.SignedPrescribed
