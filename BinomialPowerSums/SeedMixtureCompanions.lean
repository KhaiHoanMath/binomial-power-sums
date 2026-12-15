import BinomialPowerSums.SeedMixtureLaurent
import BinomialPowerSums.HigherJetIndependence

/-!
# Laurent solutions in the seed derivative field

Every Laurent solution of either seed equation that lies in the joint
seed derivative field is a constant multiple of its own seed. Indeed,
the positive companions of a single label are algebraically independent
over that field, by the prime denominator criterion.
-/

namespace BinomialPowerSums.SeedMixture

open PeriodSubquotient CompanionJets LucasRelations PrimeJet
open scoped RatFunc LaurentSeries Differential PowerSeries
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] FifthComplex.parameter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

local notation "K" => RatFunc ℂ
local notation "L" => LaurentSeries ℂ
local notation "E" => field seeds

private theorem linear_zero {ι F A : Type} [Fintype ι] [Field F] [Field A] [Algebra F A]
    {v : ι → A} (hi : AlgebraicIndependent F v) (a : ι → F) (b : F)
    (h : ∑ i, a i • v i = algebraMap F A b) : ∀ i, a i = 0 := by
  have he : (∑ i, MvPolynomial.C (a i) * MvPolynomial.X i) = MvPolynomial.C b := by
    apply (algebraicIndependent_iff_injective_aeval.mp hi)
    simpa only [map_sum,map_mul,MvPolynomial.aeval_C,MvPolynomial.aeval_X,Algebra.smul_def] using h
  have hz : b = 0 := by
    simpa using (congrArg MvPolynomial.constantCoeff he.symm)
  rw [hz,map_zero] at h
  exact Fintype.linearIndependent_iff.mp hi.linearIndependent a h

/-- A linear combination with coefficients in the seed differential field
can belong to that same field only if its positive coordinates vanish. -/
theorem positive_zero (f : Label) {q : ℕ} (h : q+1 ≤ f.width)
    (a : Fin (q+1) → E)
    (ha : (∑ i, a i • series (f.companion (Fin.castLE h i))) ∈ E) :
    ∀ i : Fin q, a i.succ = 0 := by
  let J (i : Fin q) := Fin.castLE h i.succ
  have hi : AlgebraicIndependent E (fun i => series (f.companion (J i))) := by
    apply companions_independent (fun _ => f) J (fun i => Nat.succ_pos i.val)
    intro i j hstage
    have he := congrArg (fun p => (ofLex p).2) hstage
    exact Fin.ext (Nat.succ.inj he)
  have h0 : series (f.companion (Fin.castLE h 0)) ∈ E :=
    IntermediateField.subset_adjoin _ _ ⟨f,Fin.castLE h 0,rfl,0,rfl⟩
  rw [Fin.sum_univ_succ] at ha
  have hb : (∑ i : Fin q, a i.succ • series (f.companion (J i))) ∈ E := by
    have hz : a 0 • series (f.companion (Fin.castLE h 0)) ∈ E :=
      (field seeds).mul_mem (a 0).prop h0
    simpa only [add_sub_cancel_left] using (field seeds).sub_mem ha hz
  exact linear_zero hi _ ⟨_,hb⟩ rfl

theorem positive_zero_base (f : Label) {q : ℕ} (h : q+1 ≤ f.width)
    (a : Fin (q+1) → K)
    (ha : (∑ i, a i • series (f.companion (Fin.castLE h i))) ∈ E) :
    ∀ i : Fin q, a i.succ = 0 := by
  let b (i) : E := ⟨_,(field seeds).algebraMap_mem (a i)⟩
  intro i
  have hn := positive_zero f h b ha i
  apply (algebraMap K L).injective
  rw [map_zero]
  exact congrArg Subtype.val hn

theorem taylor_combination {ι : Type} [Fintype ι] {u : ℕ → ℂ}
    (v : ι → ℕ → ℚ) (a : ι → ℂ)
    (h : ∀ n, u n = ∑ i, a i * (v i n : ℂ)) :
    ComplexSeed.jet u 0 = ∑ i, RatFunc.C (a i) • series (v i) := by
  have hp : PowerSeries.mk u = ∑ i, PowerSeries.C (a i) *
      PowerSeries.mk (fun n => (v i n : ℂ)) := by
    ext j
    simp [PowerSeries.coeff_C_mul,h]
  rw [ComplexSeed.jet,Function.iterate_zero_apply,hp,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul,Algebra.smul_def]
  have he : (HahnSeries.ofPowerSeries ℤ ℂ) (PowerSeries.C (a i)) =
      algebraMap K L (RatFunc.C (a i)) := by
    rw [← Polynomial.coe_C,RatFunc.coe_coe]
    rfl
  rw [he]
  rfl

theorem horizontal_expansion (f : Label) (φ : block f →ₗ[K] L)
    (hφ : (connection f).Horizontal ComplexSeed.ambient φ) :
    ∃ (q : ℕ) (h : q+1 ≤ f.width) (a : Fin (q+1) → ℂ),
      q+1 = f.homogeneous ∧
      φ (vector f 0) =
        ∑ i, RatFunc.C (a i) • series (f.companion (Fin.castLE h i)) := by
  have h (s : ℕ) : (s+5)/4 = (s+1)/4+1 := by omega
  cases f with
  | ordinary s =>
    obtain ⟨u,hu,hh⟩ := ordinary_horizontal s φ hφ
    rw [h s] at hh
    obtain ⟨a,ha⟩ := hh
    let k : (s+1)/4+1 ≤ (Label.ordinary s).width := by simp only [Label.width]; omega
    refine ⟨_,k,a,by simp only [Label.homogeneous,Label.exponent]; omega,hu.trans ?_⟩
    exact taylor_combination _ a ha
  | alternating s =>
    obtain ⟨u,hu,hh⟩ := alternating_horizontal s φ hφ
    rw [h s] at hh
    obtain ⟨a,ha⟩ := hh
    let k : (s+1)/4+1 ≤ (Label.alternating s).width := by simp only [Label.width]; omega
    refine ⟨_,k,a,by simp only [Label.homogeneous,Label.exponent]; omega,hu.trans ?_⟩
    exact taylor_combination _ a ha

theorem horizontal_scalar (f : Label) (φ : block f →ₗ[K] L)
    (hφ : (connection f).Horizontal ComplexSeed.ambient φ)
    (hy : φ (vector f 0) ∈ E) :
    ∃ c : ℂ, φ (vector f 0) = RatFunc.C c • series (f.companion f.seedIndex) := by
  obtain ⟨q,h,a,_,ha⟩ := horizontal_expansion f φ hφ
  rw [ha] at hy ⊢
  have hz := positive_zero_base f h (fun i => RatFunc.C (a i)) hy
  refine ⟨a 0,?_⟩
  rw [Fin.sum_univ_succ,Finset.sum_eq_zero (fun i _ =>
    show RatFunc.C (a (Fin.succ i)) • series (f.companion (Fin.castLE h i.succ)) = 0 from
      by rw [hz i,Algebra.smul_def,map_zero,zero_mul]),add_zero]
  rfl

end
end BinomialPowerSums.SeedMixture
