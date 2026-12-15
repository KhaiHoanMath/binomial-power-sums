import BinomialPowerSums.SignedCompleteRank
import BinomialPowerSums.CoincidentSignedRecovery

/-!
# Descent through the substitution of minus the square

The leading-digit law for the signed rows holds in the original variable.
Projecting coefficient series to rational coefficients first, the
substitution preserves integrality in the square window. This transfers
the result to the recurrence variable over the full seed derivative field.
-/

namespace BinomialPowerSums.SignedComplete

open Finset Filter PowerSeries Companions Coincident DigitTangent SignedHarmonicDigits
  SignedFreedom.Digits PrimeJet
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section
local notation "L" => LaurentSeries ℂ
set_option maxHeartbeats 500000

theorem expansion_injective : Function.Injective evenExpansion := by
  intro f g h
  ext n
  have he := congrArg (coeff (2*n)) h
  rw [coeff_evenExpansion,coeff_evenExpansion] at he
  exact mul_left_cancel₀ (by simp) he

private theorem bounded_even {p : ℕ} (hp : p.Prime) {f : ℚ⟦X⟧} (h : Bounded p f) :
    Bounded p (evenExpansion f) := by
  let : Fact p.Prime := ⟨hp⟩
  intro n hn
  obtain ⟨k,hk | hk⟩ : ∃ k, n=2*k ∨ n=2*k+1 := ⟨n/2,by omega⟩
  · subst n
    rw [coeff_evenExpansion,padicNorm.mul]
    have hu : padicNorm p ((-1:ℚ)^k) = 1 := by
      rcases neg_one_pow_eq_or ℚ k with hv | hv <;> rw [hv] <;> simp
    rw [hu,one_mul]
    exact h _ (by omega)
  · subst n
    rw [coeff_evenExpansion_odd]
    simp

private theorem complex_even {κ : Type*} [Fintype κ] (w : κ → ℕ)
    (f : κ → ℚ⟦X⟧) (c : κ → ℂ⟦X⟧) (hf : ∀ i,Leading (w i) (evenExpansion (f i)))
    (hc : ∀ i,c i ∈ squareRing) (hlin : LinearIndependent ℚ (evenExpansion ∘ f))
    (hrel : ∑ i,c i * liftQ (f i) = 0) : ∀ i,c i = 0 := by
  intro i
  ext n
  rw [map_zero]
  by_contra hn
  obtain ⟨φ,hφ⟩ := Module.Projective.exists_dual_ne_zero ℚ hn
  have h := congrArg evenExpansion (congrArg (project φ) hrel)
  simp only [map_sum,proj_mul,map_zero,map_mul] at h
  have he := rational_transfer w (evenExpansion ∘ f) (fun j ↦ evenExpansion (project φ (c j))) hf
    (fun j ↦ by
      filter_upwards [project_bounded (hc j) φ] with p hh hp
      exact bounded_even hp (hh hp)) hlin h i
  have hz := expansion_injective (he.trans (map_zero evenExpansion).symm)
  apply hφ
  rw [← coeff_project,hz,map_zero]

private theorem common_denominator {κ : Type*} [Fintype κ] (x : κ → field seeds) :
    ∃ d : L, d ≠ 0 ∧ ∃ c : κ → squareRing, ∀ i, d * (x i).val = ((c i).val : L) := by
  classical
  choose f g hg he using fun i ↦ fraction (x i).val (x i).property
  let j := (algebraMap ℂ⟦X⟧ L).comp (algebraMap squareRing ℂ⟦X⟧)
  refine ⟨∏ i,j (g i),prod_ne_zero_iff.mpr (fun i _ ↦ hg i),
    fun i ↦ (∏ k ∈ univ.erase i,g k) * f i,?_⟩
  intro i
  change (∏ k,j (g k)) * (x i).val = j ((∏ k ∈ univ.erase i,g k) * f i)
  rw [← prod_erase_mul _ _ (mem_univ i),mul_assoc,map_mul,map_prod]
  exact congrArg (_ * ·) (he i)

private theorem finite_linear {κ : Type*} [Fintype κ] (w : κ → ℕ)
    (f : κ → ℚ⟦X⟧) (hf : ∀ i,Leading (w i) (evenExpansion (f i))) (hlin : LinearIndependent ℚ (evenExpansion ∘ f)) :
    LinearIndependent (field seeds) (fun i ↦ (liftQ (f i) : L)) := by
  rw [Fintype.linearIndependent_iff]
  intro x hx i
  obtain ⟨d,hd,c,hc⟩ := common_denominator x
  have hj := IsFractionRing.injective ℂ⟦X⟧ L
  have he : ∑ j,(c j).val * liftQ (f j) = 0 := by
    apply hj
    rw [map_zero,map_sum,← mul_zero d,← hx,Finset.mul_sum]
    apply sum_congr rfl
    intro j _
    change _ = d * ((x j).val * (liftQ (f j) : L))
    rw [map_mul,← mul_assoc, hc]
    rfl
  have hz := complex_even w f (fun j ↦ (c j).val) hf
    (fun j ↦ (c j).property) hlin he i
  apply Subtype.ext
  change (x i).val = 0
  apply mul_left_cancel₀ hd
  rw [hc,hz,mul_zero,PowerSeries.coe_zero]

theorem linear_even {κ : Type*} (w : κ → ℕ)
    (f : κ → ℚ⟦X⟧) (hf : ∀ i,Leading (w i) (evenExpansion (f i))) (hlin : LinearIndependent ℚ (evenExpansion ∘ f)) :
    LinearIndependent (field seeds) (fun i ↦ (liftQ (f i) : L)) := by
  apply linearIndependent_iff_finset_linearIndependent.mpr
  intro s
  exact finite_linear (fun i : s ↦ w i.val) (fun i ↦ f i.val)
    (fun i ↦ hf i.val) (hlin.comp _ Subtype.val_injective)

section Polynomial
open MvPolynomial
variable {σ : Type*}

private theorem evaluated_monomials {x : σ → ℚ⟦X⟧} (hx : AlgebraicIndependent ℚ x) :
    LinearIndependent ℚ (fun m : σ →₀ ℕ ↦ aeval x (monomial m (1:ℚ))) := by
  have h := (basisMonomials σ ℚ).linearIndependent.map' (aeval x).toLinearMap
    (LinearMap.ker_eq_bot.mpr (algebraicIndependent_iff_injective_aeval.mp hx))
  rw [coe_basisMonomials] at h
  exact h

private theorem of_monomials {K A : Type*} [Field K] [CommRing A] [Algebra K A]
    {x : σ → A} (h : LinearIndependent K
      (fun m : σ →₀ ℕ ↦ aeval x (monomial m (1:K)))) : AlgebraicIndependent K x := by
  classical
  rw [algebraicIndependent_iff]
  intro P hp
  have he : ∑ m ∈ P.support, P.coeff m • aeval x (monomial m (1:K)) = 0 := by
    have hsum := congrArg (aeval x) P.as_sum
    rw [hp,map_sum] at hsum
    rw [hsum]
    apply sum_congr rfl
    intro m _
    rw [aeval_monomial,aeval_monomial,map_one,one_mul,Algebra.smul_def]
  ext1 m
  rw [MvPolynomial.coeff_zero]
  by_cases hm : m ∈ P.support
  · exact linearIndependent_iff'.mp h P.support (fun j ↦ P.coeff j) he m hm
  · simpa using hm


theorem transfer {x : σ → ℚ⟦X⟧}
    (hx : AlgebraicIndependent ℚ (evenExpansion ∘ x))
    (w : (σ →₀ ℕ) → ℕ)
    (h : ∀ m : σ →₀ ℕ, Leading (w m) (aeval (evenExpansion ∘ x) (monomial m (1:ℚ)))) :
    AlgebraicIndependent (field seeds) (fun j ↦ (liftQ (x j) : L)) := by
  apply of_monomials
  let f := fun m : σ →₀ ℕ ↦ aeval x (monomial m (1:ℚ))
  have hq : (evenExpansion ∘ f) =
      (fun m : σ →₀ ℕ ↦ aeval (evenExpansion ∘ x) (monomial m (1:ℚ))) := by
    funext m
    simp only [f,Function.comp_apply,aeval_monomial,map_one,one_mul,Finsupp.prod,map_prod,map_pow]
  have hh : ∀ i,Leading (w i) (evenExpansion (f i)) := by
    intro i
    rw [show evenExpansion (f i) = _ from congrFun hq i]
    exact h i
  have ht := linear_even w f hh (hq.symm ▸ evaluated_monomials hx)
  have heq : (fun m : σ →₀ ℕ ↦ aeval (fun j ↦ (liftQ (x j) : L)) (monomial m (1:field seeds))) =
      (fun i ↦ (liftQ (f i) : L)) := by
    funext m
    simp only [f,aeval_monomial,map_one,one_mul,Finsupp.prod,map_prod,map_pow]
  rw [heq]
  exact ht

end Polynomial

theorem even_expansion (s j : ℕ) :
    S (s+1) (2*j) = evenExpansion (HalfBlocks.row s j) := by
  ext n
  obtain ⟨k,hk | hk⟩ : ∃ k, n=2*k ∨ n=2*k+1 := ⟨n/2,by omega⟩
  · subst n
    rw [S,coeff_mk,coeff_evenExpansion,HalfBlocks.row,coeff_mk,
      alternatingCompanion,alternatingSeries,show (-1:ℚ⟦X⟧)^k=C ((-1:ℚ)^k) by simp,
      coeff_C_mul,←mul_assoc,←pow_add,show k+k=2*k by omega,pow_mul]
    norm_num
  · subst n
    rw [S,coeff_mk,coeff_evenExpansion_odd]
    have h := congrArg (coeff (2*j))
      (row_reflection (-1) (by norm_num) (s+1) (2*k+1) reciprocalWeight)
    simp only [coeff_rescale,show (-1:ℤ)^(2*k+1) = -1 from
      Odd.neg_one_pow (odd_two_mul_add_one _),Int.cast_neg,Int.cast_one,
      neg_one_mul,map_neg] at h
    rw [pow_mul] at h
    norm_num at h
    linarith


def folded (s j : ℕ) := HalfBlocks.row s j * halfInverse s

theorem expansion_folded (s j : ℕ) : evenExpansion (folded s j) = value s (2*j) := by
  rw [folded,map_mul,← even_expansion,← inv_expansion,value]

end
end BinomialPowerSums.SignedComplete
