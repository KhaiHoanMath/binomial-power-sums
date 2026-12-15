import BinomialPowerSums.OrdinarySecondDigitTransfer
import BinomialPowerSums.SharedPrimeIndependence

/-!
# Lifting digit independence to the seed derivative field

The coefficient ring for the square window contains all seed
derivatives of both families and the parameter. Rational-linear
projection of the complex coefficients commutes with multiplication
by a rational row. The leading digit argument then applies after
clearing the finitely many coefficient denominators.
-/

namespace BinomialPowerSums.Coincident.DigitTangent

open PowerSeries PrimeJet Filter Finset
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section

local notation "L" => LaurentSeries ℂ

abbrev squareRing := coefficientRing (fun p ↦ p^2) 0

private theorem integral_of_den_zero {p : ℕ} (hp : p.Prime) (q : ℚ)
    (hq : denExponent p q=0) : padicNorm p q ≤ 1 := by
  let : Fact p.Prime := ⟨hp⟩
  have hd : ¬p ∣ q.den := by
    intro h
    have hh := hp.factorization_pos_of_dvd q.den_nz h
    exact (Nat.ne_of_gt hh) hq
  rw [← Rat.num_div_den q,padicNorm.div,(padicNorm.nat_eq_one_iff _).mpr hd,div_one]
  exact padicNorm.of_int _

theorem project_bounded {f : ℂ⟦X⟧} (hf : f ∈ squareRing) (φ : Module.Dual ℚ ℂ) :
    ∀ᶠ p : ℕ in atTop,p.Prime → Bounded p (project φ f) := by
  filter_upwards [project_mem hf φ 0] with p h hp n hn
  apply integral_of_den_zero hp
  have he := h hp (by simp only [Nat.mul_zero]; exact pow_pos hp.pos 2) n (by omega)
  simpa [allowance] using he

theorem complex_transfer {κ : Type*} [Fintype κ] (w : κ → ℕ)
    (f : κ → ℚ⟦X⟧) (c : κ → ℂ⟦X⟧) (hf : ∀ i,Leading (w i) (f i))
    (hc : ∀ i,c i ∈ squareRing) (hlin : LinearIndependent ℚ f)
    (hrel : ∑ i,c i * liftQ (f i) = 0) : ∀ i,c i = 0 := by
  intro i
  ext n
  rw [map_zero]
  by_contra hn
  obtain ⟨φ,hφ⟩ := Module.Projective.exists_dual_ne_zero ℚ hn
  have h := congrArg (project φ) hrel
  simp only [map_sum,proj_mul,map_zero] at h
  have he := rational_transfer w f (fun j ↦ project φ (c j)) hf
    (fun j ↦ project_bounded (hc j) φ) hlin h i
  apply hφ
  rw [← coeff_project,he,map_zero]

private theorem poly_mem (p : Polynomial ℂ) : (p : ℂ⟦X⟧) ∈ squareRing := by
  have hx : (X : ℂ⟦X⟧) ∈ squareRing := by
    have h : (X : ℚ⟦X⟧) ∈ rationalRing (fun p ↦ p^2) 0 := by
      apply of_integral
      intro n
      rw [coeff_X]
      split
      · exact ⟨1, by simp⟩
      · exact ⟨0, by simp⟩
    simpa [liftQ] using lift_mem h
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [Polynomial.coe_add]; exact add_mem hp hq
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.coe_mul, Polynomial.coe_C,
      Polynomial.coe_pow, Polynomial.coe_X]
    exact mul_mem (squareRing.algebraMap_mem a) (pow_mem hx n)

/-- The seed field is contained in the field of fractions of the square window ring. -/
theorem fraction (x : L) (hx : x ∈ field seeds) :
    ∃ f g : squareRing, (g.val : L) ≠ 0 ∧ (g.val : L)*x = (f.val : L) := by
  let j := (algebraMap ℂ⟦X⟧ L).comp (algebraMap squareRing ℂ⟦X⟧)
  change ∃ f g : squareRing, j g ≠ 0 ∧ j g * x = j f
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx =>
    obtain ⟨f,hf,rfl⟩ := SharedPrime.seeds_uniform (fun p ↦ p^2) 0 x hx
    refine ⟨⟨_, lift_mem hf⟩,1,by simp,?_⟩
    rw [map_one,one_mul]
    rfl
  | algebraMap a =>
    induction a using RatFunc.induction_on with
    | f p q hq =>
      rw [map_div₀]
      have he (z : Polynomial ℂ) :
          algebraMap (RatFunc ℂ) L (algebraMap (Polynomial ℂ) (RatFunc ℂ) z) =
            j ⟨z,poly_mem z⟩ := by
        change ((z : RatFunc ℂ) : L) = _
        rw [← RatFunc.coe_coe]
        rfl
      have hne : j ⟨q,poly_mem q⟩ ≠ 0 := by
        rw [← he]
        exact (map_ne_zero_iff _ (algebraMap (RatFunc ℂ) L).injective).mpr
          (RatFunc.algebraMap_ne_zero hq)
      refine ⟨⟨p,poly_mem p⟩,⟨q,poly_mem q⟩,hne,?_⟩
      rw [he,he,mul_div_cancel₀ _ hne]
  | add x y _ _ hx hy =>
    obtain ⟨a,b,hb,hx⟩ := hx
    obtain ⟨c,d,hd,hy⟩ := hy
    refine ⟨a*d+b*c,b*d,by rw [map_mul]; exact mul_ne_zero hb hd,?_⟩
    rw [map_mul,map_add,map_mul,map_mul,← hx,← hy]
    ring
  | mul x y _ _ hx hy =>
    obtain ⟨a,b,hb,hx⟩ := hx
    obtain ⟨c,d,hd,hy⟩ := hy
    refine ⟨a*c,b*d,by rw [map_mul]; exact mul_ne_zero hb hd,?_⟩
    rw [map_mul,map_mul,← hx,← hy]
    ring
  | inv x _ hx =>
    by_cases hz : x=0
    · exact ⟨0,1,by simp,by simp [hz]⟩
    obtain ⟨a,b,hb,hx⟩ := hx
    exact ⟨b,a,by rw [← hx]; exact mul_ne_zero hb hz,by rw [← hx,mul_inv_cancel_right₀ hz]⟩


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
    (f : κ → ℚ⟦X⟧) (hf : ∀ i,Leading (w i) (f i)) (hlin : LinearIndependent ℚ f) :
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
  have hz := complex_transfer w f (fun j ↦ (c j).val) hf
    (fun j ↦ (c j).property) hlin he i
  apply Subtype.ext
  change (x i).val = 0
  apply mul_left_cancel₀ hd
  rw [hc,hz,mul_zero,PowerSeries.coe_zero]

/-- A rationally independent family obeying the leading high-digit law
stays linearly independent over the entire derivative field of the seeds. -/
theorem linear_transfer {κ : Type*} (w : κ → ℕ)
    (f : κ → ℚ⟦X⟧) (hf : ∀ i,Leading (w i) (f i)) (hlin : LinearIndependent ℚ f) :
    LinearIndependent (field seeds) (fun i ↦ (liftQ (f i) : L)) := by
  apply linearIndependent_iff_finset_linearIndependent.mpr
  intro s
  exact finite_linear (fun i : s ↦ w i.val) (fun i ↦ f i.val)
    (fun i ↦ hf i.val) (hlin.comp _ Subtype.val_injective)

end
end BinomialPowerSums.Coincident.DigitTangent
