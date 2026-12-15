import BinomialPowerSums.OrdinarySecondDigitConstants

/-! Scalar transfer for arbitrary finite sums of homogeneous laws. -/

namespace BinomialPowerSums.Coincident.DigitTangent

open PowerSeries PrimeJet Filter Finset
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section

local notation "L" => LaurentSeries ℂ

private theorem combined_rational {κ ι : Type*} [Fintype κ] [Fintype ι] {e : ι → ℕ}
    (f : κ → ℚ⟦X⟧) (t : κ → ι → ℚ⟦X⟧) (c : κ → ℚ⟦X⟧) (hf : ∀ i,Combined e (f i) (t i))
    (hc : ∀ i,∀ᶠ p : ℕ in atTop,p.Prime → Bounded p (c i))
    (hlin : LinearIndependent ℚ f) (hrel : ∑ i,c i * f i = 0) : ∀ i,c i = 0 := by
  choose κ' inst w F T h ht hu using hf
  let _ : ∀ i, Fintype (κ' i) := inst
  have h' : ∑ z : Σ i,κ' i, c z.1 * F z.1 z.2 = 0 := by
    simpa only [Fintype.sum_sigma,← Finset.mul_sum,ht] using hrel
  intro i
  ext b
  rw [map_zero]
  have he := extract_all (fun z : Σ i,κ' i ↦ w z.1 z.2) (fun z ↦ F z.1 z.2)
    (fun z ↦ c z.1) (fun z ↦ (h z.1 z.2).leading) (fun z ↦ hc z.1) h' b
  simp only [Fintype.sum_sigma,← Finset.smul_sum,ht] at he
  exact Fintype.linearIndependent_iff.mp hlin (fun j ↦ coeff b (c j)) he i

private theorem combined_complex {κ : Type*} [Fintype κ] {ι : Type*} [Fintype ι] {e : ι → ℕ}
    (f : κ → ℚ⟦X⟧) (c : κ → ℂ⟦X⟧) (t : κ → ι → ℚ⟦X⟧) (hf : ∀ i,Combined e (f i) (t i))
    (hc : ∀ i,c i ∈ squareRing) (hlin : LinearIndependent ℚ f)
    (hrel : ∑ i,c i * liftQ (f i) = 0) : ∀ i,c i = 0 := by
  intro i
  ext n
  rw [map_zero]
  by_contra hn
  obtain ⟨φ,hφ⟩ := Module.Projective.exists_dual_ne_zero ℚ hn
  have h := congrArg (project φ) hrel
  simp only [map_sum,proj_mul,map_zero] at h
  have he := combined_rational f t (fun j ↦ project φ (c j)) hf
    (fun j ↦ project_bounded (hc j) φ) hlin h i
  apply hφ
  rw [← coeff_project,he,map_zero]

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

theorem combined_linear {κ : Type*} [Fintype κ] {ι : Type*} [Fintype ι] {e : ι → ℕ}
    (f : κ → ℚ⟦X⟧) (t : κ → ι → ℚ⟦X⟧) (hf : ∀ i,Combined e (f i) (t i)) (hlin : LinearIndependent ℚ f) :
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
  have hz := combined_complex f (fun j ↦ (c j).val) t hf
    (fun j ↦ (c j).property) hlin he i
  apply Subtype.ext
  change (x i).val = 0
  apply mul_left_cancel₀ hd
  rw [hc,hz,mul_zero,PowerSeries.coe_zero]


end
end BinomialPowerSums.Coincident.DigitTangent
