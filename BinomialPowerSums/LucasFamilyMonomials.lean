import BinomialPowerSums.LucasFamily
import BinomialPowerSums.LucasFamilySeparation

/-! # Algebraic independence of Lucas series with distinct positive radii

Cancel common factors from a putative monomial equality. The smallest
radius that remains occurs on only one side. The corresponding product has
nonnegative coefficients, polylogarithmic growth and exactly this radius.
The other side converges on a larger interval.
-/

namespace BinomialPowerSums.LucasRelations

open Finset PowerSeries
open scoped PowerSeries LaurentSeries RatFunc Polynomial

noncomputable section

variable {ι : Type} [Fintype ι] {F : ι → ℝ⟦X⟧} {R : ι → ℝ}

omit [Fintype ι] in
private theorem normal_product (h : ∀ i, RadiusBounds (F i) (R i)) (a : ι → ℕ)
    (s : Finset ι) : Normalized (∏ i ∈ s, F i ^ a i) :=
  prod_induction _ _ (fun _ _ h₁ h₂ ↦ h₁.mul h₂) Normalized.one
    (fun i _ ↦ (h i).normalized.pow _)

private theorem inside_product (h : ∀ i, RadiusBounds (F i) (R i)) (a : ι → ℕ)
    {x : ℝ} (hx : 0 < x) (hb : ∀ i, 0 < a i → x < R i) :
    Converges (∏ i, F i ^ a i) x := by
  refine prod_induction _ (fun p ↦ Converges p x) (fun _ _ h₁ h₂ ↦ h₁.mul h₂)
    (one_converges _) ?_
  intro i _
  by_cases ha : a i = 0
  · rw [ha,pow_zero]
    exact one_converges _
  exact ((h i).inside hx (hb i (by omega))).pow _

private theorem slow_product (h : ∀ i, RadiusBounds (F i) (R i)) (a : ι → ℕ)
    {x : ℝ} (hx : 0 < x) (hb : ∀ i, 0 < a i → x ≤ R i) :
    Slow (∏ i, F i ^ a i) x := by
  refine prod_induction _ (fun p ↦ Slow p x) (fun _ _ h₁ h₂ ↦ h₁.mul h₂)
    (Slow.one _) ?_
  intro i _
  by_cases ha : a i = 0
  · rw [ha,pow_zero]
    exact Slow.one _
  exact ((h i).slow hx (hb i (by omega))).pow _

private theorem outside_product (h : ∀ i, RadiusBounds (F i) (R i)) (a : ι → ℕ)
    (i : ι) (hi : 0 < a i) {x : ℝ} (hx : R i < x) : ¬ Converges (∏ j, F j ^ a j) x := by
  classical
  intro hs
  have hx' := ((h i).positive.trans hx).le
  rw [← mul_prod_erase _ _ (mem_univ i)] at hs
  have he := ((h i).normalized.pow (a i)).of_mul_converges
    (normal_product h a _) hx' hs
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  rw [hk,pow_succ'] at he
  exact (h i).outside x hx ((h i).normalized.of_mul_converges ((h i).normalized.pow k) hx' he)

private theorem min_gap (a : ι → ℕ) {x : ℝ} (h : ∀ i, 0 < a i → x < R i) :
    ∃ U, x < U ∧ ∀ i, 0 < a i → U ≤ R i := by
  classical
  let s := univ.filter (fun i ↦ 0 < a i)
  by_cases hs : s.Nonempty
  · obtain ⟨i,hi,hm⟩ := exists_min_image s R hs
    exact ⟨R i,h i (mem_filter.mp hi).2,fun j hj ↦ hm j (mem_filter.mpr ⟨mem_univ j,hj⟩)⟩
  exact ⟨x+1,by linarith,fun i hi ↦ False.elim
    (hs ⟨i,mem_filter.mpr ⟨mem_univ i,hi⟩⟩)⟩

private theorem separate_greater (h : ∀ i, RadiusBounds (F i) (R i)) (hr : Function.Injective R)
    (a b : ι → ℕ) (i : ι) (hi : b i < a i) (hm : ∀ j, a j ≠ b j → R i ≤ R j)
    (P Q : ℝ[X]) (hp : P ≠ 0) (hq : Q ≠ 0) :
    (P : ℝ⟦X⟧) * (∏ j, F j ^ a j) ≠ (Q : ℝ⟦X⟧) * ∏ j, F j ^ b j := by
  let c (j : ι) := min (a j) (b j)
  let u (j : ι) := a j - c j
  let v (j : ι) := b j - c j
  have hu (j : ι) (hj : 0 < u j) : R i ≤ R j := by
    apply hm
    unfold u c at hj
    omega
  have hv (j : ι) (hj : 0 < v j) : R i < R j := by
    unfold v c at hj
    apply lt_of_le_of_ne (hm j (by omega))
    intro he
    have he' := hr he
    subst j
    omega
  obtain ⟨U,hU,hl⟩ := min_gap v hv
  have hpos := (h i).positive
  have hx : 0 < u i := by unfold u c; omega
  have hn := separate_by_radius hpos hU (normal_product h u univ) (normal_product h v univ)
    (slow_product h u hpos hu)
    (fun _ hx hlt ↦ inside_product h u hx (fun j hj ↦ hlt.trans_le (hu j hj)))
    (fun _ hx' ↦ outside_product h u i hx hx')
    (fun _ hx hlt ↦ inside_product h v hx (fun j hj ↦ hlt.trans_le (hl j hj))) P Q hp hq
  have hne : (∏ j, F j ^ c j) ≠ 0 := by
    intro he
    have ht := (normal_product h c univ).first
    rw [he,map_zero] at ht
    exact zero_ne_one ht
  intro he
  apply hn
  apply mul_right_cancel₀ hne
  rw [mul_assoc,mul_assoc,← prod_mul_distrib,← prod_mul_distrib]
  have ha (j) : u j + c j = a j := Nat.sub_add_cancel (min_le_left _ _)
  have hb (j) : v j + c j = b j := Nat.sub_add_cancel (min_le_right _ _)
  simp_rw [← pow_add,ha,hb]
  exact he

/-- Positive real series admitting the indicated bounds at distinct
radii have no nontrivial rational quotient of monomials. -/
theorem distinct_radii_separate (h : ∀ i, RadiusBounds (F i) (R i))
    (hr : Function.Injective R) (a b : ι → ℕ) (hab : a ≠ b)
    (P Q : ℝ[X]) (hp : P ≠ 0) (hq : Q ≠ 0) :
    (P : ℝ⟦X⟧) * (∏ j, F j ^ a j) ≠ (Q : ℝ⟦X⟧) * ∏ j, F j ^ b j := by
  classical
  let s := univ.filter (fun j ↦ a j ≠ b j)
  have hs : s.Nonempty := by
    obtain ⟨j,hj⟩ := Function.ne_iff.mp hab
    exact ⟨j,mem_filter.mpr ⟨mem_univ j,hj⟩⟩
  obtain ⟨i,hi,hmin⟩ := exists_min_image s R hs
  have hm (j) (hj : a j ≠ b j) := hmin j (mem_filter.mpr ⟨mem_univ j,hj⟩)
  rcases lt_or_gt_of_ne (mem_filter.mp hi).2 with hlt|hlt
  · exact (separate_greater h hr b a i hlt (fun j hj ↦ hm j hj.symm) Q P hq hp).symm
  exact separate_greater h hr a b i hlt hm P Q hp hq

/-- A Lucas family with positive coefficients and the stated growth
bound at pairwise distinct radii is algebraically independent. -/
theorem independent_of_distinct_radii {f : ι → ℤ⟦X⟧}
    (hd : ∀ i, Digits (f i)) (h0 : ∀ i, constantCoeff (f i) = 1)
    (h : ∀ i, RadiusBounds (PowerSeries.map (Int.castRingHom ℝ) (f i)) (R i))
    (hr : Function.Injective R) :
    AlgebraicIndependent (RatFunc ℂ) (fun i ↦ complexSeries (f i)) := by
  by_contra hn
  obtain ⟨a,b,hab,P,Q,hp,hq,he⟩ := family_quotient hd h0 hn
  let ρ := Int.castRingHom ℝ
  have hm : Function.Injective (Polynomial.map ρ) :=
    Polynomial.map_injective ρ (Int.cast_injective (α := ℝ))
  have hn' (D : ℤ[X]) (hd : D ≠ 0) : D.map ρ ≠ 0 := by
    intro hz
    exact hd (hm (hz.trans (Polynomial.map_zero ρ).symm))
  apply distinct_radii_separate h hr a b hab _ _ (hn' P hp) (hn' Q hq)
  have hv := congrArg (PowerSeries.map ρ) he
  simp only [map_mul,map_prod,map_pow,← Polynomial.polynomial_map_coe] at hv
  exact hv

end
end BinomialPowerSums.LucasRelations
