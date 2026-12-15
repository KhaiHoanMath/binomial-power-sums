import BinomialPowerSums.OrdinarySecondDigitProducts

/-!
# Rational coordinates of the ordinary companion families

For each exponent choose two polynomial combinations of its
normalized companions. If their Wronskian is nonzero, their ratio
is a valid coordinate. One such coordinate from each exponent is
algebraically independent over the seed derivative field, including
for an infinite set of exponents.
-/

namespace BinomialPowerSums.Coincident.DigitTangent

open Finset MvPolynomial PrimeJet
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section

local notation "L" => LaurentSeries ℂ
local notation "K" => field seeds

variable {ι : Type*} {e : ι → ℕ}

private theorem lift_nonzero {f : ℚ⟦X⟧} (h : f ≠ 0) : (liftQ f : L) ≠ 0 := by
  intro he
  have hq : liftQ f = 0 := by
    apply IsFractionRing.injective ℂ⟦X⟧ L
    rw [map_zero]
    exact he
  apply h
  ext n
  have h' := congrArg (PowerSeries.coeff n) hq
  simpa using h'

private theorem clear_eval [Fintype ι] (f g : ι → ℚ⟦X⟧)
    (hg : ∀ i,g i ≠ 0) (P : MvPolynomial ι K) (m : ι →₀ ℕ) (hm : m ∈ P.support) :
    P.coeff m • (liftQ (cleared f g (fun i ↦ P.degreeOf i) m) : L) =
      (aeval (fun i ↦ (liftQ (f i) : L) / (liftQ (g i) : L))
        (monomial m (P.coeff m))) * (∏ i,(liftQ (g i) : L)^(P.degreeOf i)) := by
  rw [aeval_monomial,Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
    Algebra.smul_def,mul_assoc,← Finset.prod_mul_distrib]
  congr 1
  simp only [cleared,map_prod,map_mul,map_pow]
  apply prod_congr rfl
  intro i _
  have hi := monomial_le_degreeOf i hm
  rw [div_pow,div_mul_eq_mul_div,eq_div_iff (pow_ne_zero _ (lift_nonzero (hg i))),
    mul_assoc,← pow_add,Nat.sub_add_cancel hi]

private theorem finite_projective [Fintype ι] (he : Function.Injective e) (hr : ∀ i,3 ≤ e i)
    (f g : ι → ℚ⟦X⟧)
    (hf : ∀ i, f i ∈ Algebra.adjoin ℚ (Set.range (ratio (e i))))
    (hg : ∀ i, g i ∈ Algebra.adjoin ℚ (Set.range (ratio (e i))))
    (hu : ∀ i, slope (f i) (g i) ≠ 0) :
    AlgebraicIndependent K (fun i ↦ (liftQ (f i) : L) / (liftQ (g i) : L)) := by
  classical
  rw [algebraicIndependent_iff]
  intro P hP
  let m (k : P.support) : ι → ℕ := k.val
  let b (i : ι) := P.degreeOf i
  have hb (k : P.support) (i : ι) : m k i ≤ b i := monomial_le_degreeOf i k.property
  have hm : Function.Injective m := fun _ _ h ↦ Subtype.ext (Finsupp.ext (congrFun h))
  have hlin := cleared_independent he hr f g hf hg hu b m hb hm
  have hgne (i : ι) : g i ≠ 0 := fun h ↦ hu i (by simp [slope,h,AperyConstants.euler])
  have hsum : ∑ k : P.support, P.coeff k.val • (liftQ (cleared f g b (m k)) : L) = 0 := by
    dsimp only [b,m]
    simp_rw [fun k : P.support ↦ clear_eval f g hgne P k.val k.property]
    rw [← sum_mul,← map_sum,← attach_eq_univ,
      sum_attach P.support (fun k ↦ monomial k (P.coeff k)),← P.as_sum,hP,zero_mul]
  ext1 k
  rw [coeff_zero]
  by_cases hk : k ∈ P.support
  · exact Fintype.linearIndependent_iff.mp hlin (fun j ↦ P.coeff j.val) hsum ⟨k,hk⟩
  · simpa using hk

theorem projective (he : Function.Injective e) (hr : ∀ i,3 ≤ e i)
    (f g : ι → ℚ⟦X⟧)
    (hf : ∀ i, f i ∈ Algebra.adjoin ℚ (Set.range (ratio (e i))))
    (hg : ∀ i, g i ∈ Algebra.adjoin ℚ (Set.range (ratio (e i))))
    (hu : ∀ i, slope (f i) (g i) ≠ 0) :
    AlgebraicIndependent K (fun i ↦ (liftQ (f i) : L) / (liftQ (g i) : L)) := by
  classical
  apply algebraicIndependent_of_finite_type
  intro s hs
  let : Fintype s := hs.fintype
  exact finite_projective (he.comp (Subtype.val_injective (p:=fun i ↦ i ∈ s)))
    (fun i ↦ hr i.val) (fun i ↦ f i.val) (fun i ↦ g i.val)
    (fun i ↦ hf i.val) (fun i ↦ hg i.val) (fun i ↦ hu i.val)

end
end BinomialPowerSums.Coincident.DigitTangent
