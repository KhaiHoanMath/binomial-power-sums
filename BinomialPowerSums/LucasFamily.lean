import BinomialPowerSums.SeedPairCriterion

/-! # A finite Lucas family criterion

The support of a polynomial dependence indexes a finite list of distinct
monomials. Cartier extraction and integral descent applied to that list
give an equality between two monomials up to polynomial factors. This
gives an equivalence over the full field of complex rational functions.
-/

namespace BinomialPowerSums.LucasRelations

open Finset CompanionJets Companions
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section

variable {ι : Type} [Fintype ι]

/-- Distinct monomials are never proportional over the rational functions. -/
def NoRationalQuotients (x : ι → LaurentSeries ℂ) : Prop :=
  ∀ a b : ι → ℕ, a ≠ b → ∀ z : RatFunc ℂ,
    (∏ i, x i ^ a i) ≠ (z : LaurentSeries ℂ) * ∏ i, x i ^ b i

theorem no_quotients_of_independent {x : ι → LaurentSeries ℂ}
    (h : AlgebraicIndependent (RatFunc ℂ) x) : NoRationalQuotients x := by
  classical
  intro a b hab z he
  let A : ι →₀ ℕ := Finsupp.equivFunOnFinite.symm a
  let B : ι →₀ ℕ := Finsupp.equivFunOnFinite.symm b
  have hne : B ≠ A := fun h ↦ hab (Finsupp.equivFunOnFinite.symm.injective h.symm)
  have hm : MvPolynomial.monomial A (1 : RatFunc ℂ) = MvPolynomial.monomial B z := by
    apply (algebraicIndependent_iff_injective_aeval.mp h)
    rw [MvPolynomial.aeval_monomial,MvPolynomial.aeval_monomial,
      Finsupp.prod_pow,Finsupp.prod_pow,map_one,one_mul]
    simpa [A,B] using he
  have hc := congrArg (MvPolynomial.coeff A) hm
  simp [hne] at hc

theorem descend_family (f : ι → ℤ⟦X⟧)
    (h : ¬ AlgebraicIndependent (RatFunc ℂ) (fun i ↦ complexSeries (f i))) :
    ∃ d : ℕ, ∃ e : Fin (d+1) → ι → ℕ, Function.Injective e ∧
      ∃ P : Fin (d+1) → Polynomial ℤ, (∃ k, P k ≠ 0) ∧
        ∑ k, (P k : ℤ⟦X⟧) * ∏ i, f i ^ e k i = 0 := by
  classical
  rw [algebraicIndependent_iff] at h
  push Not at h
  obtain ⟨Q,hQ,hn⟩ := h
  let S := Q.support
  have hs : 0 < S.card := card_pos.mpr (MvPolynomial.support_nonempty.mpr hn)
  let d := S.card - 1
  let σ : Fin (d+1) ≃ S :=
    (Fintype.equivFinOfCardEq ((Fintype.card_coe S).trans (Nat.sub_add_cancel hs).symm)).symm
  let E (k : Fin (d+1)) := (σ k).val
  let e (k : Fin (d+1)) (i : ι) := E k i
  have hi : Function.Injective e := by
    intro i j he
    apply σ.injective
    apply Subtype.ext
    exact Finsupp.ext (congrFun he)
  let w (k : Fin (d+1)) := Q.coeff (E k)
  have hw : w 0 ≠ 0 := MvPolynomial.mem_support_iff.mp (σ 0).property
  let F (k : Fin (d+1)) := ∏ i, f i ^ e k i
  let B (s : ι →₀ ℕ) :=
    algebraMap (RatFunc ℂ) (LaurentSeries ℂ) (Q.coeff s) * ∏ i, complexSeries (f i) ^ s i
  have he : ∑ k, B (E k) = 0 := by
    rw [MvPolynomial.aeval_def,MvPolynomial.eval₂_eq'] at hQ
    exact (σ.sum_comp (fun s : S ↦ B s.val)).trans ((sum_attach S B).trans hQ)
  have ht : ∑ k, algebraMap (RatFunc ℂ) (LaurentSeries ℂ) (w k) * complexSeries (F k) = 0 := by
    simp only [F,map_prod,map_pow]
    exact he
  obtain ⟨P,hP,hz⟩ := descend_linear F w 0 hw ht
  exact ⟨d,e,hi,P,⟨0,hP⟩,hz⟩

theorem digits_monomial {f : ι → ℤ⟦X⟧} (hd : ∀ i, Digits (f i)) (a : ι → ℕ) :
    BoundedDigits (∏ i, f i ^ a i) (∑ i, a i) := by
  classical
  induction (univ : Finset ι) using Finset.induction_on with
  | empty =>
    simp only [prod_empty,sum_empty]
    filter_upwards with p pp
    exact ⟨1,by simp,by simp⟩
  | @insert i s hi ih =>
    rw [prod_insert hi,sum_insert hi]
    exact ((hd i).powers _).mul ih

/-- Any dependence is witnessed by two distinct monomials whose ratio
is rational, with integral polynomials representing its numerator and
denominator. -/
theorem family_quotient {f : ι → ℤ⟦X⟧} (hd : ∀ i, Digits (f i))
    (h0 : ∀ i, PowerSeries.constantCoeff (f i) = 1)
    (h : ¬ AlgebraicIndependent (RatFunc ℂ) (fun i ↦ complexSeries (f i))) :
    ∃ a b : ι → ℕ, a ≠ b ∧ ∃ P Q : Polynomial ℤ, P ≠ 0 ∧ Q ≠ 0 ∧
      (P : ℤ⟦X⟧) * (∏ i, f i ^ a i) = (Q : ℤ⟦X⟧) * ∏ i, f i ^ b i := by
  obtain ⟨d,e,hi,P,hp,he⟩ := descend_family f h
  let E (k : ℕ) := if h : k < d+1 then e ⟨k,h⟩ else 0
  let F (k : ℕ) := ∏ i, f i ^ E k i
  have hu : ∀ k, PowerSeries.constantCoeff (F k) = 1 := by simp [F,h0]
  have hv (k) : ∃ m, BoundedDigits (F k) m := ⟨_,digits_monomial hd _⟩
  have hw : ∑ i, (P i : ℤ⟦X⟧) * F i.val = 0 := by
    simpa only [F,E,dif_pos (Fin.isLt _)] using he
  obtain ⟨i,j,hi',hj',hne,hq⟩ := rational_quotient hu hv ⟨d,le_rfl,P,hp,hw⟩
  refine ⟨E i,E j,?_,hq⟩
  unfold E
  rw [dif_pos (by omega),dif_pos (by omega)]
  exact fun he ↦ hne (congrArg Fin.val (hi he))

theorem family_independent_iff (f : ι → ℤ⟦X⟧) (hd : ∀ i, Digits (f i))
    (h0 : ∀ i, PowerSeries.constantCoeff (f i) = 1) :
    AlgebraicIndependent (RatFunc ℂ) (fun i ↦ complexSeries (f i)) ↔
      NoRationalQuotients (fun i ↦ complexSeries (f i)) := by
  refine ⟨no_quotients_of_independent,fun hn ↦ ?_⟩
  by_contra h
  obtain ⟨a,b,hab,P,Q,hp,_,he⟩ := family_quotient hd h0 h
  let ψ := algebraMap (Polynomial ℂ) (RatFunc ℂ)
  let φ := algebraMap (RatFunc ℂ) (LaurentSeries ℂ)
  let L (T : Polynomial ℤ) := ψ (T.map (Int.castRingHom ℂ))
  have ht (T : Polynomial ℤ) : complexSeries (T : ℤ⟦X⟧) = φ (L T) := by
    change ((PowerSeries.map (Int.castRingHom ℂ) (T : ℤ⟦X⟧) : ℂ⟦X⟧) : LaurentSeries ℂ) = _
    rw [← Polynomial.polynomial_map_coe]
    exact RatFunc.coe_coe _
  have hm : φ (L P) ≠ 0 := (map_ne_zero_iff _ φ.injective).mpr
    ((map_ne_zero_iff _ (RatFunc.algebraMap_injective ℂ)).mpr
      ((Polynomial.map_ne_zero_iff (Int.cast_injective (α := ℂ))).mpr hp))
  have hq := congrArg complexSeries he
  simp only [map_mul,ht,map_prod,map_pow] at hq
  apply hn a b hab (L Q / L P)
  apply mul_left_cancel₀ hm
  rw [← mul_assoc,show ((L Q / L P : RatFunc ℂ) : LaurentSeries ℂ) = φ (L Q / L P) from rfl,
    map_div₀,mul_div_cancel₀ _ hm]
  exact hq

/-- The integral power series attached to each of the two label constructors. -/
def seed : Label → ℤ⟦X⟧
  | .ordinary s => PowerSeries.mk fun n ↦ (ordinary (s+3) n : ℤ)
  | .alternating s => PowerSeries.mk (alternating (s+3))

theorem seed_constant (f : Label) : PowerSeries.constantCoeff (seed f) = 1 := by
  cases f <;> simp [seed]

private theorem map_mk (R : Type) [CommRing R] (u : ℕ → ℤ) :
    PowerSeries.map (Int.castRingHom R) (PowerSeries.mk u) = PowerSeries.mk fun i ↦ (u i : R) := by
  ext n
  simp

theorem seed_digits (f : Label) : Digits (seed f) := by
  cases f with
  | ordinary s =>
    unfold Digits
    simp_rw [seed,map_mk]
    exact ordinary_digits (by omega : 0 < s+3)
  | alternating s =>
    unfold Digits
    simp_rw [seed,map_mk]
    exact alternating_digits (by omega : 0 < s+3)

theorem complexSeries_seed (f : Label) :
    complexSeries (seed f) = series (f.companion f.seedIndex) := by
  cases f with
  | ordinary s =>
    change complexSeries (seed (.ordinary s)) = series (ordinaryCompanion (s+3) 0)
    rw [show ordinaryCompanion (s+3) 0 = (fun n ↦ (ordinary (s+3) n : ℚ)) by ext n; simp]
    simp [seed,complexSeries,series,map_mk]
  | alternating s =>
    change complexSeries (seed (.alternating s)) = series (alternatingCompanion (s+3) 0)
    rw [show alternatingCompanion (s+3) 0 = (fun n ↦ (alternating (s+3) n : ℚ)) by ext n; simp]
    simp [seed,complexSeries,series,map_mk]

theorem seed_family_iff (F : ι → Label) :
    AlgebraicIndependent (RatFunc ℂ) (fun i ↦ series ((F i).companion (F i).seedIndex)) ↔
      NoRationalQuotients (fun i ↦ series ((F i).companion (F i).seedIndex)) := by
  simpa only [complexSeries_seed] using family_independent_iff (fun i ↦ seed (F i))
    (fun i ↦ seed_digits (F i)) (fun i ↦ seed_constant (F i))

end
end BinomialPowerSums.LucasRelations
