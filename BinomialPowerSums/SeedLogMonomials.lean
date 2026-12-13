import BinomialPowerSums.SeedLogHomogeneous
import BinomialPowerSums.LucasFamily

/-! # Grouping a Lucas relation by several degrees

Algebraic independence of the underlying seeds separates the different
exponent vectors. Each derivative of a seed reduces to a polynomial
times the expanded seed, and multiplication adds the degree bounds.
-/

namespace BinomialPowerSums.LucasRelations
open Finset Polynomial Filter
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section

variable {α : Type} [Fintype α]

/-- Distinct monomials in an independent family are linearly independent
over the integral polynomials. The grouping allows repeated monomials. -/
theorem group_monomials [DecidableEq (α → ℕ)] {f : α → ℤ⟦X⟧}
    (ht : AlgebraicIndependent (RatFunc ℂ) (fun i ↦ complexSeries (f i))) :
    IndependentCoefficients (fun e : α → ℕ ↦ ∏ i, f i ^ e i) := by
  classical
  intro J inst e P hz k
  let ρ := Int.castRingHom ℂ
  let c := algebraMap ℂ[X] (RatFunc ℂ)
  let φ : ℤ[X] →+* RatFunc ℂ := c.comp (Polynomial.mapRingHom ρ)
  have hφ : Function.Injective φ := (RatFunc.algebraMap_injective ℂ).comp
    (Polynomial.map_injective ρ (show Function.Injective ρ from Int.cast_injective))
  have hm (p : ℤ[X]) :
      algebraMap (RatFunc ℂ) (LaurentSeries ℂ) (φ p) = complexSeries (p : ℤ⟦X⟧) := by
    change ((p.map ρ : RatFunc ℂ) : LaurentSeries ℂ) =
      ((PowerSeries.map ρ (p : ℤ⟦X⟧) : ℂ⟦X⟧) : LaurentSeries ℂ)
    rw [← RatFunc.coe_coe, polynomial_map_coe]
  let E := (Finsupp.equivFunOnFinite : (α →₀ ℕ) ≃ (α → ℕ)).symm
  let Q := ∑ i, MvPolynomial.monomial (E (e i)) (φ (P i))
  have hQ : Q = 0 := by
    apply algebraicIndependent_iff_injective_aeval.mp ht
    have hh := congrArg complexSeries hz
    simp only [map_sum, map_mul, map_prod, map_pow, map_zero] at hh
    simp only [Q, map_sum, MvPolynomial.aeval_monomial, Finsupp.prod_pow, hm, map_zero]
    simpa [E] using hh
  have hc := congrArg (MvPolynomial.coeff (E k)) hQ
  apply hφ
  rw [map_sum,map_zero]
  simp only [Q,MvPolynomial.coeff_sum,MvPolynomial.coeff_monomial,E.injective.eq_iff,
    MvPolynomial.coeff_zero] at hc
  refine Eq.trans (sum_congr rfl ?_) hc
  intro i _
  by_cases hi : e i = k <;> simp [hi]

/-- The original and expanded factors need not coincide. For a derivative
the expanded factor is the original seed, without differentiation. -/
def RelativeDigits (g f : ℤ⟦X⟧) (d : ℕ) : Prop :=
  ∀ᶠ p : ℕ in atTop, ∀ hp : p.Prime, ∃ A : Polynomial (ZMod p), A.natDegree ≤ p*d ∧
    PowerSeries.map (Int.castRingHom (ZMod p)) g = (A : PowerSeries (ZMod p)) *
      PowerSeries.expand p hp.ne_zero (PowerSeries.map (Int.castRingHom (ZMod p)) f)

theorem Digits.relative {f : ℤ⟦X⟧} (hf : Digits f) : RelativeDigits f f 1 := by
  simpa only [RelativeDigits,Digits,mul_one] using hf

theorem Digits.derivative_relative {f : ℤ⟦X⟧} (hf : Digits f) :
    RelativeDigits (PowerSeries.derivative ℤ f) f 1 := by
  filter_upwards [hf] with p h pp
  obtain ⟨A,hA,he⟩ := h pp
  have hd := congrArg (PowerSeries.derivative (ZMod p)) he
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, derivative_expand_zero pp,
    PowerSeries.derivative_coe, mul_zero, zero_add, mul_comm] at hd
  refine ⟨A.derivative,?_,(derivative_base_change _ _).trans hd⟩
  rw [mul_one]
  exact (natDegree_derivative_le A).trans ((Nat.sub_le _ _).trans hA)

theorem RelativeDigits.mul {g f g' f' : ℤ⟦X⟧} {m n : ℕ}
    (hu : RelativeDigits g f m) (hv : RelativeDigits g' f' n) :
    RelativeDigits (g*g') (f*f') (m+n) := by
  filter_upwards [hu,hv] with p hp hq pp
  obtain ⟨A,hA,ha⟩ := hp pp
  obtain ⟨B,hB,hb⟩ := hq pp
  refine ⟨A*B, natDegree_mul_le.trans ((Nat.add_le_add hA hB).trans_eq
    (Nat.mul_add ..).symm), ?_⟩
  rw [map_mul,Polynomial.coe_mul,map_mul,map_mul]
  exact (congrArg₂ (· * ·) ha hb).trans (mul_mul_mul_comm ..)

theorem RelativeDigits.pow {g f : ℤ⟦X⟧} (h : RelativeDigits g f 1) (n : ℕ) :
    RelativeDigits (g^n) (f^n) n := by
  filter_upwards [h] with p hp pp
  let : Fact p.Prime := ⟨pp⟩
  obtain ⟨A,ha,he⟩ := hp pp
  rw [mul_one] at ha
  refine ⟨A^n,by rw [natDegree_pow, Nat.mul_comm p]; exact Nat.mul_le_mul_left _ ha,?_⟩
  rw [map_pow, Polynomial.coe_pow, map_pow,map_pow]
  exact (congrArg (· ^ n) he).trans (mul_pow ..)

theorem relative_product {g f : α → ℤ⟦X⟧} (hd : ∀ i, RelativeDigits (g i) (f i) 1)
    (a : α → ℕ) : RelativeDigits (∏ i, g i ^ a i) (∏ i, f i ^ a i) (∑ i, a i) := by
  classical
  induction (univ : Finset α) using Finset.induction_on with
  | empty =>
    simp only [prod_empty,sum_empty]
    filter_upwards with p pp
    exact ⟨1,by simp,by simp⟩
  | @insert i s hi ih =>
    rw [prod_insert hi,prod_insert hi,sum_insert hi]
    exact ((hd i).pow _).mul ih

end
end BinomialPowerSums.LucasRelations

/-! # A relative independence criterion over Lucas families

If the base seeds are independent, a finite list of series with the same
expanded factors as selected seeds can be adjoined as soon as their
ratios to those seeds are independent. The proof separates a polynomial
relation by its multidegree in the base seeds. Inside each group the
remaining monomials come from the ratios alone.
-/

namespace BinomialPowerSums.LucasRelations
open Finset Filter
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section

theorem RelativeDigits.polynomial_mul {g f : ℤ⟦X⟧} {d : ℕ} (hd : RelativeDigits g f d)
    (P : Polynomial ℤ) : RelativeDigits ((P : ℤ⟦X⟧) * g) f (d+1) := by
  filter_upwards [hd,eventually_ge_atTop P.natDegree] with p hp hP pp
  obtain ⟨A,hA,ha⟩ := hp pp
  let ρ := Int.castRingHom (ZMod p)
  refine ⟨P.map ρ * A,?_,?_⟩
  · rw [Nat.mul_succ,add_comm]
    exact Polynomial.natDegree_mul_le.trans
      (Nat.add_le_add (Polynomial.natDegree_map_le.trans hP) hA)
  · rw [map_mul,ha,Polynomial.coe_mul,Polynomial.polynomial_map_coe,mul_assoc]

private theorem split_relative {ι κ : Type} [Fintype ι] [DecidableEq κ] {u : κ → ℤ⟦X⟧}
    (ht : IndependentCoefficients u) (h0 : ∀ k, PowerSeries.constantCoeff (u k) = 1)
    (F : ι → ℤ⟦X⟧) (e : ι → κ) (d : ι → ℕ)
    (hd : ∀ i, RelativeDigits (F i) (u (e i)) (d i))
    (hz : ∑ i, F i = 0) (k : κ) : ∑ i, (if e i = k then F i else 0) = 0 := by
  let D := univ.sup d
  apply split_by_index ht h0 F e (Nat.succ_pos D) _ hz k
  have hm := (Filter.eventually_all (ι := ι)).mpr (fun i ↦ hd i)
  filter_upwards [hm] with p hp pp
  choose Q hQ he using fun i ↦ hp i pp
  refine ⟨Q,?_,fun i ↦ (he i).symm⟩
  intro i
  exact lt_of_le_of_lt (hQ i) (Nat.mul_lt_mul_of_pos_left
    (Nat.lt_succ_of_le (le_sup (f := d) (mem_univ i))) pp.pos)

variable {α β : Type} [Fintype α] [Fintype β]

private def weight [DecidableEq β] (s : α → β) (a : α ⊕ β → ℕ) (b : β) :=
  (∑ i, if s i = b then a (.inl i) else 0) + a (.inr b)

private theorem monomial_weight [DecidableEq β] (s : α → β) (f : β → ℤ⟦X⟧)
    (a : α ⊕ β → ℕ) :
    ∏ i, (Sum.elim (fun j ↦ f (s j)) f i) ^ a i = ∏ b, f b ^ weight s a b := by
  rw [Fintype.prod_sum_type]
  simp only [Sum.elim_inl,Sum.elim_inr,weight,pow_add,Finset.prod_mul_distrib]
  congr 1
  simp_rw [← Finset.prod_pow_eq_pow_sum]
  rw [Finset.prod_comm]
  apply prod_congr rfl
  intro i _
  rw [prod_eq_single_of_mem (s i) (mem_univ _)]
  · rw [if_pos rfl]
  · intro b _ hb
    rw [if_neg (Ne.symm hb),pow_zero]

private theorem monomial_divide [DecidableEq β] (s : α → β) (f : β → ℤ⟦X⟧)
    (g : α → ℤ⟦X⟧) (a : α ⊕ β → ℕ) :
    ∏ i, (Sum.elim (fun j ↦ f (s j) * g j) f i) ^ a i =
      (∏ b, f b ^ weight s a b) * ∏ j, g j ^ a (.inl j) := by
  rw [← monomial_weight, Fintype.prod_sum_type,Fintype.prod_sum_type]
  simp only [Sum.elim_inl,Sum.elim_inr,mul_pow,Finset.prod_mul_distrib]
  ring

omit [Fintype β] in
private theorem weight_injective [DecidableEq β] {s : α → β} {a b : α ⊕ β → ℕ}
    (hw : weight s a = weight s b) (he : (fun i ↦ a (.inl i)) = fun i ↦ b (.inl i)) : a = b := by
  funext i
  rcases i with i | i
  · exact congrFun he i
  · have h := congrFun hw i
    simp only [weight, show ∀ j, a (.inl j) = b (.inl j) from fun j ↦ congrFun he j] at h
    exact Nat.add_left_cancel h

omit [Fintype α] [Fintype β] in
private theorem mixed_digits (s : α → β) (f : β → ℤ⟦X⟧) (g : α → ℤ⟦X⟧)
    (hd : ∀ b, Digits (f b))
    (hg : ∀ a, RelativeDigits (f (s a) * g a) (f (s a)) 1) (i : α ⊕ β) :
    RelativeDigits (Sum.elim (fun a ↦ f (s a) * g a) f i)
      (Sum.elim (fun a ↦ f (s a)) f i) 1 := by
  rcases i with i | i
  · exact hg i
  · exact (hd i).relative

private theorem monomial_relative [DecidableEq β] (s : α → β)
    (f : β → ℤ⟦X⟧) (g : α → ℤ⟦X⟧) (hd : ∀ b, Digits (f b))
    (hg : ∀ a, RelativeDigits (f (s a) * g a) (f (s a)) 1)
    (e : α ⊕ β → ℕ) (P : Polynomial ℤ) :
    RelativeDigits ((P : ℤ⟦X⟧) * ∏ j, (Sum.elim (fun a ↦ f (s a) * g a) f j) ^ e j)
      (∏ b, f b ^ weight s e b) ((∑ j, e j) + 1) := by
  have hr := (relative_product (mixed_digits s f g hd hg) e).polynomial_mul P
  rw [monomial_weight] at hr
  exact hr

private theorem prod_constant (f : β → ℤ⟦X⟧) (h0 : ∀ b, PowerSeries.constantCoeff (f b) = 1)
    (k : β → ℕ) : PowerSeries.constantCoeff (∏ i, f i ^ k i) = 1 := by
  simp [h0]

set_option maxHeartbeats 600000 in
private theorem split_monomials [DecidableEq β] [DecidableEq (β → ℕ)] {ι : Type}
    [Fintype ι] (s : α → β) (f : β → ℤ⟦X⟧) (g : α → ℤ⟦X⟧)
    (h0 : ∀ b, PowerSeries.constantCoeff (f b) = 1)
    (hd : ∀ b, Digits (f b))
    (hf : AlgebraicIndependent (RatFunc ℂ) (fun b ↦ complexSeries (f b)))
    (hg : ∀ a, RelativeDigits (f (s a) * g a) (f (s a)) 1)
    (e : ι → α ⊕ β → ℕ) (P : ι → Polynomial ℤ)
    (hz : ∑ i, (P i : ℤ⟦X⟧) * ∏ j,
      (Sum.elim (fun a ↦ f (s a) * g a) f j) ^ e i j = 0) (k : β → ℕ) :
    ∑ i, (if weight s (e i) = k then (P i : ℤ⟦X⟧) *
      ∏ j, (Sum.elim (fun a ↦ f (s a) * g a) f j) ^ e i j else 0) = 0 := by
  exact split_relative (u := fun k : β → ℕ ↦ ∏ b, f b ^ k b)
    (group_monomials hf) (prod_constant f h0)
    (fun i ↦ (P i : ℤ⟦X⟧) * ∏ j, (Sum.elim (fun a ↦ f (s a) * g a) f j) ^ e i j)
    (fun i ↦ weight s (e i)) (fun i ↦ (∑ j, e i j) + 1)
    (fun i ↦ monomial_relative s f g hd hg (e i) (P i)) hz k

/-- Finite simultaneous adjunction of series whose ratios to their
corresponding seeds are algebraically independent. -/
theorem joint_of_ratios (s : α → β) (f : β → ℤ⟦X⟧) (g : α → ℤ⟦X⟧)
    (h0 : ∀ b, PowerSeries.constantCoeff (f b) = 1)
    (hd : ∀ b, Digits (f b))
    (hf : AlgebraicIndependent (RatFunc ℂ) (fun b ↦ complexSeries (f b)))
    (hg : ∀ a, RelativeDigits (f (s a) * g a) (f (s a)) 1)
    (ht : AlgebraicIndependent (RatFunc ℂ) (fun a ↦ complexSeries (g a))) :
    AlgebraicIndependent (RatFunc ℂ)
      (fun i ↦ complexSeries (Sum.elim (fun a ↦ f (s a) * g a) f i)) := by
  classical
  by_contra hn
  obtain ⟨d,e,hi,P,⟨j,hj⟩,hz⟩ := descend_family _ hn
  let E (i) := weight s (e i)
  let R (i) (a : α) := e i (.inl a)
  let k := E j
  let Q (i) := if E i = k then P i else 0
  have hQ : ∑ i, (Q i : ℤ⟦X⟧) * ∏ a, g a ^ R i a = 0 := by
    have hnz (b) : f b ≠ 0 := by
      intro h
      have hx := h0 b
      simp [h] at hx
    apply mul_left_cancel₀ (show (∏ b, f b ^ k b) ≠ 0 from
      Finset.prod_ne_zero_iff.mpr (fun b _ ↦ pow_ne_zero _ (hnz b)))
    rw [mul_zero,mul_sum]
    refine Eq.trans (sum_congr rfl ?_) (split_monomials s f g h0 hd hf hg e P hz k)
    intro i _
    by_cases he : E i = k
    · rw [show Q i = P i from if_pos he, if_pos he, monomial_divide, show weight s (e i) = k from he]
      exact mul_left_comm _ _ _
    · rw [show Q i = 0 from if_neg he, if_neg he, Polynomial.coe_zero, zero_mul,mul_zero]
  have he := group_monomials ht R Q hQ (R j)
  rw [sum_eq_single_of_mem j (mem_univ j)] at he
  · exact hj (by simpa [Q,k] using he)
  · intro i _ hne
    by_cases hr : R i = R j
    · have hw : E i ≠ k := fun h ↦ hne (hi (weight_injective (s := s) h hr))
      simp [Q,hw]
    · simp [hr]

end
end BinomialPowerSums.LucasRelations
