import BinomialPowerSums.OrdinaryCompleteRows

/-!
# A rank test using three different kinds of directions

A relation between normalized ordinary rows is homogeneous by prime
weight after splitting it into components. Its evaluated gradient
annihilates the weight vector, all separate digit directions, and any
available first-block velocity. If these tests have trivial common
kernel, repeated polynomial differentiation gives independence.
-/

namespace BinomialPowerSums.Coincident.DigitTangent

open Finset MvPolynomial WeightedPrimeBlocks
open scoped PowerSeries
noncomputable section

variable {σ : Type*} [Fintype σ] {x : σ → ℚ⟦X⟧}

omit [Fintype σ] in
theorem gradient_test (h0 : ∀ i, PowerSeries.constantCoeff (x i) = 0)
    (hg : ∀ P : MvPolynomial σ ℚ, aeval x P = 0 → ∀ i, aeval x (pderiv i P) = 0) :
    AlgebraicIndependent ℚ x := by
  classical
  have hz (m : σ →₀ ℕ) (P : MvPolynomial σ ℚ) (hp : aeval x P = 0) : coeff m P = 0 := by
    induction m using Finsupp.induction generalizing P with
    | zero =>
      have he : (PowerSeries.constantCoeff (R:=ℚ)).comp (aeval x).toRingHom =
          (constantCoeff : MvPolynomial σ ℚ →+* ℚ) := by
        apply ringHom_ext
        · intro a
          simp only [RingHom.comp_apply,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,
            aeval_C,constantCoeff_C]
          exact PowerSeries.constantCoeff_C _
        · intro i
          simp [h0]
      rw [← constantCoeff_eq,← he,RingHom.comp_apply]
      change PowerSeries.constantCoeff (aeval x P) = 0
      rw [hp,map_zero]
    | @single_add i a m _ ha0 ih =>
      clear ha0
      induction a generalizing P with
      | zero => simpa using ih P hp
      | succ a ha =>
        have ht := ha _ (hg P hp i)
        rw [coeff_pderiv] at ht
        rw [Finsupp.single_add,add_right_comm]
        exact (mul_eq_zero.mp ht).resolve_right (by positivity)
  rw [algebraicIndependent_iff]
  intro P hp
  ext1 m
  rw [hz m P hp,coeff_zero]

theorem prime_gradient {a : σ → ℚ⟦X⟧} {k : ℕ} (hk : 0 < k)
    (h : ∀ i, First k (x i) (a i)) (P : MvPolynomial σ ℚ) (hp : aeval x P = 0) :
    ∑ i, aeval x (pderiv i P) * a i = 0 := by
  classical
  have hc : First k (aeval x P) (∑ i, aeval x (pderiv i P) * a i) := by
    clear hp
    induction P using MvPolynomial.induction_on with
    | C q =>
      simp only [aeval_C,pderiv_C,map_zero,zero_mul,sum_const_zero]
      exact First.rational_constant hk q
    | add P Q hP hQ =>
      simp only [map_add,add_mul,sum_add_distrib]
      exact hP.add hQ
    | mul_X P i hP =>
      have hd : ∑ j, aeval x (pderiv j (X i : MvPolynomial σ ℚ)) * a j = a i := by
        rw [sum_eq_single_of_mem i (mem_univ i),pderiv_X_self,map_one,one_mul]
        intro j _ hj
        rw [pderiv_X_of_ne hj.symm,map_zero,zero_mul]
      simp only [pderiv_mul,map_add,map_mul,aeval_X,add_mul,sum_add_distrib]
      convert hP.mul (h i) using 1
      rw [← hd,Finset.mul_sum,Finset.sum_mul]
      congr 1 <;> apply sum_congr rfl <;> intro j _ <;> ring
  rw [hp] at hc
  exact hc.zero

variable {ι : Type*} [Fintype ι] {e : ι → ℕ} {w : σ → ℕ} {t : σ → ι → ℚ⟦X⟧}

omit [Fintype ι] in
private theorem monomial_weight (m : σ →₀ ℕ) (q : ℚ) (w : σ → ℕ) :
    ∑ i, aeval x (pderiv i (monomial m q)) * ((w i : ℚ⟦X⟧) * x i) =
      (Finsupp.weight w m : ℚ⟦X⟧) * aeval x (monomial m q) := by
  have h : (∑ i, w i • (X i * pderiv i (monomial m q))) =
      Finsupp.weight w m • monomial m q := by
    simp_rw [X_mul_pderiv_monomial,smul_smul,← sum_smul]
    congr 1
    rw [Finsupp.weight_apply,Finsupp.sum_fintype _ _ (by simp)]
    simp only [smul_eq_mul,mul_comm]
  have hh := congrArg (aeval x) h
  simp only [map_sum,map_natCast,map_mul,aeval_X,nsmul_eq_mul] at hh
  rw [← hh]
  apply sum_congr rfl
  intro i _
  ring

theorem weight_gradient (h : ∀ i, Law e (w i) (x i) (t i))
    (P : MvPolynomial σ ℚ) (hp : aeval x P = 0) :
    ∑ i, aeval x (pderiv i P) * ((w i : ℚ⟦X⟧) * x i) = 0 := by
  classical
  let M (m : P.support) := monomial m.val (P.coeff m.val)
  have hm : ∑ m, M m = P := by
    rw [← attach_eq_univ]
    exact (sum_attach P.support (fun m ↦ monomial m (P.coeff m))).trans P.as_sum.symm
  let d := fun m : P.support ↦ Finsupp.weight w m.val
  have hz := weight_zero d (fun m ↦ aeval x (M m)) (fun m ↦ direction x t (M m))
    (fun m ↦ monomial_law h _ _) (by rw [← map_sum,hm,hp])
  have hd : ∑ m, (d m : ℚ⟦X⟧) * aeval x (M m) = 0 := by
    have he : ∑ k ∈ univ.image d, (k : ℚ⟦X⟧) *
        ∑ m, (if d m=k then aeval x (M m) else 0) = 0 :=
      sum_eq_zero fun k _ ↦ by rw [hz,mul_zero]
    simp only [Finset.mul_sum,mul_ite,mul_zero] at he
    rw [sum_comm] at he
    simpa using he
  conv_lhs => rw [← hm]
  simp only [map_sum,Finset.sum_mul]
  rw [sum_comm]
  exact (sum_congr rfl (fun m _ ↦ monomial_weight m.val _ w)).trans hd

end
end BinomialPowerSums.Coincident.DigitTangent
