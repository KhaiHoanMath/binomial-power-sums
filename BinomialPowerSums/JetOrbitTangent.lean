import BinomialPowerSums.OrthogonalGalois
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Polynomial.Derivative

/-! # Tangents to rational families of conjugates -/

namespace BinomialPowerSums.JetOrbit

open Finset
noncomputable section
set_option maxHeartbeats 600000

variable {K E : Type} [Field K] [Field E] [Algebra K E]
variable {σ : Type} [Fintype σ]
section
open MvPolynomial
variable [CharZero K]

omit [Fintype σ] [CharZero K] in
private theorem lower_derivative {P : MvPolynomial σ K} (j : σ) (h : pderiv j P ≠ 0) :
    (pderiv j P).totalDegree < P.totalDegree := by
  classical
  rw [totalDegree_eq,totalDegree_eq]
  obtain ⟨m,hm,he⟩ := Finset.exists_mem_eq_sup _ (support_nonempty.mpr h)
    (fun m ↦ Multiset.card (Finsupp.toMultiset m))
  rw [he]
  have hh : m + Finsupp.single j 1 ∈ P.support := by
    rw [mem_support_iff,coeff_pderiv] at hm
    exact mem_support_iff.mpr (left_ne_zero_of_mul hm)
  have hl := le_sup (f:=fun m ↦ Multiset.card (Finsupp.toMultiset m)) hh
  simpa only [Finsupp.toMultiset_add,Finsupp.toMultiset_single,
    Multiset.card_add,one_smul,Multiset.card_singleton,Nat.succ_le_iff] using hl

omit [Fintype σ] in
private theorem constant_of_partials (P : MvPolynomial σ K)
    (h : ∀ j, pderiv j P = 0) : P = C (P.coeff 0) := by
  classical
  ext1 m
  rw [coeff_C]
  split_ifs with he
  · subst m; rfl
  obtain ⟨j,hj⟩ := Function.ne_iff.mp (show (fun i ↦ m i) ≠ (fun _ ↦ 0) from
    fun h' ↦ he (Finsupp.ext (congrFun h'.symm)))
  have hh := congrArg (coeff (m - Finsupp.single j 1)) (h j)
  rw [coeff_pderiv,coeff_zero,Finsupp.sub_add_single_one_cancel hj] at hh
  exact (mul_eq_zero.mp hh).resolve_right (by norm_cast)

omit [Fintype σ] in
theorem gradient {x : σ → E}
    (h : ∀ P : MvPolynomial σ K, aeval x P = 0 → ∀ i, aeval x (pderiv i P) = 0) :
    AlgebraicIndependent K x := by
  classical
  rw [algebraicIndependent_iff]
  suffices ∀ n (P : MvPolynomial σ K), P.totalDegree ≤ n → aeval x P = 0 → P = 0 from
    fun P => this _ P le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro P hP hp
    have hh (i : σ) : pderiv i P = 0 := by
      by_contra hn
      exact hn (ih _ (lt_of_lt_of_le (lower_derivative i hn) hP) _ le_rfl (h P hp i))
    rw [constant_of_partials P hh] at hp ⊢
    rw [aeval_C] at hp
    rw [(map_eq_zero_iff _ (algebraMap K E).injective).mp hp,map_zero]

end

section

open Polynomial
variable [Algebra ℂ E] {τ : ℂ → E ≃ₐ[K] E} {x y a b : E}

/-- A regular rational germ with prescribed derivative and all its
specializations expressed by field automorphisms. -/
def Velocity (τ : ℂ → E ≃ₐ[K] E) (x a : E) : Prop :=
  ∃ p q : Polynomial E, q.eval 0 ≠ 0 ∧ p.eval 0 = x * q.eval 0 ∧
    (derivative p).eval 0 = a * q.eval 0 + x * (derivative q).eval 0 ∧
    ∀ t : ℂ, p.eval (algebraMap ℂ E t) = τ t x * q.eval (algebraMap ℂ E t)

theorem constant (k : K) : Velocity τ (algebraMap K E k) 0 :=
  ⟨Polynomial.C (algebraMap K E k),1,by simp,by simp,by simp,fun t => by simp⟩

theorem Velocity.add (h : Velocity τ x a) (g : Velocity τ y b) :
    Velocity τ (x+y) (a+b) := by
  obtain ⟨p,q,hq,hx,ha,hp⟩ := h
  obtain ⟨r,s,hs,hy,hb,hr⟩ := g
  refine ⟨p*s+r*q,q*s,by rw [eval_mul]; exact mul_ne_zero hq hs,?_,?_,fun t => ?_⟩
  · simp only [eval_add,eval_mul,hx,hy]; ring
  · simp only [map_add,derivative_mul,eval_add,eval_mul,hx,hy,ha,hb]; ring
  · simp only [eval_add,eval_mul,hp,hr,map_add]; ring

theorem Velocity.mul (h : Velocity τ x a) (g : Velocity τ y b) :
    Velocity τ (x*y) (a*y+x*b) := by
  obtain ⟨p,q,hq,hx,ha,hp⟩ := h
  obtain ⟨r,s,hs,hy,hb,hr⟩ := g
  refine ⟨p*r,q*s,by rw [eval_mul]; exact mul_ne_zero hq hs,?_,?_,fun t => ?_⟩
  · simp only [eval_mul,hx,hy]; ring
  · simp only [derivative_mul,eval_add,eval_mul,hx,hy,ha,hb]; ring
  · simp only [eval_mul,hp,hr,map_mul]; ring

theorem Velocity.zero (h : Velocity τ 0 a) : a = 0 := by
  obtain ⟨p,q,hq,_,ha,hp⟩ := h
  have he : p = 0 := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Set.infinite_range_of_injective (algebraMap ℂ E).injective).mono
    rintro _ ⟨t,rfl⟩
    simp [hp]
  rw [he,map_zero,eval_zero,zero_mul,add_zero] at ha
  exact (mul_eq_zero.mp ha.symm).resolve_right hq

end

open MvPolynomial
variable [Algebra ℂ E] {τ : ℂ → E ≃ₐ[K] E} {x a : σ → E}

theorem annihilates (h : ∀ i, Velocity τ (x i) (a i))
    (P : MvPolynomial σ K) (hp : aeval x P = 0) :
    ∑ i, aeval x (pderiv i P) * a i = 0 := by
  classical
  have hc : Velocity τ (aeval x P) (∑ i, aeval x (pderiv i P) * a i) := by
    clear hp
    induction P using MvPolynomial.induction_on with
    | C q =>
      simp only [aeval_C,pderiv_C,map_zero,zero_mul,sum_const_zero]
      exact constant q
    | add P Q hP hQ =>
      simp only [map_add,add_mul,sum_add_distrib]
      exact hP.add hQ
    | mul_X P i hP =>
      have hd : ∑ j, aeval x (pderiv j (X i : MvPolynomial σ K)) * a j = a i := by
        rw [sum_eq_single_of_mem i (mem_univ i),pderiv_X_self,map_one,one_mul]
        intro j _ hj
        rw [pderiv_X_of_ne hj.symm,map_zero,zero_mul]
      simp only [pderiv_mul,map_add,map_mul,aeval_X,add_mul,sum_add_distrib]
      convert hP.mul (h i) using 1
      rw [← hd,Finset.mul_sum,Finset.sum_mul]
      congr 1 <;> apply sum_congr rfl <;> intro j _ <;> ring
  rw [hp] at hc
  exact hc.zero


end
end BinomialPowerSums.JetOrbit
