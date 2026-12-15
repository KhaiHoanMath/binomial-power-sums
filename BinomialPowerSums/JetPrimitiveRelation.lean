import BinomialPowerSums.JetOrbitTangent

/-!
# A relation among primitives gives a constant linear relation

We use the coefficient proof of the Kolchin–Ostrowski criterion. Normalize
a relation with minimal total degree and then as few terms of that degree
as possible. Its derivative must vanish identically. Reading the next
degree down gives a primitive in the coefficient field.
-/

namespace BinomialPowerSums.JetPrimitive

open MvPolynomial Finset
open scoped Differential
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {A E ι : Type} [Field A] [Field E] [Algebra A E]
  [Differential A] [Differential E] [DifferentialAlgebra A E] [Fintype ι]

private theorem chain (x : ι → E)
    (P : MvPolynomial ι A) :
    ∃ Q : MvPolynomial ι A, (aeval x P)′ = aeval x Q + ∑ i, aeval x (pderiv i P) * (x i)′ ∧
      ∀ m, coeff m Q = (coeff m P)′ := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a =>
    refine ⟨C a′,by simp [deriv_algebraMap],?_⟩
    intro m
    simp only [coeff_C]
    split <;> simp
  | add p q hp hq =>
    obtain ⟨P,hP,eP⟩ := hp
    obtain ⟨Q,hQ,eQ⟩ := hq
    refine ⟨P+Q,?_,fun m => by rw [coeff_add,eP,eQ,coeff_add,map_add]⟩
    simp only [map_add,add_mul,sum_add_distrib,hP,hQ]
    abel
  | mul_X p j hp =>
    obtain ⟨P,hP,eP⟩ := hp
    refine ⟨P*X j,?_,?_⟩
    · have e : (∑ i, aeval x (pderiv i (X j : MvPolynomial ι A)) * (x i)′) = (x j)′ := by
        rw [sum_eq_single_of_mem j (mem_univ j),pderiv_X_self,map_one,one_mul]
        intro i _ hi
        rw [pderiv_X_of_ne hi.symm,map_zero,zero_mul]
      rw [map_mul,aeval_X,Derivation.leibniz,smul_eq_mul,smul_eq_mul,hP,map_mul,aeval_X]
      simp only [pderiv_mul,map_add,map_mul,aeval_X,add_mul,sum_add_distrib]
      simp only [mul_right_comm _ (x j) ((x _)′),← sum_mul,mul_assoc (aeval x p),← mul_sum,e]
      ring
    · intro m
      rw [coeff_mul_X',coeff_mul_X']
      split <;> simp [eP]

private def size (m : ι →₀ ℕ) := (Finsupp.toMultiset m).card

omit [Fintype ι] in
private theorem size_succ (m : ι →₀ ℕ) (i : ι) :
    size (m + Finsupp.single i 1) = size m + 1 := by
  simp [size,Finsupp.toMultiset_add,Finsupp.toMultiset_single]

private theorem coeff_step {x : ι → E} {y : ι → A} (hy : ∀ i, (x i)′ = algebraMap A E (y i))
    (P : MvPolynomial ι A) :
    ∃ Q : MvPolynomial ι A, (aeval x P)′ = aeval x Q ∧
      ∀ m, coeff m Q = (coeff m P)′ +
        ∑ i, coeff (m + Finsupp.single i 1) P * ((m i : A) + 1) * y i := by
  obtain ⟨Q,hQ,eQ⟩ := chain x P
  refine ⟨Q + ∑ i, C (y i) * pderiv i P,?_,?_⟩
  · simp only [hQ,map_add,map_sum,map_mul,aeval_C,hy,mul_comm]
  · intro m
    simp only [coeff_add,eQ,coeff_sum,coeff_C_mul,coeff_pderiv]
    exact congrArg (_ + ·) (sum_congr rfl fun i _ => mul_comm _ _)


omit [Fintype ι] [Differential A] in
private theorem no_high {P : MvPolynomial ι A} {m : ι →₀ ℕ} (h : P.totalDegree < size m) :
    coeff m P = 0 := by
  by_contra he
  exact h.not_ge ((le_sup (f:=size) (mem_support_iff.mpr he)).trans_eq (totalDegree_eq P).symm)

omit [Fintype ι] [Differential A] in
private theorem bound {P : MvPolynomial ι A} {d : ℕ}
    (h : ∀ m, d < size m → coeff m P = 0) : P.totalDegree ≤ d := by
  rw [totalDegree_eq]
  exact Finset.sup_le fun m hm => le_of_not_gt fun hlt => mem_support_iff.mp hm (h m hlt)

private theorem flat {x : ι → E} {y : ι → A} (hy : ∀ i, (x i)′ = algebraMap A E (y i))
    (h : ¬ AlgebraicIndependent A x) :
    ∃ (P : MvPolynomial ι A) (m : ι →₀ ℕ), 0 < size m ∧ P.totalDegree ≤ size m ∧
      coeff m P = 1 ∧ ∀ t, (coeff t P)′ +
        ∑ i, coeff (t + Finsupp.single i 1) P * ((t i : A) + 1) * y i = 0 := by
  classical
  rw [algebraicIndependent_iff] at h
  push Not at h
  let R (P : MvPolynomial ι A) := aeval x P = 0 ∧ P ≠ 0
  have he : ∃ n, ∃ P, R P ∧ P.totalDegree ≤ n := by
    obtain ⟨P,hp⟩ := h
    exact ⟨_,P,hp,le_rfl⟩
  let d := Nat.find he
  let top (P : MvPolynomial ι A) := P.support.filter (fun m => size m = d)
  have ht : ∃ k, ∃ P, R P ∧ P.totalDegree ≤ d ∧ (top P).card = k := by
    obtain ⟨P,hp,hd⟩ := Nat.find_spec he
    exact ⟨_,P,hp,hd,rfl⟩
  obtain ⟨P,⟨hp,hne⟩,hd,hmin⟩ := Nat.find_spec ht
  have hd' : P.totalDegree = d := hd.antisymm (Nat.find_min' he ⟨P,⟨hp,hne⟩,le_rfl⟩)
  have hpos : 0 < d := by
    by_contra! h0
    rw [totalDegree_eq_zero_iff_eq_C.mp (hd'.trans (Nat.eq_zero_of_le_zero h0)),aeval_C] at hp
    apply hne
    rw [totalDegree_eq_zero_iff_eq_C.mp (hd'.trans (Nat.eq_zero_of_le_zero h0)),
      (map_eq_zero_iff _ (algebraMap A E).injective).mp hp,map_zero]
  obtain ⟨m,hm,hm'⟩ := exists_mem_eq_sup _ (support_nonempty.mpr hne) size
  have hmd : size m = d := hm'.symm.trans ((totalDegree_eq P).symm.trans hd')
  let U := C (coeff m P)⁻¹ * P
  have hm1 : coeff m U = 1 := by unfold U; rw [coeff_C_mul,inv_mul_cancel₀
    (mem_support_iff.mp hm)]
  have hu : U.totalDegree ≤ d := by
    apply bound
    intro t hlt
    simp only [U,coeff_C_mul,no_high (hd'.trans_lt hlt),mul_zero]
  obtain ⟨Q,hQ,eQ⟩ := coeff_step hy U
  have hq : aeval x Q = 0 := by rw [← hQ]; simp [U,hp]
  have htop (t) (hs : d ≤ size t) : coeff t Q = (coeff t U)′ := by
    rw [eQ]
    have hz (i : ι) : coeff (t + Finsupp.single i 1) U = 0 :=
      no_high (hu.trans_lt (by rw [size_succ]; omega))
    simp only [hz,zero_mul,sum_const_zero,add_zero]
  have hb : Q.totalDegree ≤ d := by
    apply bound
    intro t hlt
    rw [htop t hlt.le,no_high (hu.trans_lt hlt),map_zero]
  have hzero : Q = 0 := by
    by_contra hn
    have hlt : top Q ⊂ top P := by
      refine ⟨?_,?_⟩
      · intro t ht'
        obtain ⟨htq,htd⟩ := mem_filter.mp ht'
        refine mem_filter.mpr ⟨mem_support_iff.mpr ?_,htd⟩
        intro h0
        apply mem_support_iff.mp htq
        rw [htop t htd.ge]
        simp [U,coeff_C_mul,h0]
      · intro hle
        apply mem_support_iff.mp (mem_filter.mp (hle (mem_filter.mpr ⟨hm,hmd⟩))).1
        simp [htop m hmd.ge,hm1]
    exact (card_lt_card hlt).not_ge (hmin.trans_le (Nat.find_min' ht ⟨Q,⟨hq,hn⟩,hb,rfl⟩))
  refine ⟨U,m,hmd.symm ▸ hpos,hu.trans_eq hmd.symm,hm1,fun t => ?_⟩
  rw [← eQ,hzero,coeff_zero]

/-- Independence of primitives with no nontrivial constant combination
in the base. It suffices to know that the ambient constants belong to
the base field. -/
theorem independent [CharZero A] [Algebra ℂ E] {x : ι → E}
    (hc : ∀ a : E, a′ = 0 ↔ ∃ c : ℂ, a = algebraMap ℂ E c)
    (ha : ∀ a : E, a′ = 0 → ∃ b : A, a = algebraMap A E b)
    (hy : ∀ i, ∃ y : A, (x i)′ = algebraMap A E y)
    (hi : ∀ c : ι → ℂ, (∃ b : A, ∑ i, c i • x i = algebraMap A E b) → c = 0) :
    AlgebraicIndependent A x := by
  classical
  choose y hy using hy
  by_contra h
  obtain ⟨P,m,hpos,hd,hm,hq⟩ := flat hy h
  obtain ⟨j,hj⟩ := Function.ne_iff.mp (show (fun i => m i) ≠ (fun _ => 0) from by
    intro he
    rw [show m = 0 from Finsupp.ext (congrFun he)] at hpos
    simp [size] at hpos)
  let t := m - Finsupp.single j 1
  have ht : t + Finsupp.single j 1 = m := Finsupp.sub_add_single_one_cancel hj
  have hsize : size t + 1 = size m := (size_succ t j).symm.trans (congrArg size ht)
  let a (i : ι) := coeff (t + Finsupp.single i 1) P * ((t i : A) + 1)
  have hz (i : ι) : (a i)′ = 0 := by
    have hv (k : ι) : coeff (t + Finsupp.single i 1 + Finsupp.single k 1) P = 0 :=
      no_high (hd.trans_lt (by rw [size_succ,size_succ,hsize]; omega))
    have hb := hq (t + Finsupp.single i 1)
    simp only [hv,zero_mul,sum_const_zero,add_zero] at hb
    simp [a,Derivation.leibniz,hb]
  choose c he using fun i => (hc (algebraMap A E (a i))).mp
    (by rw [deriv_algebraMap,hz,map_zero])
  have hn : a j ≠ 0 := by
    dsimp [a]
    rw [ht,hm,one_mul]
    exact_mod_cast (Nat.succ_ne_zero (t j))
  have hconst : (algebraMap A E (coeff t P) + ∑ i, c i • x i)′ = 0 := by
    rw [map_add,deriv_algebraMap,map_sum]
    have hder (i : ι) : (c i • x i)′ = algebraMap A E (a i * y i) := by
      rw [Algebra.smul_def,← he,Derivation.leibniz,deriv_algebraMap,hz,map_zero,hy,
        smul_zero,add_zero,smul_eq_mul,map_mul _ (a i) (y i)]
    simp only [hder,← map_sum,← map_add]
    exact (congrArg (algebraMap A E) (hq t)).trans (map_zero _)
  obtain ⟨b,hb⟩ := ha _ hconst
  have hc0 := hi c ⟨b - coeff t P,by rw [map_sub,← hb,add_sub_cancel_left]⟩
  exact hn ((map_eq_zero_iff _ (algebraMap A E).injective).mp
    ((he j).trans (by rw [hc0,Pi.zero_apply,map_zero])))

end
end BinomialPowerSums.JetPrimitive
