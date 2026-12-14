import BinomialPowerSums.ParabolicPolynomial

/-! # Noncancellation along affine lines with independent slopes

A nonzero polynomial remains nonzero along a line whose distinguished
velocity is a nonzero coefficient-field element and whose other velocities
are algebraically independent. The highest total-degree part suffices;
the initial coordinates of the line are arbitrary.
-/

namespace BinomialPowerSums.AffineFlowPolynomial
noncomputable section
open scoped BigOperators
open ParabolicPolynomial
variable {ι R E : Type*}

/-- The ordinary total degree, with one distinguished coordinate. -/
def weight (d : Option ι →₀ ℕ) : ℕ := d none+d.some.sum (fun _ n=>n)

private theorem weight_tail_injective {d e : Option ι →₀ ℕ}
    (h : weight d=weight e) (ht : d.some=e.some) : d=e := by
  have hnone : d none=e none := by
    unfold weight at h
    rw [ht] at h
    omega
  ext i
  cases i with
  | none => exact hnone
  | some i => exact congrArg (fun f : ι→₀ℕ => f i) ht

section Top
variable [CommRing R] [NoZeroDivisors R]

/-- Highest weight among the occurring monomials. -/
def topDegree (P : MvPolynomial (Option ι) R) : ℕ := P.support.sup weight

/-- The top coefficient as a polynomial in the linear velocities. -/
def top (P : MvPolynomial (Option ι) R) (c : R) : MvPolynomial ι R :=
  ∑ d∈P.support with weight d=topDegree P,
    MvPolynomial.monomial d.some (MvPolynomial.coeff d P*c^(d none))

theorem top_ne_zero {P : MvPolynomial (Option ι) R} (hP : P≠0) {c : R} (hc : c≠0) :
    top P c≠0 := by
  classical
  have hs : P.support.Nonempty := by simpa using hP
  obtain ⟨d,hd,hmax⟩ := Finset.exists_mem_eq_sup P.support hs weight
  have hd' : d∈P.support.filter (fun e=>weight e=topDegree P) :=
    Finset.mem_filter.mpr ⟨hd,hmax.symm⟩
  have hcoeff : MvPolynomial.coeff d.some (top P c)=MvPolynomial.coeff d P*c^(d none) := by
    unfold top
    rw [MvPolynomial.coeff_sum]
    rw [Finset.sum_eq_single d]
    · simp
    · intro e he hed
      have het : e.some≠d.some := by
        intro ht
        apply hed
        exact weight_tail_injective ((Finset.mem_filter.mp he).2.trans hmax) ht
      simp [MvPolynomial.coeff_monomial,het]
    · exact fun h=>False.elim (h hd')
  intro hz
  have hn := mul_ne_zero (MvPolynomial.mem_support_iff.mp hd) (pow_ne_zero (d none) hc)
  exact hn (by rw [← hcoeff,hz]; simp)

end Top

section Evaluation
variable [CommRing R] [NoZeroDivisors R] [CommRing E] [NoZeroDivisors E] [Algebra R E]

omit [NoZeroDivisors R] [NoZeroDivisors E] in
private theorem monomial_leading (c : R) (b : ι→E) (v : Option ι→Polynomial E)
    (h₀ : Leading (v none) 1 (algebraMap R E c))
    (h₁ : ∀ i, Leading (v (some i)) 1 (b i)) (d : Option ι→₀ℕ) :
    Leading (d.prod (fun i n=>(v i)^n)) (weight d)
      ((algebraMap R E c)^(d none)*d.some.prod (fun i n=>(b i)^n)) := by
  classical
  let w : Option ι→ℕ := fun o=>o.elim 1 (fun _=>1)
  let a : Option ι→E := fun o=>o.elim (algebraMap R E c) b
  have h (i : Option ι) : Leading (v i) (w i) (a i) := by
    cases i with
    | none => exact h₀
    | some i => exact h₁ i
  have ht := Leading.prod d.support (fun i=>(v i)^(d i))
    (fun i=>d i*w i) (fun i=>(a i)^(d i)) (fun i _ => (h i).pow (d i))
  have hw : d.sum (fun i n=>n*w i)=weight d := by
    rw [Finsupp.sum_option_index]
    · simp [w,weight]
    · intro o; simp
    · intro o m n; exact Nat.add_mul m n (w o)
  have ha : d.prod (fun i n=>(a i)^n)=
      (algebraMap R E c)^(d none)*d.some.prod (fun i n=>(b i)^n) := by
    rw [Finsupp.prod_option_index]
    · rfl
    · intro o; simp
    · intro o m n; exact pow_add (a o) m n
  change Leading (d.prod (fun i n=>(v i)^n)) (d.sum (fun i n=>n*w i))
    (d.prod (fun i n=>(a i)^n)) at ht
  rwa [hw,ha] at ht

omit [NoZeroDivisors R] [NoZeroDivisors E] in
/-- The leading coefficient depends only on the prescribed leading coordinates. -/
theorem top_coefficient (P : MvPolynomial (Option ι) R) (c : R) (b : ι→E)
    (v : Option ι→Polynomial E) (h₀ : Leading (v none) 1 (algebraMap R E c))
    (h₁ : ∀ i, Leading (v (some i)) 1 (b i)) :
    (MvPolynomial.eval₂Hom (Polynomial.C.comp (algebraMap R E)) v P).coeff (topDegree P)=
      MvPolynomial.aeval b (top P c) := by
  classical
  rw [MvPolynomial.aeval_def]
  unfold top
  rw [MvPolynomial.eval₂_sum,Finset.sum_filter]
  rw [congrArg (MvPolynomial.eval₂Hom (Polynomial.C.comp (algebraMap R E)) v) (MvPolynomial.as_sum P)]
  simp only [map_sum,MvPolynomial.eval₂Hom_monomial,RingHom.comp_apply,
    Polynomial.finsetSum_coeff,Polynomial.coeff_C_mul,MvPolynomial.eval₂_monomial,map_mul,map_pow]
  apply Finset.sum_congr rfl
  intro d hd
  have hh := monomial_leading c b v h₀ h₁ d
  by_cases he : weight d=topDegree P
  · rw [if_pos he,← he,hh.2]
    ring
  · rw [if_neg he,Polynomial.coeff_eq_zero_of_natDegree_lt,mul_zero]
    exact hh.1.trans_lt (lt_of_le_of_ne (Finset.le_sup hd) he)

omit [NoZeroDivisors E] in
/-- Independent linear velocities force every nonzero relation polynomial to survive. -/
theorem eval_ne_zero (c : R) (hc : c≠0) (b : ι→E)
    (hb : AlgebraicIndependent R b) (v : Option ι→Polynomial E)
    (h₀ : Leading (v none) 1 (algebraMap R E c))
    (h₁ : ∀ i, Leading (v (some i)) 1 (b i))
    {P : MvPolynomial (Option ι) R} (hP : P≠0) :
    MvPolynomial.eval₂Hom (Polynomial.C.comp (algebraMap R E)) v P≠0 := by
  intro hz
  have hh := top_coefficient P c b v h₀ h₁
  rw [hz,Polynomial.coeff_zero] at hh
  exact top_ne_zero hP hc (hb (hh.symm.trans (map_zero _).symm))

end Evaluation
end
end BinomialPowerSums.AffineFlowPolynomial
