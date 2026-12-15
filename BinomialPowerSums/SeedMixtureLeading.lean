import BinomialPowerSums.ParabolicPolynomial

/-!
# Algebraic dependence forces an algebraic leading ratio

For two polynomial curves of degree at most d, the coefficient of
degree d·N in a relation of total degree N is the top homogeneous part
evaluated on the leading coefficients. In the chart where the first
coefficient is nonzero, this gives a nonzero univariate equation.
-/

namespace BinomialPowerSums.SeedMixture

open Polynomial ParabolicPolynomial
noncomputable section

variable {K E : Type*} [Field K] [Field E] [Algebra K E]

private def weight (e : Fin 2 →₀ ℕ) : ℕ := e 0 + e 1

private def initial (P : MvPolynomial (Fin 2) K) : K[X] :=
  ∑ e ∈ P.support with weight e = P.support.sup weight,
    Polynomial.monomial (e 1) (MvPolynomial.coeff e P)

private theorem initial_ne_zero {P : MvPolynomial (Fin 2) K} (hP : P ≠ 0) :
    initial P ≠ 0 := by
  classical
  obtain ⟨d,hd,hmax⟩ := Finset.exists_mem_eq_sup P.support
    (show P.support.Nonempty by simpa using hP) weight
  have hc : (initial P).coeff (d 1) = MvPolynomial.coeff d P := by
    rw [initial,finsetSum_coeff,Finset.sum_eq_single d]
    · simp
    · intro e he hed
      have h : e 1 ≠ d 1 := by
        intro hs
        have hwt := (Finset.mem_filter.mp he).2.trans hmax
        unfold weight at hwt
        apply hed
        ext i
        fin_cases i
        · exact (show e 0 = d 0 by omega)
        · exact hs
      simp [coeff_monomial,h]
    · exact fun h => False.elim (h (Finset.mem_filter.mpr ⟨hd,hmax.symm⟩))
  intro h
  exact MvPolynomial.mem_support_iff.mp hd (by rw [← hc,h,coeff_zero])

private theorem leading_terms (p q : E[X]) {d : ℕ} (hd : 0 < d) (a r : E)
    (hp : Leading p d a) (hq : Leading q d (a*r)) (P : MvPolynomial (Fin 2) K) :
    (MvPolynomial.aeval ![p,q] P).coeff (P.support.sup weight * d) =
      a^(P.support.sup weight) * aeval r (initial P) := by
  classical
  rw [congrArg (MvPolynomial.aeval ![p,q]) (MvPolynomial.as_sum P)]
  unfold initial
  rw [map_sum,finsetSum_coeff,map_sum,Finset.mul_sum,Finset.sum_filter]
  refine Finset.sum_congr rfl fun e he => ?_
  have hm := (hp.pow (e 0)).mul (hq.pow (e 1))
  rw [← Nat.add_mul] at hm
  rw [MvPolynomial.aeval_monomial,Polynomial.algebraMap_apply,coeff_C_mul,
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _),Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one]
  by_cases hw : weight e = P.support.sup weight
  · rw [if_pos hw,← hw,weight,hm.2,aeval_monomial,pow_add,mul_pow]
    ring
  · rw [if_neg hw,coeff_eq_zero_of_natDegree_lt,mul_zero]
    exact hm.1.trans_lt (Nat.mul_lt_mul_of_pos_right
      (lt_of_le_of_ne (Finset.le_sup (f := weight) he) hw) hd)

/-- No assumption on the characteristic, nor any nonvanishing
assumption on the second leading coefficient, is needed. -/
theorem leading_ratio (p q : Polynomial E) (hp : 0 < p.natDegree)
    (hq : q.natDegree ≤ p.natDegree) (h : ¬ AlgebraicIndependent K ![p,q]) :
    IsAlgebraic K (q.coeff p.natDegree / p.coeff p.natDegree) := by
  rw [algebraicIndependent_iff] at h
  push Not at h
  obtain ⟨P,hz,hP⟩ := h
  have ha : p.coeff p.natDegree ≠ 0 := by
    rw [coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hp)
  have hh := leading_terms p q hp (p.coeff p.natDegree)
    (q.coeff p.natDegree / p.coeff p.natDegree) ⟨le_rfl,rfl⟩
    ⟨hq,(mul_div_cancel₀ _ ha).symm⟩ P
  rw [hz,coeff_zero] at hh
  exact ⟨initial P,initial_ne_zero hP,(mul_eq_zero.mp hh.symm).resolve_left (pow_ne_zero _ ha)⟩

end
end BinomialPowerSums.SeedMixture
