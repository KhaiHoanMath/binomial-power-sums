import BinomialPowerSums.CertificateOperator
import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree

/-! # Behavior at infinity of rational binomial certificates

The variables are independent: `row` generates ℚ(n), whereas the outer
rational function field has the summation index as its variable. Comparing
the top two polynomial coefficients proves injectivity and the exact
degree change under the binomial first difference.
-/

namespace BinomialPowerSums.RationalCertificate
open Polynomial Finset
noncomputable section

open scoped Classical

private theorem next_taylor (P : K[X]) :
    (taylor 1 P).nextCoeff = P.nextCoeff + (P.natDegree:K)*P.leadingCoeff := by
  by_cases h : P.natDegree=0
  · simp [nextCoeff,natDegree_taylor,h]
  · obtain ⟨a,ha⟩ := Nat.exists_eq_succ_of_ne_zero h
    rw [nextCoeff_of_natDegree_pos (by rw [natDegree_taylor,ha]; omega),
      nextCoeff_of_natDegree_pos (by omega),natDegree_taylor,ha,Nat.succ_sub_one,
      taylor_coeff,eval_eq_sum_range' (n:=2) (by have := natDegree_hasseDeriv_le P a; omega)]
    simp [sum_range_succ,hasseDeriv_coeff,add_comm 1 a,Nat.choose_succ_self_right]
    exact Or.inl (by rw [← Nat.succ_eq_add_one,← ha,coeff_natDegree])

private theorem row_ne_rational (a : ℚ) : row ≠ RatFunc.C a := by
  intro h
  have he := congrArg RatFunc.intDegree h
  change (RatFunc.X:K).intDegree = (RatFunc.C a).intDegree at he
  rw [RatFunc.intDegree_X,RatFunc.intDegree_C] at he
  omega

private theorem second_difference {r : ℕ} (hr : 0<r) (A B : K[X]) :
    -(r:K)*row+(A.natDegree:K) ≠ (r:K)+(B.natDegree:K) := by
  intro hh
  have hrK : (r:K) ≠ 0 := by exact_mod_cast hr.ne'
  apply row_ne_rational ((A.natDegree-B.natDegree-r:ℚ)/r)
  simp only [map_div₀,map_sub,map_natCast]
  apply (eq_div_iff hrK).mpr
  linear_combination -hh

private theorem monic_diff_degree {r : ℕ} (hr : 0<r) (η : K) (A B : K[X])
    (hA : A.Monic) (hB : B.Monic) :
    let L := (X-C row)^r * (taylor 1 A) * B
    let R := (X+1)^r * A * (taylor 1 B)
    let H := C η * L - R
    H ≠ 0 ∧ H.natDegree + (if η=1 then 1 else 0) = r+A.natDegree+B.natDegree := by
  classical
  let L := (X-C row)^r * (taylor 1 A) * B
  let R := (X+1)^r * A * (taylor 1 B)
  let N := r+A.natDegree+B.natDegree
  have hAs : (taylor 1 A).Monic := by simpa only [Monic,leadingCoeff_taylor] using hA
  have hBs : (taylor 1 B).Monic := by simpa only [Monic,leadingCoeff_taylor] using hB
  have hLm : L.Monic := (((monic_X_sub_C row).pow r).mul hAs).mul hB
  have hXm : (X+1:K[X]).Monic := by simpa using monic_X_add_C (1:K)
  have hRm : R.Monic := ((hXm.pow r).mul hA).mul hBs
  have hdL : L.natDegree=N := by
    simp [L,N,natDegree_mul, hB.ne_zero,hAs.ne_zero,pow_ne_zero _ (X_sub_C_ne_zero row),
      natDegree_taylor,natDegree_pow]
  have hdR : R.natDegree=N := by
    simp [R,N,natDegree_mul,hA.ne_zero,hBs.ne_zero,pow_ne_zero _ hXm.ne_zero,
      natDegree_taylor,natDegree_pow,show (X+1:K[X]).natDegree=1 by simpa using natDegree_X_add_C (1:K)]
  have hpos : 0<N := by dsimp [N]; omega
  change C η*L-R ≠ 0 ∧ (C η*L-R).natDegree + _ = N
  by_cases hη : η=1
  · subst η
    simp only [map_one,one_mul,ite_true]
    have hnext : L.nextCoeff ≠ R.nextCoeff := by
      have h1 : (X+1 : K[X]).nextCoeff = 1 := by simpa using nextCoeff_X_add_C (1:K)
      rw [show L.nextCoeff = _ from (((monic_X_sub_C row).pow r).mul hAs).nextCoeff_mul hB,
        ((monic_X_sub_C row).pow r).nextCoeff_mul hAs, (monic_X_sub_C row).nextCoeff_pow,
        show R.nextCoeff = _ from ((hXm.pow r).mul hA).nextCoeff_mul hBs,
        (hXm.pow r).nextCoeff_mul hA,hXm.nextCoeff_pow,nextCoeff_X_sub_C,h1,next_taylor,next_taylor]
      simp only [hA.leadingCoeff,hB.leadingCoeff,mul_one,nsmul_eq_mul]
      intro he
      apply second_difference hr A B
      linear_combination he
    have hn : (L-R).coeff (N-1) ≠ 0 := by
      rw [nextCoeff_of_natDegree_pos (hdL ▸ hpos),nextCoeff_of_natDegree_pos (hdR ▸ hpos),hdL,hdR] at hnext
      simpa [coeff_sub] using sub_ne_zero.mpr hnext
    have hl : (L-R).natDegree < N :=
      IsMonicOfDegree.natDegree_sub_lt hpos.ne' ⟨hdL,hLm⟩
        ⟨hdR,hRm⟩
    have hd := natDegree_eq_of_le_of_coeff_ne_zero (show (L-R).natDegree≤N-1 by omega) hn
    exact ⟨fun hz => hn (by simp [hz]),by omega⟩
  · simp only [if_neg hη,Nat.add_zero]
    have hcoef (p : K[X]) (hm : p.Monic) (hd : p.natDegree=N) : p.coeff N=1 :=
      hd ▸ hm.leadingCoeff
    have hn : (C η*L-R).coeff N ≠ 0 := by
      simpa [coeff_sub,coeff_C_mul,hcoef _ hLm hdL,hcoef _ hRm hdR] using sub_ne_zero.mpr hη
    exact ⟨fun hz => hn (by simp [hz]),natDegree_eq_of_le_of_coeff_ne_zero
      ((natDegree_sub_le ..).trans (max_le ((natDegree_C_mul_le ..).trans hdL.le) hdR.le)) hn⟩

private theorem emb_ne {P : K[X]} (h : P≠0) : emb P≠0 :=
  (map_ne_zero_iff emb (RatFunc.algebraMap_injective K)).mpr h

/-- The difference of a nonzero rational certificate is nonzero. Its degree
at infinity drops by precisely one in the resonant case and otherwise stays
unchanged. -/
theorem difference_degree (ε : K) {r : ℕ} (hr : 0<r) {b : F} (hb : b≠0) :
    difference ε r b ≠ 0 ∧
      (difference ε r b).intDegree = b.intDegree - (if ε*(-1)^r=1 then 1 else 0) := by
  classical
  let a := b.num.leadingCoeff
  let A := b.num*C a⁻¹
  let B := b.denom
  have ha : a ≠ 0 := leadingCoeff_ne_zero.mpr (RatFunc.num_ne_zero hb)
  have hA : A.Monic := monic_mul_leadingCoeff_inv (RatFunc.num_ne_zero hb)
  have hB : B.Monic := b.monic_denom
  have has : (taylor 1 A).Monic := by simpa only [Monic,leadingCoeff_taylor] using hA
  have hbs : (taylor 1 B).Monic := by simpa only [Monic,leadingCoeff_taylor] using hB
  have hx : (X+1:K[X]).Monic := by simpa using monic_X_add_C (1:K)
  let η := ε*(-1)^r
  let L := (X-C row)^r * (taylor 1 A) * B
  let R := (X+1)^r * A * (taylor 1 B)
  let H := C η * L-R
  let J := (X+1)^r * (taylor 1 B) * B
  have hJ : J.Monic := ((hx.pow r).mul hbs).mul hB
  obtain ⟨hH,hdeg⟩ := monic_diff_degree hr η A B hA hB
  change H≠0 at hH
  change H.natDegree + (if η=1 then 1 else 0) = r+A.natDegree+B.natDegree at hdeg
  have hrep : b = emb (C a)*emb A / emb B := by
    rw [← map_mul,show C a*A=b.num by
      dsimp [A]; rw [mul_left_comm,← map_mul,mul_inv_cancel₀ ha,map_one,mul_one]]
    exact b.num_div_denom.symm
  have hfactor : (C row-X:K[X])^r = C ((-1:K)^r)*(X-C row)^r := by
    rw [map_pow,← mul_pow]
    congr 1
    simp
  have hrat : difference ε r b = emb (C a*H) / emb J := by
    rw [difference,hrep,map_div₀,map_mul,translate_emb,translate_emb,translate_emb,taylor_C,
      div_pow,← map_pow,hfactor,map_mul]
    simp only [H,J,L,R,η,map_mul,map_sub,map_pow,RatFunc.algebraMap_C] 
    generalize hz : emb (X+1) = z
    have hz0 : z ≠ 0 := hz ▸ emb_ne hx.ne_zero
    field_simp [hz0,emb_ne hB.ne_zero,emb_ne hbs.ne_zero]
  have hCH := mul_ne_zero (C_ne_zero.mpr ha) hH
  have hAdeg : A.natDegree = b.num.natDegree := by
    simp [A,natDegree_mul,RatFunc.num_ne_zero hb,ha]
  have hJdeg : J.natDegree = r+B.natDegree+B.natDegree := by
    simp [J,natDegree_mul,hbs.ne_zero,hB.ne_zero,pow_ne_zero _ hx.ne_zero,natDegree_taylor,natDegree_pow,
      show (X+1:K[X]).natDegree=1 by simpa using natDegree_X_add_C (1:K)]
  rw [hrat,RatFunc.intDegree_div (emb_ne hCH) (emb_ne hJ.ne_zero)]
  refine ⟨div_ne_zero (emb_ne hCH) (emb_ne hJ.ne_zero),?_⟩
  rw [RatFunc.intDegree_polynomial,RatFunc.intDegree_polynomial,natDegree_C_mul ha,hJdeg]
  change _ = (b.num.natDegree:ℤ)-B.natDegree-(if η=1 then 1 else 0)
  split_ifs at hdeg ⊢ <;> omega

/-- Every fixed telescoping right-hand side admits at most one rational
certificate in the two independent variables. -/
theorem difference_injective (ε : K) {r : ℕ} (hr : 0<r) : Function.Injective (difference ε r) := by
  intro a b h
  by_contra hne
  exact (difference_degree ε hr (sub_ne_zero.mpr hne)).1 (by
    change _ * translate (a-b)-(a-b)=0
    rw [translate.map_sub,mul_sub]
    change _ * translate a-a = _ * translate b-b at h
    linear_combination h)

/-- For a telescoping right-hand side of degree zero at infinity, the
reduced numerator degree is the denominator degree plus the resonance
indicator from the manuscript. -/
theorem numerator_degree (ε : K) {r : ℕ} (hr : 0<r) {b T : F}
    (h : difference ε r b = T) (ht : T≠0) (hd : T.intDegree=0) :
    b.num.natDegree = b.denom.natDegree + (if ε*(-1)^r=1 then 1 else 0) := by
  have hb : b ≠ 0 := by
    rintro rfl
    exact ht (by simpa [difference] using h.symm)
  have hh := (difference_degree ε hr hb).2
  rw [h,hd] at hh
  change 0 = (b.num.natDegree:ℤ)-b.denom.natDegree-_ at hh
  split_ifs at hh ⊢ <;> omega

end
end BinomialPowerSums.RationalCertificate
