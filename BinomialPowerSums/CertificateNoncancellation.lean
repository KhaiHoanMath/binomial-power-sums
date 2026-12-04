import BinomialPowerSums.CertificateStructure

/-! # Noncancellation at the summation-variable poles

At each possible pole `k=n+h`, all factors in the tail block are rational
constants. The last selected row therefore contributes the unique highest
parameter degree. The same comparison propagates backwards in the normalized
certificate equation and excludes every possible cancellation.
-/

namespace BinomialPowerSums.RationalCertificate

open Polynomial Finset
noncomputable section
open scoped Classical

abbrev parameter := algebraMap ℚ[X] K

private def rowPolynomial (r j : ℕ) : ℚ[X] := ∏ t ∈ range j, (X+C ((t+1:ℕ):ℚ))^r

private theorem rowPolynomial_degree (r j : ℕ) : (rowPolynomial r j).natDegree=r*j := by
  rw [rowPolynomial,natDegree_prod _ _ (fun _ _ => pow_ne_zero _ (X_add_C_ne_zero _))]
  simp only [natDegree_pow,natDegree_X_add_C,mul_one,sum_const,card_range,smul_eq_mul]
  exact Nat.mul_comm ..

private def tailScalar (r j L h : ℕ) : ℚ := ∏ t ∈ range (L-j), (((j+t+1:ℕ):ℚ)-(h:ℚ))^r

private theorem eval_target {m : ℕ} (r q h : ℕ) (p : Fin (m+1) → ℚ[X]) :
    (clearedTarget r q (fun i => parameter (p i))).eval (row+(h:K)) =
    parameter (∑ i, p i * rowPolynomial r (q*i.val) * C (tailScalar r (q*i.val) (q*m) h)) := by
  have hrow j : parameter (rowPolynomial r j) = rowNumerator r j := by
    simp [rowPolynomial,rowNumerator,map_prod,map_pow,RatFunc.algebraMap_X]
  have htail j : (tailBlock r j (q*m)).eval (row+(h:K)) = RatFunc.C (tailScalar r j (q*m) h) := by
    simp only [tailBlock,tailScalar,eval_prod,eval_pow,line,eval_sub,eval_C,eval_X,
      map_prod,map_pow,map_sub,map_natCast,add_sub_add_left_eq_sub]
  simp only [clearedTarget,eval_finsetSum,eval_mul,eval_C,htail,map_sum,map_mul,
    RatFunc.algebraMap_C,hrow]

private theorem eval_top {m r q : ℕ} (hr : 0<r) (hq : 0<q) (p : Fin (m+1) → ℚ[X])
    (hp : p (Fin.last m) ≠ 0) (hd : ∀ i,(p i).natDegree ≤ (p (Fin.last m)).natDegree) (h : ℕ) :
    let S := (clearedTarget r q (fun i => parameter (p i))).eval (row+(h:K))
    S ≠ 0 ∧ S.intDegree = ((p (Fin.last m)).natDegree+r*(q*m):ℕ) := by
  rw [eval_target]
  let D := (p (Fin.last m)).natDegree + r*(q*m)
  let W (i : Fin (m+1)) := p i * rowPolynomial r (q*i.val) * C (tailScalar r (q*i.val) (q*m) h)
  have hl : W (Fin.last m)=p (Fin.last m) * rowPolynomial r (q*m) := by simp [W,tailScalar]
  have hn : W (Fin.last m) ≠ 0 := by
    rw [hl]
    exact mul_ne_zero hp (prod_ne_zero_iff.mpr (fun _ _ => pow_ne_zero _ (X_add_C_ne_zero _)))
  have hD : (W (Fin.last m)).natDegree = D := by
    have hu : rowPolynomial r (q*m) ≠ 0 := prod_ne_zero_iff.mpr (fun _ _ => pow_ne_zero _ (X_add_C_ne_zero _))
    rw [hl,natDegree_mul hp hu,rowPolynomial_degree]
  have hsmall (i : Fin (m+1)) (hi : i≠Fin.last m) : (W i).natDegree<D := by
    have hlt : i.val < m := by
      have hi' := i.isLt
      by_contra! hh
      exact hi (Fin.ext (show i.val=m by omega))
    have hbase := Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left hlt hq) hr
    apply (natDegree_mul_C_le ..).trans_lt
    apply (natDegree_mul_le ..).trans_lt
    rw [rowPolynomial_degree]
    exact Nat.add_lt_add_of_le_of_lt (hd i) hbase
  have htop : (∑ i, W i).coeff D ≠ 0 := by
    rw [finsetSum_coeff,sum_eq_single (Fin.last m)]
    · rw [←hD,coeff_natDegree]; exact leadingCoeff_ne_zero.mpr hn
    · exact fun i _ hi => coeff_eq_zero_of_natDegree_lt (hsmall i hi)
    · simp
  have hsum : (∑ i,W i).natDegree = D := natDegree_eq_of_le_of_coeff_ne_zero
    (natDegree_sum_le_of_forall_le _ _ (fun i _ => by
      by_cases hi : i=Fin.last m
      · simpa only [hi] using hD.le
      · exact (hsmall i hi).le)) htop
  change parameter (∑ i, W i) ≠ 0 ∧ (parameter (∑ i, W i)).intDegree=(D:ℤ)
  exact ⟨(map_ne_zero_iff parameter (RatFunc.algebraMap_injective ℚ)).mpr
    (fun hz => htop (by simp [hz])),by rw [RatFunc.intDegree_polynomial,hsum]⟩

private theorem degree_add_of_smaller {x y : K} (hy : y≠0) (h : x=0 ∨ x.intDegree < y.intDegree) :
    x+y≠0 ∧ (x+y).intDegree=y.intDegree := by
  rcases h with rfl | h
  · simpa using hy
  by_cases hx : x=0
  · simp [hx,hy]
  have hxy : x+y≠0 := by
    intro he
    have h' := eq_neg_of_add_eq_zero_left he
    rw [h',RatFunc.intDegree_neg] at h
    exact h.false
  refine ⟨hxy,?_⟩
  have hlt : (x.num*y.denom).natDegree < (x.denom*y.num).natDegree := by
    rw [natDegree_mul (RatFunc.num_ne_zero hx) y.denom_ne_zero,
      natDegree_mul x.denom_ne_zero (RatFunc.num_ne_zero hy)]
    unfold RatFunc.intDegree at h
    omega
  rw [RatFunc.intDegree_add hxy,natDegree_add_eq_right_of_natDegree_lt hlt,
    natDegree_mul x.denom_ne_zero (RatFunc.num_ne_zero hy),natDegree_mul x.denom_ne_zero y.denom_ne_zero]
  unfold RatFunc.intDegree
  omega

/-- Every one of the shifted pole factors survives in the numerator obtained
by clearing the full denominator. -/
theorem numerator_eval_ne_zero {m r q : ℕ} (hr : 0<r) (hq : 0<q) (ε : ℚ)
    (p : Fin (m+1) → ℚ[X]) (hp : p (Fin.last m) ≠ 0)
    (hd : ∀ i,(p i).natDegree ≤ (p (Fin.last m)).natDegree)
    (A : K[X]) (he : C (RatFunc.C ε) * line (q*m)^r * taylor 1 A -(X+1)^r*A =
      (X+1)^r * clearedTarget r q (fun i => parameter (p i)))
    {h : ℕ} (hh : h ≤ q*m) : A.eval (row+(h:K)) ≠ 0 := by
  let L := q*m
  let D := (p (Fin.last m)).natDegree+r*L
  let V (a : ℕ) := A.eval (row+(a:K))
  let S (a : ℕ) := (clearedTarget r q (fun i => parameter (p i))).eval (row+(a:K))
  have hS (a) : S a ≠ 0 ∧ (S a).intDegree = (D:ℤ) := eval_top hr hq p hp hd a
  have hlin (a : ℕ) : (row+(a:K)+1).intDegree = 1 := by
    have hh' : row+(a:K)+1 = parameter (X + C ((a:ℚ)+1)) := by
      simp [RatFunc.algebraMap_X,add_assoc]
    rw [hh',RatFunc.intDegree_polynomial,natDegree_X_add_C]; rfl
  have hnlin (a : ℕ) : row+(a:K)+1 ≠ 0 := fun hz => by simpa [hz] using hlin a
  let w (a : ℕ) := RatFunc.C (ε*((L:ℚ)-(a:ℚ))^r) / (row+(a:K)+1)^r
  have hv (a : ℕ) : V a = w a * V (a+1) + -S a := by
    have hh' := congrArg (eval (row+(a:K))) he
    simp only [eval_sub,eval_mul,eval_C,eval_pow,line,eval_X,eval_add,eval_one,
      add_sub_add_left_eq_sub,taylor_eval] at hh'
    dsimp [V,w,S]
    simp only [map_mul,map_pow,map_sub,map_natCast,Nat.cast_add,Nat.cast_one,←add_assoc]
    field_simp [hnlin]
    linear_combination -hh'
  have hw (a : ℕ) (hz : w a ≠ 0) : (w a).intDegree= -(r:ℤ) := by
    have hc : RatFunc.C (ε*((L:ℚ)-(a:ℚ))^r) ≠ 0 := fun h => hz (by dsimp only [w]; rw [h,zero_div])
    have hpow (k : ℕ) : ((row+(a:K)+1)^k).intDegree=(k:ℤ) := by
      induction k with
      | zero => simp
      | succ j ih => rw [pow_succ,RatFunc.intDegree_mul (pow_ne_zero _ (hnlin a)) (hnlin a),ih,hlin]; omega
    dsimp only [w]
    rw [RatFunc.intDegree_div hc (pow_ne_zero _ (hnlin a)),RatFunc.intDegree_C,zero_sub,hpow]
  have hall (d : ℕ) (h : d ≤ L) : V (L-d)≠0 ∧ (V (L-d)).intDegree=(D:ℤ) := by
    induction d with
    | zero =>
      rw [Nat.sub_zero,hv]
      simpa [w,hr.ne'] using And.intro (neg_ne_zero.mpr (hS L).1)
        ((RatFunc.intDegree_neg _).trans (hS L).2)
    | succ d ih =>
      let a := L-(d+1)
      have hnext : a+1=L-d := by dsimp [a]; omega
      have hn := ih (by omega)
      rw [←hnext] at hn
      have hc : w a*V (a+1)=0 ∨ (w a*V (a+1)).intDegree < (-S a).intDegree := by
        by_cases hz : w a=0
        · left; simp [hz]
        · right
          rw [RatFunc.intDegree_mul hz hn.1,hw _ hz,hn.2,RatFunc.intDegree_neg,(hS a).2]
          omega
      have ha := degree_add_of_smaller (neg_ne_zero.mpr (hS a).1) hc
      change V a≠0 ∧ (V a).intDegree=(D:ℤ)
      rw [hv]; exact ⟨ha.1,ha.2.trans ((RatFunc.intDegree_neg _).trans (hS a).2)⟩
  simpa only [show L-(L-h)=h by dsimp [L]; omega,V] using (hall (L-h) (Nat.sub_le ..)).1

/-- Exact reduced denominator, numerator divisibility and numerator degree
for every certificate with the endpoint degree hypothesis, including both
binomial signs. The denominator equality is up to a parameter-field unit. -/
theorem exact_structure {m r q : ℕ} (hr : 0<r) (hq : 0<q) {ε : ℚ} (hε : ε ≠ 0)
    (p : Fin (m+1) → ℚ[X]) (hp0 : p 0 ≠ 0) (hpm : p (Fin.last m) ≠ 0)
    (hd : ∀ i,(p i).natDegree ≤ (p (Fin.last m)).natDegree) {b : F}
    (h : difference (RatFunc.C ε) r b = target r q (fun i => parameter (p i))) :
    (∀ c, difference (RatFunc.C ε) r c = target r q (fun i => parameter (p i)) → c=b) ∧
    Associated b.denom (block r (q*m)) ∧
    ∃ A : K[X], IsCoprime A (block r (q*m)) ∧ X^r ∣ A ∧ b=emb A/emb (block r (q*m)) ∧
      A.natDegree = r*(q*m)+(if RatFunc.C ε * (-1:K)^r=1 then 1 else 0) := by
  let B := block r (q*m)
  have hB : B ≠ 0 := block_ne _ _
  have hBe : emb B ≠ 0 := (map_ne_zero_iff emb (RatFunc.algebraMap_injective K)).mpr hB
  have hε' : RatFunc.C ε ≠ 0 := (map_ne_zero_iff RatFunc.C RatFunc.C_injective).mpr hε
  let P (i : Fin (m+1)) := parameter (p i)
  have hP : P 0 ≠ 0 := (map_ne_zero_iff parameter (RatFunc.algebraMap_injective ℚ)).mpr hp0
  have hstruct := structure_of_certificate hr hq hε' P hP h
  obtain ⟨A,hA,he⟩ := polynomial_numerator hε' P h
  have hA' : b = emb A/emb B := (eq_div_iff hBe).mpr ((mul_comm ..).trans hA)
  have hcop : IsCoprime A B := by
    apply IsCoprime.prod_right
    intro t ht
    apply IsCoprime.pow_right
    have hnt := numerator_eval_ne_zero hr hq ε p hpm hd A he (h:=t+1) (mem_range.mp ht)
    have hc : IsCoprime (X-C (row+((t+1:ℕ):K))) A :=
      ((irreducible_X_sub_C _).isCoprime_or_dvd A).resolve_right (fun hh => hnt (dvd_iff_isRoot.mp hh))
    simpa [line] using hc.symm.neg_right
  have hx : b.num*B = A*b.denom := by
    apply RatFunc.algebraMap_injective K
    simpa only [map_mul] using (div_eq_div_iff
      ((map_ne_zero_iff emb (RatFunc.algebraMap_injective K)).mpr b.denom_ne_zero)
      hBe).mp (b.num_div_denom.trans hA')
  have hba : B ∣ b.denom := hcop.symm.dvd_of_dvd_mul_left (hx ▸ dvd_mul_left ..)
  have hBdeg : B.natDegree = r*(q*m) := block_degree _ _
  have hA0 : A≠0 := fun hz => numerator_eval_ne_zero hr hq ε p hpm hd A he (h:=0) (Nat.zero_le _)
    (by simp [hz])
  have hcon := congrArg natDegree hx
  have hb0 : b≠0 := fun hz => hA0 (RatFunc.algebraMap_injective K (by simpa [hz] using hA.symm))
  rw [natDegree_mul (RatFunc.num_ne_zero hb0) hB,natDegree_mul hA0 b.denom_ne_zero,hBdeg,
    hstruct.2.2.2] at hcon
  exact ⟨hstruct.1,associated_of_dvd_dvd hstruct.2.1 hba,A,hcop,X_pow_dvd_numerator hε' he,
    hA',by omega⟩

end
end BinomialPowerSums.RationalCertificate
