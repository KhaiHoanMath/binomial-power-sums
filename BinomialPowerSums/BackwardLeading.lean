import BinomialPowerSums.ClearedCertificate
import BinomialPowerSums.LeadingSymbols

/-! # Leading coefficients after restoring the falling-factorial shift weights -/

namespace BinomialPowerSums.Telescoping

open Polynomial Finset LeadingCertificate
noncomputable section

private theorem natDegree_rescale (P : ℚ[X]) (q : ℚ) (hq : q ≠ 0) :
    (P.comp (C q*X)).natDegree=P.natDegree := by simp [natDegree_comp,natDegree_C_mul hq]

private theorem pochhammer_weight (q : ℚ) (hq : q≠0) (r j : ℕ) :
    (((descPochhammer ℚ j).comp (C q*X))^r).natDegree = r*j ∧
    (((descPochhammer ℚ j).comp (C q*X))^r).leadingCoeff = q^(r*j) := by
  have hd : (C q * X : ℚ[X]).natDegree=1 := by simp [natDegree_C_mul hq]
  constructor
  · rw [natDegree_pow,natDegree_rescale _ _ hq,descPochhammer_natDegree]
  · rw [leadingCoeff_pow,leadingCoeff_comp (by omega : (C q*X : ℚ[X]).natDegree≠0),
      (monic_descPochhammer ℚ j).leadingCoeff,descPochhammer_natDegree,leadingCoeff_mul]
    simp only [leadingCoeff_C,leadingCoeff_X,mul_one,one_mul,←pow_mul,Nat.mul_comm j r]

theorem ClearedCertificate.backward_natDegree {r p : ℕ} (T : ClearedCertificate r p)
    (hp : p≤1) (i : Fin (width r p+1)) (hi : T.shifts i ≠ 0) :
    (T.backward i).natDegree=(T.shifts i).natDegree+r*((2-p)*i.val) := by
  let q : ℚ := (2-p : ℕ)
  have hq : q ≠ 0 := by dsimp [q]; exact_mod_cast (show 2-p≠0 by omega)
  let j := (2-p)*i.val
  change (((T.shifts i).comp (C (q/2)*X)) * ((descPochhammer ℚ j).comp (C q*X))^r).natDegree=_
  rw [natDegree_mul (RowSummation.scale_ne_zero hi (div_ne_zero hq (by norm_num)))
    (pow_ne_zero _ (RowSummation.scale_ne_zero (monic_descPochhammer ℚ j).ne_zero hq)),
    natDegree_rescale _ _ (div_ne_zero hq (by norm_num)),(pochhammer_weight q hq r j).1]

/-- The coefficient at a common top degree changes by one global factor
and a predictable power of two under passage to the actual backward recurrence. -/
theorem ClearedCertificate.backward_top {r p : ℕ} (T : ClearedCertificate r p) (hp : p≤1)
    (i : Fin (width r p+1)) (D : ℕ) (hD : (T.backward i).natDegree≤D) :
    ((T.backward i).coeff D : ℂ) = ((((2-p : ℕ):ℂ)/2)^D) *
      (topCoeff ((T.shifts i).map (algebraMap ℚ ℂ)) (r*((2-p)*i.val)) D * (2:ℂ)^(r*((2-p)*i.val))) := by
  let q : ℚ := (2-p : ℕ)
  let j := (2-p)*i.val
  let e := r*j
  let f := (T.shifts i).comp (C (q/2)*X)
  let g := ((descPochhammer ℚ j).comp (C q*X))^r
  have hq : q ≠ 0 := by dsimp [q]; exact_mod_cast (show 2-p≠0 by omega)
  by_cases hi : T.shifts i = 0
  · simp [ClearedCertificate.backward,hi,topCoeff]
  have hdeg := T.backward_natDegree hp i hi
  have hef : e≤D := by dsimp [e,j];omega
  have hf : f.natDegree≤D-e := by
    dsimp [f]
    rw [natDegree_rescale _ _ (div_ne_zero hq (by norm_num))]
    dsimp [e,j]; omega
  have hg : g.natDegree=e := (pochhammer_weight q hq r j).1
  have hgc : g.coeff e=q^e := by rw [←hg,coeff_natDegree,hg]; exact (pochhammer_weight q hq r j).2
  have hc : (T.backward i).coeff D = (T.shifts i).coeff (D-e)*(q/2)^(D-e)*q^e := by
    change (f*g).coeff D=_
    conv_lhs => rw [← Nat.sub_add_cancel hef,coeff_mul_add_eq_of_natDegree_le hf hg.le,hgc]
    rw [show f.coeff (D-e) = (T.shifts i).coeff (D-e)*(q/2)^(D-e) from comp_C_mul_X_coeff]
  change ((T.backward i).coeff D : ℂ) = (((q:ℂ)/2)^D)*
      (topCoeff ((T.shifts i).map (algebraMap ℚ ℂ)) e D*(2:ℂ)^e)
  rw [hc,topCoeff,if_pos hef,coeff_map]
  push_cast
  rw [show (algebraMap ℚ ℂ) ((T.shifts i).coeff (D-e)) = (((T.shifts i).coeff (D-e) : ℚ) : ℂ) from rfl]
  conv_rhs => rw [← Nat.sub_add_cancel hef, pow_add]
  rw [Nat.add_sub_cancel]
  have h2 : ((q:ℂ)/2)^e * 2^e = (q:ℂ)^e := by rw [←mul_pow]; congr 1; ring
  linear_combination -(((T.shifts i).coeff (D-e):ℂ)*((q:ℂ)/2)^(D-e))*h2

end

end BinomialPowerSums.Telescoping
