import BinomialPowerSums.CertificateConjugation
import BinomialPowerSums.AlternatingCertificate

/-! # Forward polynomial coefficients of the explicit cleared telescoper -/

namespace BinomialPowerSums.RationalCertificate
open Polynomial Finset Filter Telescoping CommonBasis
noncomputable section

private def parameterTail (r j L : ℕ) : ℚ[X] :=
  ∏ t ∈ range (L-j), (X+C ((j+t+1:ℕ):ℚ))^r

private theorem parameterTail_eq (r : ℕ) {j L : ℕ} (h : j≤L) :
    algebraMap ℚ[X] K (parameterTail r j L) = rowNumerator r L / rowNumerator r j := by
  apply (eq_div_iff (rowNumerator_ne r j)).mpr
  conv_rhs => rw [rowNumerator,← Nat.add_sub_of_le h,prod_range_add]
  simp only [parameterTail,map_prod,map_pow,map_add,RatFunc.algebraMap_X,map_natCast]
  exact mul_comm .. 

private theorem parameterTail_eval (r n : ℕ) {j L : ℕ} (h : j≤L) :
    (parameterTail r j L).eval (n:ℚ) = ((n+L).descFactorial (L-j):ℚ)^r := by
  have he : n+L = (n+j)+(L-j) := by omega
  rw [he,Nat.add_descFactorial_eq_ascFactorial,Nat.ascFactorial_eq_prod_range]
  simp only [parameterTail,eval_prod,eval_pow,eval_add,eval_X,eval_C,Nat.cast_prod,
    ←Finset.prod_pow]
  apply prod_congr rfl
  intro t _
  push_cast
  ring

/-- The polynomial coefficients after anchoring the top row at the last
selected shift and reversing the shift indices. -/
def forwardShifts {r parity : ℕ} (T : ClearedCertificate r parity)
    (i : Fin (width r parity+1)) : ℚ[X] :=
  let q := 2-parity
  let L := q*width r parity
  (T.shifts i.rev).comp (C (1/2:ℚ)*(X+C (L:ℚ))) * parameterTail r (q*i.val) L

theorem forwardShifts_parameter {r parity : ℕ} (T : ClearedCertificate r parity)
    (i : Fin (width r parity+1)) :
    let q := 2-parity
    let L := q*width r parity
    algebraMap ℚ[X] K (forwardShifts T i) = aeval ((row+(L:K))/2) (T.shifts i.rev) *
      (rowNumerator r L/rowNumerator r (q*i.val)) := by
  let q := 2-parity
  let L := q*width r parity
  have hi : q*i.val≤L := Nat.mul_le_mul_left _ (Nat.le_of_lt_succ i.isLt)
  have he (P : ℚ[X]) : algebraMap ℚ[X] K P = aeval (row:K) P := by
    induction P using Polynomial.induction_on' with
    | add f g hf hg => simp [hf,hg]
    | monomial i a => simp [← C_mul_X_pow_eq_monomial,RatFunc.algebraMap_X,RatFunc.algebraMap_C,row]
  dsimp only [forwardShifts]
  rw [map_mul,parameterTail_eq r hi,he,aeval_comp]
  simp only [map_mul,aeval_C,map_add,aeval_X,map_div₀,map_one,map_ofNat,map_natCast]
  congr 2
  ring_nf

/-- Evaluating the forward coefficients agrees with evaluating the original
backward coefficients at the translated time. -/
theorem forwardShifts_eval {r parity : ℕ} (T : ClearedCertificate r parity)
    (i : Fin (width r parity+1)) (n : ℕ) :
    let q := 2-parity
    let m := width r parity
    (forwardShifts T i).eval (q*(n:ℚ)) = (T.backward i.rev).eval ((n+m:ℕ):ℚ) := by
  let q := 2-parity
  let m := width r parity
  let L := q*m
  have hi : q*i.val≤L := Nat.mul_le_mul_left _ (Nat.le_of_lt_succ i.isLt)
  have hl : L-q*i.val=q*i.rev.val := by
    rw [Fin.val_rev]
    change q*m-q*i.val=q*(m+1-(i.val+1))
    rw [← Nat.mul_sub]
    congr 1
    omega
  change (forwardShifts T i).eval ((q:ℚ)*(n:ℚ)) = _
  rw [← Nat.cast_mul,forwardShifts,eval_mul,eval_comp,eval_mul,eval_C,eval_add,eval_X,eval_C,
    parameterTail_eval _ _ hi]
  simp only [ClearedCertificate.backward,eval_mul,eval_comp,eval_C,eval_X,eval_pow]
  have he : (q*(n+m):ℕ) = q*n+L := Nat.mul_add .. 
  have hq : (((2-parity:ℕ):ℚ)*((n+m:ℕ):ℚ))=((q*n+L:ℕ):ℚ) := by rw [← Nat.cast_mul]; exact_mod_cast he
  rw [hq,descPochhammer_eval_eq_descFactorial,hl]
  congr 2
  change (1/2:ℚ)*(((q*n:ℕ):ℚ)+(L:ℚ)) = ((q:ℚ)/2)*((n+m:ℕ):ℚ)
  dsimp [L]
  push_cast
  ring

theorem forwardShifts_nonzero {r parity : ℕ} (T : ClearedCertificate r parity) :
    ∃ i, forwardShifts T i ≠ 0 := by
  obtain ⟨i,hi⟩ := T.shifts_nonzero
  refine ⟨i.rev,?_⟩
  simp only [forwardShifts,Fin.rev_rev]
  apply mul_ne_zero
  · intro hz
    rcases comp_eq_zero_iff.mp hz with h|⟨_,h⟩
    · exact hi h
    · have hh := congrArg (fun a : ℚ[X] => a.coeff 1) h
      norm_num [mul_add] at hh
  · exact prod_ne_zero_iff.mpr (fun _ _ => pow_ne_zero _ (X_add_C_ne_zero _))

theorem ordinary_forward {r : ℕ} (hr : 0<r) (T : ClearedCertificate r 1) :
    ∀ᶠ n : ℕ in atTop, ∑ i, (forwardShifts T i).eval (n:ℚ)*(ordinary r (n+i.val):ℚ)=0 := by
  let m := width r 1
  obtain ⟨N,hN⟩ := eventually_atTop.mp (T.ordinary_backward hr)
  filter_upwards [eventually_ge_atTop N] with n hn
  have hh := hN (n+m) (by omega)
  rw [← hh]
  apply Fintype.sum_equiv Fin.revPerm _ _
  intro i
  have hval : n+m-i.rev.val=n+i.val := by rw [Fin.val_rev]; have := i.isLt; change n+m-(m+1-(i.val+1))=n+i.val; omega
  have he := forwardShifts_eval T i n
  simp only [Fin.revPerm_apply,hval]
  simpa only [show 2-1=1 by decide,Nat.cast_one,one_mul] using congrArg (· * (ordinary r (n+i.val):ℚ)) he

theorem alternating_forward {r : ℕ} (hr : 0<r) (T : ClearedCertificate r 0) :
    ∀ᶠ n : ℕ in atTop, ∑ i, (-1:ℚ)^i.val*(forwardShifts T i).eval (2*(n:ℚ))*
      (alternating r (n+i.val):ℚ)=0 := by
  let m := width r 0
  obtain ⟨N,hN⟩ := eventually_atTop.mp (T.alternating_backward hr)
  filter_upwards [eventually_ge_atTop N] with n hn
  have hh := hN (n+m) (by omega)
  calc
    _ = (-1:ℚ)^m * ∑ i, (T.signedBackward i).eval ((n+m:ℕ):ℚ)*(alternating r (n+m-i.val):ℚ) := by
      rw [mul_sum]
      apply Fintype.sum_equiv Fin.revPerm _ _
      intro i
      have hij : i.val+i.rev.val=m := by rw [Fin.val_rev]; have := i.isLt; change i.val+(m+1-(i.val+1))=m; omega
      have hpow : (-1:ℚ)^m * (-1)^i.rev.val=(-1)^i.val := by
        rw [←pow_add,←hij,add_assoc,←two_mul,pow_add,pow_mul]; norm_num
      have he := forwardShifts_eval T i n
      simp only [Nat.sub_zero,Nat.cast_ofNat] at he
      simp only [Fin.revPerm_apply,ClearedCertificate.signedBackward,eval_mul,eval_C,
        show n+m-i.rev.val=n+i.val by omega]
      rw [he]
      linear_combination ((T.backward i.rev).eval ((n+m:ℕ):ℚ)*(alternating r (n+i.val):ℚ)) * (-hpow)
    _ = 0 := by rw [hh,mul_zero]

end
end BinomialPowerSums.RationalCertificate
