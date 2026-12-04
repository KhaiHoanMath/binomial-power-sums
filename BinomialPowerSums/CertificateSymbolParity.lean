import BinomialPowerSums.CertificateConjugation
import BinomialPowerSums.RowSpecialization

/-! # Centered parity projection as an actual binomial first difference -/

namespace BinomialPowerSums.RationalCertificate

open Polynomial

noncomputable section

/-- Restore the even powers, symmetrize, and center the summation index. -/
def evenCenter (A : K) : K[X] →ₗ[K] K[X] where
  toFun P := (2:K) • (expand K 2 P).comp (X-C A)
  map_add' P Q := by simp [add_comp,smul_add]
  map_smul' a P := by
    simp only [RingHom.id_apply,map_smul,smul_comp]
    rw [smul_comm]

theorem evenCenter_contract (A : K) (P : K[X]) :
    evenCenter A (contract 2 P) = (P+P.comp (-X)).comp (X-C A) := by
  have E : C 2 * expand K 2 (contract 2 P) = P + P.comp (C (-1) * X) := by
    ext n
    rw [coeff_C_mul, coeff_add, comp_C_mul_X_coeff, coeff_expand (by decide : 0 < 2)]
    by_cases h : 2 ∣ n
    · obtain ⟨k,rfl⟩ := h
      simp [coeff_contract, pow_mul, Nat.mul_comm k 2]
      ring
    · rw [if_neg h]
      have ho : Odd n := Nat.odd_iff.mpr (by omega)
      rw [ho.neg_one_pow]
      ring
  simpa [evenCenter,mul_comp,smul_eq_C_mul] using congrArg (fun Q : K[X] => Q.comp (X-C A)) E

/-- A symmetrized symbol of the selected parity is the first difference
of the negative unsymmetrized polynomial, on the upper row n+L. -/
theorem symbol_difference (ε : K) (r L j : ℕ) (hs : ε*(-1)^j = -1) :
    let A := (row+(L:K))/2
    let R := (X+C A)^r*(X-C (1/2:K))^j
    ∃ Z : F, differenceAt ε r L Z = emb ((R+R.comp (-X)).comp (X-C A)) := by
  dsimp only
  let A : K := (row+(L:K))/2
  let U : K[X] := X-C A-C (1/2:K)
  let V : K[X] := X-C A+C (1/2:K)
  have hA : C A+C A=C (row+(L:K)) := by rw [←map_add]; congr 1; dsimp [A]; ring
  have hhalf : C (1/2:K)+C (1/2:K)=1 := by rw [←map_add]; norm_num
  have hline : -(X-C A)+C A = line L := by rw [line,←hA]; ring
  have hU : (X-C A)+C A = X := by ring
  have hV : -(X-C A)-C (1/2:K)= -V := by dsimp [V]; ring
  have htr : taylor 1 U = V := by
    change (X-C A-C (1/2:K)).comp (X+C 1)=X-C A+C (1/2:K)
    simp only [sub_comp,C_comp,X_comp,C_1]
    linear_combination -hhalf
  have hsign : ε= -((-1:K)^j) := by
    have hpow : ((-1:K)^j)^2 = 1 := by rw [←pow_mul,Nat.mul_comm,pow_mul]; norm_num
    linear_combination ((-1:K)^j)*hs-ε*hpow
  refine ⟨-emb (X^r*U^j),?_⟩
  change _ = emb ((((X+C A)^r*(X-C (1/2:K))^j) +
    ((X+C A)^r*(X-C (1/2:K))^j).comp (-X)).comp (X-C A))
  simp only [add_comp,mul_comp,pow_comp,sub_comp,neg_comp,X_comp,C_comp,hU,hline,hV]
  change _ = emb (X^r*U^j + line L^r*(-V)^j)
  have hx : emb (X+1) ≠ 0 := (map_ne_zero_iff emb (RatFunc.algebraMap_injective K)).mpr (by simpa using (X_add_C_ne_zero (1:K)))
  have hxtr : taylor 1 (X:K[X]) = X+1 := by simp [taylor]
  have hneg : (-V)^j=C ((-1:K)^j)*V^j := by rw [map_pow,map_neg,map_one,←mul_pow]; simp
  rw [hneg]
  simp only [differenceAt,map_neg,translate_emb,hxtr,htr,map_mul,map_pow,
    map_add,div_pow,sub_neg_eq_add,hsign,RatFunc.algebraMap_C]
  simp only [map_one]
  have hx' : emb X+1 ≠ 0 := by simpa only [map_add,map_one] using hx
  field_simp [hx']
  ring

end
end BinomialPowerSums.RationalCertificate
