import BinomialPowerSums.CertificateConjugation
import BinomialPowerSums.RowSpecialization

/-! # Reflection of a falling binomial shift is a rational first difference -/

namespace BinomialPowerSums.RationalCertificate

open Finset Polynomial
noncomputable section

private def desc (P : K[X]) (j : ℕ) : K[X] := ∏ i ∈ range j, (P-C (i:K))

private theorem desc_succ (P : K[X]) (j : ℕ) :
    desc (P+1) (j+1) = (P+1)*desc P j := by
  rw [desc,Finset.prod_range_succ',desc]
  simp only [Nat.cast_succ,map_add,map_one,Nat.cast_zero,map_zero,sub_zero,
    add_sub_add_right_eq_sub]
  ring

private theorem desc_comp (P Q : K[X]) (j : ℕ) :
    (desc P j).comp Q = desc (P.comp Q) j := by
  simp [desc,Polynomial.prod_comp,sub_comp]

private def bridge (L r a b : ℕ) : K[X] := (desc X a * desc (line L) b)^r

private theorem bridge_step (ε : K) (L r a b : ℕ) :
    differenceAt ε r L (emb (bridge L r (a+1) b)) =
      RatFunc.C ε*emb (bridge L r a (b+1)) - emb (bridge L r (a+1) b) := by
  have hd : emb (X+1) ≠ 0 := (map_ne_zero_iff emb (RatFunc.algebraMap_injective K)).mpr
    (by simpa using X_add_C_ne_zero (1:K))
  have hl : (line L).comp (X+1) = line L-1 := by
    simp [line,sub_comp,C_comp,X_comp]; ring
  have hshift := desc_succ (line L-1) b
  simp only [sub_add_cancel] at hshift
  have ht : taylor 1 (bridge L r (a+1) b) =
      ((X+1)*desc X a * desc (line L-1) b)^r := by
    simp only [bridge,taylor_apply,pow_comp,mul_comp,desc_comp,X_comp,hl,map_one,desc_succ]
  rw [differenceAt,translate_emb,ht,div_pow]
  apply congrArg (· - emb (bridge L r (a+1) b))
  simp only [bridge,hshift,map_pow,map_mul,mul_pow]
  field_simp

private theorem bridge_sum (ε : K) (L r a b : ℕ) :
    ∃ z : F, differenceAt ε r L z =
      emb (bridge L r a b) - RatFunc.C (ε^a)*emb (bridge L r 0 (b+a)) := by
  induction a generalizing b with
  | zero => exact ⟨0,by simp [differenceAt]⟩
  | succ a ih =>
    obtain ⟨z,hz⟩ := ih (b+1)
    refine ⟨RatFunc.C ε*z - emb (bridge L r (a+1) b), ?_⟩
    have hC : translate (RatFunc.C ε) = RatFunc.C ε := by
      simpa only [RatFunc.algebraMap_C,taylor_C] using translate_emb (C ε)
    have hlin : differenceAt ε r L (RatFunc.C ε*z-emb (bridge L r (a+1) b)) =
        RatFunc.C ε*differenceAt ε r L z - differenceAt ε r L (emb (bridge L r (a+1) b)) := by
      simp only [differenceAt,map_sub,map_mul,hC]
      ring
    rw [hlin,hz,bridge_step,pow_succ,map_mul,show b+1+a=b+(a+1) by omega]
    ring

/-- Reflection across the midpoint of a binomial row preserves every selected
falling shift modulo a rational first difference. The sign condition selects
all ordinary shifts and precisely the even shifts in the alternating case. -/
theorem reflected_falling_difference (ε : K) (L r j : ℕ) (he : ε^j = 1) :
    let A : K := (row+L)/2
    let S := Telescoping.falling A r j
    ∃ z : F, differenceAt ε r L z =
      emb ((S.comp (-X)).comp (X-C A)) - emb (S.comp (X-C A)) := by
  let A : K := (row+L)/2
  have hA : C A+C A = C (row+(L:K)) := by rw [← map_add]; congr 1; dsimp [A]; ring
  have hdir :
      (Telescoping.falling A r j).comp (X-C A) = bridge L r 0 j := by
    simp only [Telescoping.falling,pow_comp,Polynomial.prod_comp,sub_comp,C_comp,X_comp,
      bridge,desc,Finset.prod_range_zero,one_mul]
    congr 1
    apply prod_congr rfl
    intro t _
    rw [line,map_sub,← hA]
    ring
  have href :
      ((Telescoping.falling A r j).comp (-X)).comp (X-C A) = bridge L r j 0 := by
    simp only [Telescoping.falling,pow_comp,Polynomial.prod_comp,sub_comp,C_comp,X_comp,neg_comp,
      bridge,desc,Finset.prod_range_zero,mul_one]
    congr 1
    apply prod_congr rfl
    intro t _
    rw [map_sub]
    ring
  obtain ⟨z,hz⟩ := bridge_sum ε L r j 0
  refine ⟨z,?_⟩
  change differenceAt ε r L z = emb (((Telescoping.falling A r j).comp (-X)).comp (X-C A)) - emb ((Telescoping.falling A r j).comp (X-C A))
  rw [hdir,href]
  simpa only [he,map_one,one_mul,zero_add] using hz

end
end BinomialPowerSums.RationalCertificate
