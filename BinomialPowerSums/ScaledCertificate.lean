import BinomialPowerSums.ClearedCertificate
import BinomialPowerSums.LeadingSymbols

/-! # Recovering the two scaled polynomial sides of a cleared certificate -/

namespace BinomialPowerSums.Telescoping

open Polynomial Finset Filter LeadingCertificate
noncomputable section

private theorem eval_contract_complex (p : ℚ[X]) (z : ℂ) :
    2*aeval (z^2) (contract 2 p) = aeval z p + aeval (-z) p := by
  have E : C 2 * expand ℚ 2 (contract 2 p) = p + p.comp (C (-1) * X) := by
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
  have h := congrArg (aeval z : ℚ[X] →ₐ[ℚ] ℂ) E
  simpa [aeval_comp,Polynomial.expand_aeval] using h

private theorem eq_of_half_evals {P Q : ℂ[X]} (h : ∀ᶠ n : ℕ in atTop,
    P.eval ((n:ℂ)/2)=Q.eval ((n:ℂ)/2)) : P=Q := by
  by_contra hn
  have he := finite_setOfPred_isRoot (sub_ne_zero.mpr hn)
  have hi : Function.Injective (fun n : ℕ => (n:ℂ)/2) := by
    intro n m H
    exact_mod_cast (show (n:ℂ)=(m:ℂ) by dsimp at H; linear_combination 2*H)
  have hz : ∀ᶠ n : ℕ in atTop, (P-Q).eval ((n:ℂ)/2) ≠0 :=
    atTop_le_cofinite (he.preimage hi.injOn).compl_mem_cofinite
  obtain ⟨n,hn,hz'⟩ := (h.and hz).exists
  exact hz' (by rw [eval_sub,hn,sub_self])

private theorem eval_falling_scaled (a : ℚ) (z : ℂ) (r j : ℕ) :
    aeval ((a:ℂ)*z) (falling a r j) = (scaledFalling z r j).eval (a:ℂ) := by
  simp only [falling,scaledFalling,map_pow,map_prod,map_sub,aeval_C,aeval_X,eval_pow,eval_prod,
    eval_sub,eval_mul,eval_C,eval_X]
  congr 1
  apply prod_congr rfl
  intro k _
  push_cast
  change (a:ℂ)-k-(a:ℂ)*z=(1-z)*(a:ℂ)-k
  ring

private theorem eval_symbol_scaled (a : ℚ) (z : ℂ) (r j : ℕ) :
    aeval ((a:ℂ)*z) (((X+C a)^r)*(X-C (1/2:ℚ))^j) = (scaledSymbol z r j).eval (a:ℂ) := by
  simp [scaledSymbol]
  ring

/-- After replacing the centered column by `zA`, equality on all large
integer rows yields a polynomial identity in `A` for every complex `z`. -/
theorem ClearedCertificate.scaled_identity {r parity : ℕ} (T : ClearedCertificate r parity) (z : ℂ) :
    ∑ i, ((T.shifts i).map (algebraMap ℚ ℂ)) *
      (scaledFalling z r ((2-parity)*i.val)+scaledFalling (-z) r ((2-parity)*i.val)) =
    ∑ k∈T.indices, ((T.weights k).map (algebraMap ℚ ℂ)) *
      (scaledSymbol z r (certificateIndex r parity k)+scaledSymbol (-z) r (certificateIndex r parity k)) := by
  apply eq_of_half_evals
  filter_upwards [T.identity] with N h
  let a : ℚ := (N:ℚ)/2
  let y : ℂ := (a:ℂ)*z
  let D : ℚ[X] →ₗ[ℚ] ℂ := (2:ℚ) • (aeval (y^2) : ℚ[X] →ₐ[ℚ] ℂ).toLinearMap
  have hD (p : ℚ[X]) : D (contract 2 p) = aeval y p + aeval (-y) p := by
    simpa [D,Algebra.smul_def] using eval_contract_complex p y
  have hz : -y=(a:ℂ)*(-z) := by dsimp [y];ring
  have hL (i : ℕ) : D (contract 2 (falling a r i)) =
      (scaledFalling z r i).eval (a:ℂ)+(scaledFalling (-z) r i).eval (a:ℂ) := by
    rw [hD,hz,eval_falling_scaled]
    rw [eval_falling_scaled]
  have hR (i : ℕ) : D (contract 2 (((X+C a)^r)*(X-C (1/2:ℚ))^i)) =
      (scaledSymbol z r i).eval (a:ℂ)+(scaledSymbol (-z) r i).eval (a:ℂ) := by
    rw [hD,hz,eval_symbol_scaled]
    rw [eval_symbol_scaled]
  have hi := congrArg D h
  simp only [map_sum,D.map_smul,show (N:ℚ)/2=a from rfl,hL,hR] at hi
  simp only [Algebra.smul_def] at hi
  have hv (p : ℚ[X]) : (p.map (algebraMap ℚ ℂ)).eval (a:ℂ) = (algebraMap ℚ ℂ) (p.eval a) :=
    Polynomial.eval_map_apply (f:=algebraMap ℚ ℂ) (p:=p) a
  have hA : ((N:ℂ)/2) = (a:ℂ) := by dsimp [a]; push_cast; rfl
  rw [hA]
  simpa only [eval_finsetSum,eval_mul,eval_add,hv] using hi

end

end BinomialPowerSums.Telescoping
