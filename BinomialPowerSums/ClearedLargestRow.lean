import BinomialPowerSums.ClearedCertificate

/-! # Evaluation of the same cleared certificate at any field-valued half-row -/

namespace BinomialPowerSums.Telescoping
open Polynomial Finset Filter
noncomputable section

private abbrev B := Polynomial (Polynomial ℚ)

private def formalFalling (r j : ℕ) : B :=
  (∏ l ∈ range j, (C ((X:ℚ[X])-(l:ℚ[X]))-X))^r

private def formalSymbol (r j : ℕ) : B :=
  (X + C (X:ℚ[X]))^r*(X-C (C (1/2:ℚ)))^j

private abbrev specialized {F : Type*} [Field F] [Algebra ℚ F] (A : F) :
    B →+* F[X] := mapRingHom (aeval A).toRingHom

private theorem specialize_term {F : Type*} [Field F] [Algebra ℚ F] (A : F) (p : ℚ[X]) (S : B) :
    specialized A (C p * contract 2 S) = (aeval A p) • contract 2 (specialized A S) := by
  change (C p*contract 2 S).map (aeval A).toRingHom = _
  simp only [Polynomial.map_mul,Polynomial.map_C,map_contract (by decide : 2≠0),smul_eq_C_mul]
  rfl

private theorem specialize_falling {F : Type*} [Field F] [Algebra ℚ F] (A : F) (r j : ℕ) :
    specialized A (formalFalling r j) = falling A r j := by
  change (formalFalling r j).map (aeval A).toRingHom=_
  simp [formalFalling,falling,Polynomial.map_prod]

private theorem specialize_symbol {F : Type*} [Field F] [Algebra ℚ F] (A : F) (r j : ℕ) :
    specialized A (formalSymbol r j) = (X+C A)^r*(X-C (1/2:F))^j := by
  change (formalSymbol r j).map (aeval A).toRingHom=_
  simp [formalSymbol]

private theorem eq_of_samples {P Q : B}
    (hv : ∀ᶠ N : ℕ in atTop,specialized ((N:ℚ)/2) P=specialized ((N:ℚ)/2) Q) : P=Q := by
  apply Polynomial.ext
  intro j
  by_contra hn
  have he := finite_setOfPred_isRoot (sub_ne_zero.mpr hn)
  have hi : Function.Injective (fun n : ℕ => (n:ℚ)/2) := by
    intro n m H
    exact_mod_cast (show (n:ℚ)=(m:ℚ) by dsimp at H; linear_combination 2*H)
  have hz : ∀ᶠ n : ℕ in atTop, (P.coeff j-Q.coeff j).eval ((n:ℚ)/2) ≠ 0 :=
    atTop_le_cofinite (he.preimage hi.injOn).compl_mem_cofinite
  obtain ⟨n,hn',hz'⟩ := (hv.and hz).exists
  have hc := congrArg (fun S : ℚ[X] => S.coeff j) hn'
  change (P.map (aeval ((n:ℚ)/2)).toRingHom).coeff j = (Q.map (aeval ((n:ℚ)/2)).toRingHom).coeff j at hc
  simp only [coeff_map,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom] at hc
  exact hz' (by rw [eval_sub,sub_eq_zero]; simpa using hc)

/-- An eventual identity of rational-polynomial certificates is an actual
bivariate polynomial identity. It may therefore be evaluated at an
arbitrary element of a field containing the rationals. -/
theorem ClearedCertificate.universal_identity {r parity : ℕ} (T : ClearedCertificate r parity)
    {F : Type*} [Field F] [Algebra ℚ F] (A : F) :
    ∑ i, aeval A (T.shifts i) • contract 2 (falling A r ((2-parity)*i.val)) =
      ∑ k∈T.indices, aeval A (T.weights k) • contract 2
        ((X+C A)^r*(X-C (1/2:F))^(certificateIndex r parity k)) := by
  let U : B := ∑ i, C (T.shifts i)*contract 2 (formalFalling r ((2-parity)*i.val))
  let V : B := ∑ k∈T.indices, C (T.weights k)*contract 2 (formalSymbol r (certificateIndex r parity k))
  have hUV : U=V := by
    apply eq_of_samples
    filter_upwards [T.identity] with N H
    simpa only [U,V,map_sum,specialize_term,specialize_falling,specialize_symbol,coe_aeval_eq_eval] using H
  have h := congrArg (specialized A) hUV
  simpa only [U,V,map_sum,specialize_term,specialize_falling,specialize_symbol] using h

end
end BinomialPowerSums.Telescoping
