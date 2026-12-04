import BinomialPowerSums.CertificateNoncancellation
import BinomialPowerSums.MainTheorems

/-! # Summation-variable certificates of minimal binomial recurrences

At the minimal shift width the full characteristic polynomial is monic
up to a nonzero scalar. Its highest shift coefficient therefore attains the
maximal parameter degree required by the pole noncancellation argument.
-/

namespace BinomialPowerSums.RationalCertificate

open Filter Finset Polynomial Moment
open scoped Classical
noncomputable section

private theorem final_maximal {d : ℕ} (P : Fin (d+1) → ℂ[X]) {v : Fin d → ℂ} {c : ℂ}
    (hc : c ≠ 0) (h : leadingColumn P (OreSymbol.maxDegree P) = C c*∏ i,(X-C (v i))) :
    ∀ i,(P i).natDegree ≤ (P (Fin.last d)).natDegree := by
  let W := ∏ i,(X-C (v i))
  have hw : W.Monic := monic_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)
  have hd : W.natDegree = d := by
    dsimp only [W]
    rw [natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C (v i))]; simp
  have hχ := congrArg (fun p : ℂ[X] => p.coeff d) h
  change (leadingColumn P (OreSymbol.maxDegree P)).coeff d = (C c * W).coeff d at hχ
  rw [OreSymbol.column_coeff,coeff_C_mul,show W.coeff d=1 from hd ▸ hw.leadingCoeff,mul_one] at hχ
  have hlast : (P (Fin.last d)).coeff (OreSymbol.maxDegree P) ≠ 0 := by
    rw [← OreSymbol.extend_fin P (Fin.last d)]
    exact hχ ▸ hc
  intro i
  exact (OreSymbol.degree_le_max P i).trans (le_natDegree_of_ne_zero hlast)

private theorem ordinary_degree {r : ℕ} (hr : 0<r) (p : Fin ((r+1)/2+1) → ℚ[X])
    (hp : p 0≠0)
    (h : ∀ᶠ n : ℕ in atTop, ∑ i, (p i).eval (n:ℚ)*(ordinary r (n+i.val):ℚ)=0) :
    ∀ i,(p i).natDegree ≤ (p (Fin.last ((r+1)/2))).natDegree := by
  let P i := (p i).map (Rat.castHom ℂ)
  have hh : ∀ᶠ n : ℕ in atTop, ∑ i, (P i).eval (n:ℂ)*(ordinary r (n+i.val):ℂ)=0 := by
    filter_upwards [h] with n hn
    have h' := congrArg (Rat.castHom ℂ) hn
    simpa only [map_sum,map_mul,map_zero,map_natCast,← eval_map_apply,P] using h'
  obtain ⟨c,hc,he⟩ := ordinary_minimal_characteristic hr P ⟨0,Polynomial.map_ne_zero hp⟩ hh
  simpa [P] using final_maximal P hc he

private theorem alternating_degree {r : ℕ} (hr : 2≤r) (p : Fin (r/2+1) → ℚ[X])
    (hp : p 0≠0)
    (h : ∀ᶠ n : ℕ in atTop, ∑ i, (-1:ℚ)^i.val *
      (p i).eval (2*(n:ℚ))*(alternating r (n+i.val):ℚ)=0) :
    ∀ i,(p i).natDegree ≤ (p (Fin.last (r/2))).natDegree := by
  let P i := (C ((-1:ℚ)^i.val)*(p i).comp (C 2*X)).map (Rat.castHom ℂ)
  have h0 : P 0 ≠ 0 := by
    simp only [P,Fin.val_zero,pow_zero,map_one,one_mul,ne_eq,Polynomial.map_eq_zero]
    intro hz
    have hd := congrArg (fun z : ℚ[X] => z.comp (C (1/2)*X)) hz
    apply hp
    have he : (C (2:ℚ)*X).comp (C (1/2)*X) = X := by
      rw [mul_comp,C_comp,X_comp,←mul_assoc,←map_mul]; norm_num
    simpa only [comp_assoc,he,comp_X,zero_comp] using hd
  have hh : ∀ᶠ n : ℕ in atTop, ∑ i, (P i).eval (n:ℂ)*(alternating r (n+i.val):ℂ)=0 := by
    filter_upwards [h] with n hn
    have ev i : (P i).eval (n:ℂ) = Rat.castHom ℂ ((-1:ℚ)^i.val * (p i).eval (2*(n:ℚ))) := by
      change ((C ((-1:ℚ)^i.val)*(p i).comp (C 2*X)).map (Rat.castHom ℂ)).eval (n:ℂ) = _
      rw [← map_natCast (Rat.castHom ℂ) n,eval_map_apply]
      simp [eval_comp]
    simpa only [ev, ←map_intCast (Rat.castHom ℂ),←map_mul,←map_sum,map_eq_zero] using hn
  have hn i : (P i).natDegree = (p i).natDegree := by
    dsimp only [P]
    rw [natDegree_map_eq_of_injective (Rat.castHom ℂ).injective,natDegree_C_mul (by positivity),natDegree_comp]
    norm_num [natDegree_C_mul_X]
  obtain ⟨c,hc,he⟩ := alternating_minimal_characteristic hr P ⟨0,h0⟩ hh
  simpa only [hn] using final_maximal P hc he

/-- The exact pole polynomial and numerator formula at the minimal ordinary
width follow from the recurrence itself, without an additional parameter
degree hypothesis. -/
theorem ordinary_minimal {r : ℕ} (hr : 0<r) (p : Fin ((r+1)/2+1) → ℚ[X])
    (hp : p 0≠0) (hl : p (Fin.last ((r+1)/2)) ≠ 0)
    (h : ∀ᶠ n : ℕ in atTop, ∑ i,(p i).eval (n:ℚ)*(ordinary r (n+i.val):ℚ)=0)
    {b : F} (hb : difference 1 r b = target r 1 (fun i => parameter (p i))) :
    Associated b.denom (block r ((r+1)/2)) ∧ ∃ A : K[X],
      IsCoprime A (block r ((r+1)/2)) ∧ X^r ∣ A ∧ b=emb A/emb (block r ((r+1)/2)) ∧
      A.natDegree=r*((r+1)/2)+(if (-1:K)^r=1 then 1 else 0) := by
  classical
  simpa using (exact_structure hr (q:=1) (by decide) (ε:=1) one_ne_zero p hp hl
    (ordinary_degree hr p hp h) (by simpa using hb)).2

/-- The alternating row shifts have spacing two, and normalization contributes
the sign `(-1)^i` and the substitution `n ↦ 2n` in the shift recurrence. -/
theorem alternating_minimal {r : ℕ} (hr : 2≤r) (p : Fin (r/2+1) → ℚ[X])
    (hp : p 0≠0) (hl : p (Fin.last (r/2)) ≠ 0)
    (h : ∀ᶠ n : ℕ in atTop, ∑ i,(-1:ℚ)^i.val*
      (p i).eval (2*(n:ℚ))*(alternating r (n+i.val):ℚ)=0)
    {b : F} (hb : difference (-1) r b = target r 2 (fun i => parameter (p i))) :
    Associated b.denom (block r (2*(r/2))) ∧ ∃ A : K[X],
      IsCoprime A (block r (2*(r/2))) ∧ X^r ∣ A ∧ b=emb A/emb (block r (2*(r/2))) ∧
      A.natDegree=r*(2*(r/2))+(if (-1:K)*(-1)^r=1 then 1 else 0) := by
  classical
  simpa using (exact_structure (by omega : 0<r) (q:=2) (by decide) (ε:=(-1)) (by norm_num)
    p hp hl (alternating_degree hr p hp h) (by simpa using hb)).2

end
end BinomialPowerSums.RationalCertificate
