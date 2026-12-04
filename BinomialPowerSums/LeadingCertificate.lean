import BinomialPowerSums.LeadingSymbols
import Mathlib.Algebra.Polynomial.Roots

/-! # The highest row degree of a centered telescoping certificate

After putting the centered summation variable equal to a multiple of the
half-row index, the leading certificate symbols have a common factor times
distinct monomials. Consequently their largest degree cannot cancel. At a
stationary phase this common factor vanishes, leaving an equation on the
highest coefficients of the telescoper itself.
-/

namespace BinomialPowerSums.LeadingCertificate

open Finset Polynomial Telescoping
noncomputable section

private theorem linear_degree (a b : ℂ) : (C a*X-C b).natDegree ≤ 1 := by
  exact (natDegree_sub_le _ _).trans (max_le (by simpa using natDegree_C_mul_X_pow_le a 1) (by simp))

private theorem falling_shape (z : ℂ) (r j : ℕ) :
    (scaledFalling z r j).natDegree ≤ r*j ∧
      (scaledFalling z r j).coeff (r*j) = (1-z)^(r*j) := by
  let F (k : ℕ) : ℂ[X] := ∏ l ∈ range k, (C (1-z)*X-C (l:ℂ))
  have hh (k : ℕ) : (F k).natDegree ≤ k ∧ (F k).coeff k = (1-z)^k := by
    induction k with
    | zero => simp [F]
    | succ k ih =>
      rw [show F (k+1)=F k*(C (1-z)*X - C (k:ℂ)) by simp [F,prod_range_succ]]
      refine ⟨natDegree_mul_le_of_le ih.1 (linear_degree _ _),?_⟩
      rw [coeff_mul_add_eq_of_natDegree_le ih.1 (linear_degree _ _),ih.2,pow_succ]
      simp
  refine ⟨natDegree_pow_le_of_le r (hh j).1,?_⟩
  change (F j^r).coeff (r*j) = _
  rw [coeff_pow_of_natDegree_le (hh j).1,(hh j).2,← pow_mul,Nat.mul_comm]

private theorem symbol_shape (z : ℂ) (r j : ℕ) :
    (scaledSymbol z r j).natDegree ≤ r+j ∧
      (scaledSymbol z r j).coeff (r+j) = (z+1)^r * z^j := by
  have h1 : (C (z+1)*X : ℂ[X]).natDegree ≤ 1 := by simpa using natDegree_C_mul_X_pow_le (z+1) 1
  have h2 := linear_degree z (1/2)
  have hr : ((C (z+1)*X)^r).natDegree ≤ r := by simpa using natDegree_pow_le_of_le r h1
  have hj : ((C z*X-C (1/2))^j).natDegree ≤ j := by simpa using natDegree_pow_le_of_le j h2
  refine ⟨natDegree_mul_le_of_le hr hj,?_⟩
  rw [scaledSymbol,coeff_mul_add_eq_of_natDegree_le hr hj]
  have h₁ := coeff_pow_of_natDegree_le (m:=r) h1
  have h₂ := coeff_pow_of_natDegree_le (m:=j) h2
  simpa using congrArg₂ (· * ·) h₁ h₂

private theorem weighted_coeff (P Q : ℂ[X]) (e D : ℕ) (hP : P ≠ 0 → P.natDegree+e ≤ D)
    (hQ : Q.natDegree ≤ e) : (P*Q).coeff D = topCoeff P e D * Q.coeff e := by
  by_cases hp : P=0
  · simp [hp,topCoeff]
  have h := hP hp
  have he : e ≤ D := by omega
  simpa [topCoeff,he,Nat.sub_add_cancel he] using
    coeff_mul_add_eq_of_natDegree_le (f:=P) (g:=Q) (show P.natDegree ≤ D-e by omega) hQ

/-- The polynomial identity in the row variable after clearing parameter
denominators and substituting the centered summation variable `z A`. -/
def ScaledIdentity {m : ℕ} (r parity : ℕ) (c : Fin (m+1) → ℂ[X])
    (S : Finset ℕ) (d : ℕ → ℂ[X]) : Prop :=
  ∀ z : ℂ, ∑ i, c i * (scaledFalling z r ((2-parity)*i.val) + scaledFalling (-z) r ((2-parity)*i.val)) =
    ∑ k ∈ S, d k * (scaledSymbol z r (certificateIndex r parity k) + scaledSymbol (-z) r (certificateIndex r parity k))

private theorem leading_eq {m : ℕ} (r parity D : ℕ) (c : Fin (m+1) → ℂ[X])
    (S : Finset ℕ) (d : ℕ → ℂ[X]) (hi : ScaledIdentity r parity c S d)
    (hc : ∀ i, c i ≠ 0 → (c i).natDegree + r*((2-parity)*i.val) ≤ D)
    (hd : ∀ k ∈ S, d k ≠ 0 → (d k).natDegree + (r+certificateIndex r parity k) ≤ D) (z : ℂ) :
    ∑ i, topCoeff (c i) (r*((2-parity)*i.val)) D *
      ((1-z)^(r*((2-parity)*i.val)) + (1+z)^(r*((2-parity)*i.val))) =
    ∑ k ∈ S, topCoeff (d k) (r+certificateIndex r parity k) D *
      ((1+z)^r * z^(certificateIndex r parity k) +
        (1-z)^r * (-z)^(certificateIndex r parity k)) := by
  have he := congrArg (fun P : ℂ[X] => P.coeff D) (hi z)
  simp only [finsetSum_coeff] at he
  convert he using 1
  · apply sum_congr rfl
    intro i _
    let j := (2-parity)*i.val
    have h1 := falling_shape z r j
    have h2 := falling_shape (-z) r j
    rw [weighted_coeff _ _ (r*j) D (hc i) ((natDegree_add_le _ _).trans (max_le h1.1 h2.1)),coeff_add,h1.2,h2.2]
    simp [j]
  · apply sum_congr rfl
    intro k hk
    let j := certificateIndex r parity k
    have h1 := symbol_shape z r j
    have h2 := symbol_shape (-z) r j
    rw [weighted_coeff _ _ (r+j) D (hd k hk) ((natDegree_add_le _ _).trans (max_le h1.1 h2.1)),coeff_add,h1.2,h2.2]
    simp only [j,add_comm z 1,neg_add_eq_sub]

private theorem sign_index {r p k : ℕ} (hp : p ≤ 1) (hk : width r p ≤ k) :
    (-1:ℂ)^(certificateIndex r p k) = (-1)^p := by
  have hh := (certificateIndex_spec hp hk).2
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hp with h | h
  · subst p
    simpa using (Nat.even_iff.mpr hh).neg_one_pow (α := ℂ)
  · subst p
    simpa using (Nat.odd_iff.mpr hh).neg_one_pow (α := ℂ)

private theorem independent_symbols (r p : ℕ) (hr : 0<r) (hp : p≤1)
    (S : Finset ℕ) (hS : ∀ k ∈ S, width r p ≤ k) (b : ℕ → ℂ)
    (h : ∀ z : ℂ, ∑ k ∈ S, b k * ((1+z)^r*z^(certificateIndex r p k) +
        (1-z)^r*(-z)^(certificateIndex r p k)) = 0) :
    ∀ k ∈ S, b k = 0 := by
  let G : ℂ[X] := (1+X)^r + C ((-1:ℂ)^p)*(1-X)^r
  let F : ℂ[X] := ∑ k ∈ S, C (b k)*X^(certificateIndex r p k)
  have hG : G ≠ 0 := by
    intro hzero
    have hh := congrArg (fun P : ℂ[X] => P.eval 1) hzero
    simp [G,zero_pow hr.ne'] at hh
  have hGF : G*F = 0 := by
    apply Polynomial.funext
    intro z
    have hh := h z
    rw [show (G*F).eval z = ∑ k ∈ S, b k * ((1+z)^r*z^(certificateIndex r p k) +
        (1-z)^r*(-z)^(certificateIndex r p k)) by
      simp only [G,F,eval_mul,eval_add,eval_sub,eval_pow,eval_X,eval_one,eval_C,eval_finsetSum,mul_sum]
      apply sum_congr rfl
      intro k hk
      rw [show (-z)^(certificateIndex r p k) = (-1:ℂ)^p * z^(certificateIndex r p k) by
        rw [← sign_index hp (hS k hk),← mul_pow,neg_one_mul]]
      ring, hh,eval_zero]
  have hz := (mul_eq_zero.mp hGF).resolve_left hG
  intro k hk
  have hinj (j : ℕ) (hj : j ∈ S) (hjk : certificateIndex r p k=certificateIndex r p j) : k=j := by
    have h1 := (certificateIndex_spec (r:=r) hp (hS k hk)).1
    have h2 := (certificateIndex_spec (r:=r) hp (hS j hj)).1
    omega
  have he := congrArg (fun P : ℂ[X] => P.coeff (certificateIndex r p k)) hz
  simp only [F,finsetSum_coeff,coeff_C_mul_X_pow,coeff_zero] at he
  rw [sum_eq_single k] at he
  · simpa using he
  · intro j hj hjk
    exact if_neg (fun heq => hjk (hinj j hj heq).symm)
  · simp [hk]

private theorem top_vanishes {P : ℂ[X]} {e D : ℕ} (h : P ≠ 0 → P.natDegree+e < D) :
    topCoeff P e D = 0 := by
  by_cases hp : P=0
  · simp [hp,topCoeff]
  have h' := h hp
  simp [topCoeff,show e≤D by omega,coeff_eq_zero_of_natDegree_lt (show P.natDegree < D-e by omega)]

/-- The certificate terms have no larger weighted row degree than the
shift terms: a cancellation at the highest certificate degree would give
a relation among the independent leading symbols. -/
theorem degree_bound {m : ℕ} (r p D : ℕ) (hr : 0<r) (hp : p≤1) (c : Fin (m+1) → ℂ[X])
    (S : Finset ℕ) (d : ℕ → ℂ[X]) (hS : ∀ k∈S, width r p ≤ k)
    (hi : ScaledIdentity r p c S d)
    (hc : ∀ i, c i ≠ 0 → (c i).natDegree + r*((2-p)*i.val) ≤ D) :
    ∀ k∈S, d k ≠ 0 → (d k).natDegree + (r+certificateIndex r p k) ≤ D := by
  classical
  intro k hk hdk
  by_contra! hbad
  let T := S.filter (fun k => d k ≠ 0)
  have hk' : k∈T := mem_filter.mpr ⟨hk,hdk⟩
  let w (j : ℕ) := (d j).natDegree + (r+certificateIndex r p j)
  obtain ⟨j,hj,hm⟩ := T.exists_max_image w ⟨k,hk'⟩
  have hmax : D < w j := hbad.trans_le (hm k hk')
  have hd (l) (hl : l∈S) (hn : d l ≠ 0) := hm l (mem_filter.mpr ⟨hl,hn⟩)
  have H (z : ℂ) := leading_eq r p (w j) c S d hi (fun i hn => (hc i hn).trans hmax.le) hd z
  have hzero (i : Fin (m+1)) : topCoeff (c i) (r*((2-p)*i.val)) (w j) = 0 :=
    top_vanishes (fun hn => (hc i hn).trans_lt hmax)
  simp only [hzero,zero_mul,sum_const_zero] at H
  have hz := independent_symbols r p hr hp S hS (fun l => topCoeff (d l) (r+certificateIndex r p l) (w j))
    (fun z => (H z).symm) j (mem_filter.mp hj).1
  have he : (d j).leadingCoeff = 0 := by simpa [topCoeff,w] using hz
  exact (mem_filter.mp hj).2 (leadingCoeff_eq_zero.mp he)

/-- At every stationary phase, the reflected leading certificate symbols
vanish. The remaining scalar identity is precisely the reciprocal-shift
equation for the leading telescoper coefficients. -/
theorem stationary_equation {m : ℕ} (r p D : ℕ) (hr : 0<r) (hp : p≤1)
    (c : Fin (m+1) → ℂ[X]) (S : Finset ℕ) (d : ℕ → ℂ[X])
    (hS : ∀ k∈S, width r p ≤ k) (hi : ScaledIdentity r p c S d)
    (hc : ∀ i, c i ≠ 0 → (c i).natDegree + r*((2-p)*i.val) ≤ D)
    (w : ℂ) (hn : w ≠ -1) (hw : w^r = -((-1:ℂ)^p)) :
    ∑ i, topCoeff (c i) (r*((2-p)*i.val)) D * (2/(1+w))^(r*((2-p)*i.val)) = 0 := by
  let z := (w-1)/(w+1)
  have hden : w+1 ≠ 0 := by intro h; exact hn (by linear_combination h)
  have e1 : 1-z=2/(1+w) := by dsimp [z]; field_simp [hden,show 1+w ≠ 0 by rwa [add_comm]]; ring
  have e2 : 1+z=w*(1-z) := by dsimp [z]; field_simp [hden]; ring
  have he (k) (hk : k∈S) : (1+z)^r*z^(certificateIndex r p k) +
      (1-z)^r*(-z)^(certificateIndex r p k) = 0 := by
    rw [e2,mul_pow,hw,show (-z)^(certificateIndex r p k)=(-1:ℂ)^p*z^(certificateIndex r p k) by
      rw [← sign_index hp (hS k hk),← mul_pow,neg_one_mul]]
    ring
  have hwq (i : ℕ) : w^(r*((2-p)*i)) = 1 := by
    rw [pow_mul,hw,pow_mul]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hp with h | h <;> subst p <;> norm_num
  have eq (i : ℕ) : (1+z)^(r*((2-p)*i))=(1-z)^(r*((2-p)*i)) := by rw [e2,mul_pow,hwq,one_mul]
  have hz := leading_eq r p D c S d hi hc (degree_bound r p D hr hp c S d hS hi hc) z
  have hright : (∑ k∈S, topCoeff (d k) (r+certificateIndex r p k) D *
      ((1+z)^r*z^(certificateIndex r p k)+(1-z)^r*(-z)^(certificateIndex r p k)))=0 :=
    sum_eq_zero (fun k hk => by rw [he k hk,mul_zero])
  rw [hright] at hz
  simp only [eq,e1,← two_mul] at hz
  have hm : 2 * ∑ i, topCoeff (c i) (r*((2-p)*i.val)) D * (2/(1+w))^(r*((2-p)*i.val)) = 0 := by
    rw [mul_sum,← hz]
    exact sum_congr rfl (fun i _ => by ring)
  exact (mul_eq_zero.mp hm).resolve_left (by norm_num)

end
end BinomialPowerSums.LeadingCertificate
