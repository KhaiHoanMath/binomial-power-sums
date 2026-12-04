import BinomialPowerSums.CertificateRows
import BinomialPowerSums.CertificateInfinity
import BinomialPowerSums.CertificateDenominator

/-! # Algebraic structure of certificates for selected binomial shifts -/

namespace BinomialPowerSums.RationalCertificate
open Polynomial Finset
open scoped Classical
noncomputable section

theorem line_degree (h : ℕ) : (line h).natDegree=1 := by
  rw [line,natDegree_sub,natDegree_X_sub_C]

theorem block_degree (r L : ℕ) : (block r L).natDegree = r*L := by
  rw [block,natDegree_prod _ _ (fun i _ => pow_ne_zero _ (line_ne _))]
  simp [natDegree_pow,line_degree,Nat.mul_comm]

theorem tailBlock_degree (r j L : ℕ) : (tailBlock r j L).natDegree = r*(L-j) := by
  rw [tailBlock,natDegree_prod _ _ (fun i _ => pow_ne_zero _ (line_ne _))]
  simp [natDegree_pow,line_degree,Nat.mul_comm]

/-- A selected-shift target with nonzero first coefficient is a nonzero
rational function of summation-variable degree zero at infinity. -/
theorem target_degree {m r q : ℕ} (hr : 0<r) (hq : 0<q) (p : Fin (m+1) → K)
    (hp : p 0 ≠ 0) : target r q p ≠ 0 ∧ (target r q p).intDegree=0 := by
  let L := q*m
  let D := r*L
  let S := clearedTarget r q p
  have htop : S.coeff D ≠ 0 := by
    simp only [S,clearedTarget,finsetSum_coeff]
    rw [sum_eq_single 0]
    · simp only [Fin.val_zero,mul_zero,rowNumerator,range_zero,prod_empty,mul_one,coeff_C_mul]
      have h : (tailBlock r 0 L).natDegree = D := by simp [tailBlock_degree,D]
      apply mul_ne_zero hp
      rw [← h,coeff_natDegree]
      exact leadingCoeff_ne_zero.mpr (prod_ne_zero_iff.mpr (fun _ _ => pow_ne_zero _ (line_ne _)))
    · intro i _ hi
      have hi' : 0 < i.val := by by_contra! hn; exact hi (Fin.ext (show i.val = 0 by omega))
      have hj := Nat.mul_pos hq hi'
      have hL : q*i.val ≤ L := Nat.mul_le_mul_left _ (Nat.le_of_lt_succ i.isLt)
      apply coeff_eq_zero_of_natDegree_lt
      exact (natDegree_C_mul_le ..).trans_lt ((tailBlock_degree ..) ▸
        (Nat.mul_lt_mul_of_pos_left (by omega : L-q*i.val < L) hr))
    · simp
  have hdeg : S.natDegree=D := natDegree_eq_of_le_of_coeff_ne_zero
    (natDegree_sum_le_of_forall_le _ _ (fun i _ =>
      (natDegree_C_mul_le ..).trans ((tailBlock_degree ..) ▸ (Nat.mul_le_mul_left r (Nat.sub_le ..))))) htop
  have hS : S ≠ 0 := fun h => htop (by simp [h])
  have hSm : emb S ≠ 0 := (map_ne_zero_iff emb (RatFunc.algebraMap_injective K)).mpr hS
  have hb : emb (block r L) ≠ 0 := (map_ne_zero_iff emb (RatFunc.algebraMap_injective K)).mpr (block_ne r (q*m))
  have ht := target_cleared r q p
  have hn : target r q p ≠ 0 := fun hz => hSm (by rw [←ht,hz,mul_zero])
  have he := congrArg RatFunc.intDegree ht
  rw [RatFunc.intDegree_mul hb hn,RatFunc.intDegree_polynomial,RatFunc.intDegree_polynomial,block_degree] at he
  change (r*L:ℕ)+(target r q p).intDegree=(S.natDegree:ℤ) at he
  rw [hdeg] at he
  dsimp [D] at he
  exact ⟨hn,by omega⟩

/-- The normalized certificate has a polynomial numerator satisfying the
cross-multiplied Gosper recurrence. -/
theorem polynomial_numerator {m r q : ℕ} {ε : K} (hε : ε≠0) (p : Fin (m+1) → K) {b : F}
    (h : difference ε r b = target r q p) :
    ∃ A : K[X], emb (block r (q*m))*b = emb A ∧
      C ε * line (q*m)^r * taylor 1 A - (X+1)^r*A = (X+1)^r * clearedTarget r q p := by
  have he := weighted_difference ε r q p h
  obtain ⟨A,hA⟩ := polynomial_of_weighted_difference hε r (q*m) _ _ he
  refine ⟨A,hA,(RatFunc.algebraMap_injective K) ?_⟩
  dsimp only at he
  rw [hA,translate_emb] at he
  simpa only [map_sub,map_mul,RatFunc.algebraMap_C] using he

private theorem row_add_ne (L : ℕ) : row+(L:K) ≠ -1 := by
  intro hh
  have he : row = RatFunc.C (-1-(L:ℚ)) := by
    rw [map_sub,map_neg,map_one,map_natCast]
    linear_combination hh
  have hf := congrArg RatFunc.intDegree he
  rw [show row=(RatFunc.X:K) from rfl,RatFunc.intDegree_X,RatFunc.intDegree_C] at hf
  omega

/-- Clearing the pole block forces the resulting polynomial numerator
to vanish to multiplicity at least `r` at the origin. -/
theorem X_pow_dvd_numerator {ε : K} (hε : ε≠0) {r L : ℕ} {A Z : K[X]}
    (h : C ε * line L^r * taylor 1 A - (X+1)^r*A = (X+1)^r*Z) : X^r ∣ A := by
  have hc : IsCoprime (X+1 : K[X]) (line L) := by
    have hh := isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr (row_add_ne L).symm).isUnit
    simpa [line] using hh.neg_right
  have hd : (X+1)^r ∣ (C ε*(line L)^r)*taylor 1 A :=
    ⟨Z+A,by linear_combination h⟩
  have hunit : IsUnit (C ε) := isUnit_C.mpr hε.isUnit
  have hsep : IsCoprime ((X+1)^r : K[X]) (C ε * line L^r) :=
    (isCoprime_mul_unit_left_right hunit _ _).mpr hc.pow
  obtain ⟨W,hW⟩ := hsep.dvd_of_dvd_mul_left hd
  refine ⟨taylor (-1) W,?_⟩
  have he := congrArg (taylor (-1)) hW
  simpa [taylor_taylor,taylor_mul,taylor_pow,taylor,comp_assoc] using he

/-- For either sign, a rational certificate of a selected-shift relation
is unique, its reduced denominator divides the stated pole block, its
normalized numerator vanishes at the origin to order at least `r`, and its
degree at infinity is exactly the resonance indicator. -/
theorem structure_of_certificate {m r q : ℕ} (hr : 0<r) (hq : 0<q) {ε : K} (hε : ε≠0)
    (p : Fin (m+1) → K) (hp : p 0≠0) {b : F} (h : difference ε r b = target r q p) :
    (∀ c, difference ε r c = target r q p → c=b) ∧ b.denom ∣ block r (q*m) ∧
    (∃ A : K[X], X^r ∣ A ∧ b = emb A/emb (block r (q*m))) ∧
    b.num.natDegree = b.denom.natDegree + (if ε*(-1)^r=1 then 1 else 0) := by
  obtain ⟨A,hA,hZ⟩ := polynomial_numerator hε p h
  have hb : emb (block r (q*m)) ≠ 0 :=
    (map_ne_zero_iff emb (RatFunc.algebraMap_injective K)).mpr (block_ne r (q*m))
  have he : b = emb A/emb (block r (q*m)) := (eq_div_iff hb).mpr ((mul_comm ..).trans hA)
  have ht := target_degree hr hq p hp
  exact ⟨fun c hc => difference_injective ε hr (hc.trans h.symm),
    (RatFunc.denom_dvd (block_ne r (q*m))).mpr ⟨A,he⟩,⟨A,X_pow_dvd_numerator hε hZ,he⟩,
    numerator_degree ε hr h ht.1 ht.2⟩

end
end BinomialPowerSums.RationalCertificate
