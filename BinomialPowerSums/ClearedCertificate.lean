import BinomialPowerSums.UpperBounds

/-! # Clearing both sides of the centered symbolic certificate -/

namespace BinomialPowerSums.Telescoping

open Polynomial Finset Filter RowSummation
noncomputable section

/-- A telescoping relation with polynomial row and certificate coefficients
in the half-row parameter. Both sides use the same common denominator. -/
structure ClearedCertificate (r parity : ℕ) where
  shifts : Fin (width r parity+1) → ℚ[X]
  indices : Finset ℕ
  weights : ℕ → ℚ[X]
  shifts_nonzero : ∃ i, shifts i ≠ 0
  index_bound : ∀ k ∈ indices, width r parity ≤ k
  identity : ∀ᶠ N : ℕ in atTop,
    ∑ i, (shifts i).eval ((N:ℚ)/2) • contract 2 (falling ((N:ℚ)/2) r ((2-parity)*i.val)) =
    ∑ k ∈ indices, (weights k).eval ((N:ℚ)/2) • contract 2
      (((X+C ((N:ℚ)/2))^r)*(X-C (1/2:ℚ))^(certificateIndex r parity k))

private def clearFactor {ι : Type*} [Fintype ι] [DecidableEq ι] (w : ι → K) (i : ι) : ℚ[X] :=
  (w i).num * ∏ j ∈ univ.erase i, (w j).denom

private theorem nonzero_factor {ι : Type*} [Fintype ι] [DecidableEq ι] (w : ι → K) (i : ι)
    (hi : w i ≠ 0) : clearFactor w i ≠ 0 :=
  mul_ne_zero (RatFunc.num_ne_zero hi) (prod_ne_zero_iff.mpr fun j _ => (w j).denom_ne_zero)

private theorem common_factor {ι : Type*} [Fintype ι] [DecidableEq ι] (w : ι → K) :
    ∀ᶠ N : ℕ in atTop, ∀ i, (clearFactor w i).eval ((N:ℚ)/2) =
      (∏ j, (w j).denom.eval ((N:ℚ)/2))*atRow N (w i) := by
  have hinj : Function.Injective (fun N : ℕ => (N:ℚ)/2) := by
    intro m n h
    have hr : (m:ℚ)=(n:ℚ) := by dsimp at h; linarith
    exact_mod_cast hr
  have all : ∀ᶠ N : ℕ in atTop, ∀ j, (w j).denom.eval ((N:ℚ)/2) ≠ 0 := by
    apply eventually_all.2
    intro j
    exact atTop_le_cofinite (((Polynomial.finite_setOfPred_isRoot (w j).denom_ne_zero).preimage hinj.injOn).compl_mem_cofinite)
  filter_upwards [all] with N H i
  rw [← mul_prod_erase _ _ (mem_univ i)]
  simp only [clearFactor,eval_mul,eval_prod,atRow,RatFunc.eval,eval₂_id]
  field_simp [H i]

/-- A polynomial certificate exists at the full predicted width for either sign. -/
theorem exists_clearedCertificate (r parity : ℕ) (hr : 0<r) (hp : parity≤1) :
    Nonempty (ClearedCertificate r parity) := by
  classical
  obtain ⟨c,hc,d,hd,hid⟩ := specialized_certificate r parity hr hp
  let I := (Fin (width r parity+1)) ⊕ (d.support : Type)
  let w : I → K := Sum.elim c (fun k => d k.val)
  let Cfs (i : Fin (width r parity+1)) := clearFactor w (Sum.inl i)
  let Dfs (k : ℕ) := if hk : k∈d.support then clearFactor w (Sum.inr ⟨k,hk⟩) else 0
  refine ⟨⟨Cfs,d.support,Dfs,?_,?_,?_⟩⟩
  · obtain ⟨i,hi⟩ := hc
    exact ⟨i,nonzero_factor w (Sum.inl i) hi⟩
  · intro k hk
    by_contra! h
    exact (Finsupp.mem_support_iff.mp hk) (hd k h)
  · filter_upwards [common_factor w,hid] with N H hi
    let B := ∏ j, (w j).denom.eval ((N:ℚ)/2)
    have hleft (i : Fin (width r parity+1)) : (Cfs i).eval ((N:ℚ)/2)=B*atRow N (c i) :=
      H (Sum.inl i)
    have hright (k : ℕ) (hk : k∈d.support) : (Dfs k).eval ((N:ℚ)/2)=B*atRow N (d k) := by
      unfold Dfs
      rw [dif_pos hk]
      exact H (Sum.inr ⟨k,hk⟩)
    calc
      _ = B • (∑ i, atRow N (c i) • contract 2 (falling ((N:ℚ)/2) r ((2-parity)*i.val))) := by
        simp only [hleft,smul_sum,smul_smul]
      _ = B • _ := congrArg (B • ·) hi
      _ = _ := by
        rw [smul_sum]
        apply sum_congr rfl
        intro k hk
        rw [hright k hk,smul_smul]

/-- Polynomial coefficients of the resulting backward relation in the sequence index. -/
def ClearedCertificate.backward {r parity : ℕ} (T : ClearedCertificate r parity)
    (i : Fin (width r parity+1)) : ℚ[X] :=
  (T.shifts i).comp (C (((2-parity : ℕ):ℚ)/2)*X) *
    ((descPochhammer ℚ ((2-parity)*i.val)).comp (C ((2-parity : ℕ):ℚ)*X))^r

/-- Evaluating the cleared telescope gives the very same backward recurrence. -/
theorem ClearedCertificate.backward_recurrence {r parity : ℕ} (T : ClearedCertificate r parity)
    (ε : ℚ) (hε : ε^2=1) (hr : 0<r) (hp : parity≤1) (hsg : ∀ n : ℕ, ε^((2-parity)*n)=1)
    (hpar : ∀ {n j : ℕ}, 0<n → j%2=parity → ε^((2-parity)*n-1)*(-1:ℚ)^j = -1) :
    ∀ᶠ n : ℕ in atTop, ∑ i, (T.backward i).eval (n:ℚ)*raw ε r ((2-parity)*(n-i.val))=0 := by
  let q := 2-parity
  have hq : 0<q := by dsimp [q]; omega
  obtain ⟨N,hN⟩ := eventually_atTop.1 T.identity
  filter_upwards [eventually_ge_atTop (N+width r parity+1)] with n hn
  have hqn : n ≤ q*n := by simpa only [one_mul] using Nat.mul_le_mul_right n (show 1≤q from hq)
  have hpos : 0<q*n := by omega
  have h := congrArg (compressed ε r (q*n)) (hN (q*n) (by omega))
  simp only [map_sum,map_smul,smul_eq_mul] at h
  have hleft (i : Fin (width r parity+1)) :
      compressed ε r (q*n) (contract 2 (falling (((q*n:ℕ):ℚ)/2) r (q*i.val))) =
      ((q*n).descFactorial (q*i.val) : ℚ)^r * raw ε r (q*(n-i.val)) := by
    change compressed ε r (q*n) (contract 2 (shifted (q*n) (q*i.val) r)) = _
    rw [compressed_falling ε hε hr (hsg n) (Nat.mul_le_mul_left q (by have := i.isLt; omega)), Nat.mul_sub]
  have hright (k : ℕ) (hk : k∈T.indices) :
      compressed ε r (q*n) (contract 2 ((X+C (((q*n:ℕ):ℚ)/2))^r*(X-C (1/2:ℚ))^(certificateIndex r parity k)))=0 :=
    compressed_symbol ε hε hr _ _ (hsg n) (hpar (by omega : 0<n) (certificateIndex_spec hp (T.index_bound k hk)).2) hpos
  have hz : (∑ k∈T.indices, (T.weights k).eval (((q*n:ℕ):ℚ)/2) *
      compressed ε r (q*n) (contract 2 ((X+C (((q*n:ℕ):ℚ)/2))^r*(X-C (1/2:ℚ))^(certificateIndex r parity k))))=0 :=
    sum_eq_zero (fun k hk => by rw [hright k hk,mul_zero])
  apply Eq.trans _ (h.trans hz)
  apply sum_congr rfl
  intro i _
  change (T.backward i).eval (n:ℚ)*raw ε r (q*(n-i.val)) =
    (T.shifts i).eval (((q*n:ℕ):ℚ)/2)*compressed ε r (q*n)
      (contract 2 (falling (((q*n:ℕ):ℚ)/2) r (q*i.val)))
  rw [hleft]
  have ha : (((q:ℚ)/2)*n) = ((q*n:ℕ):ℚ)/2 := by push_cast; ring
  simp only [ClearedCertificate.backward,eval_mul,eval_pow,eval_comp,eval_C,eval_X]
  change (T.shifts i).eval (((q:ℚ)/2)*n) * (descPochhammer ℚ (q*i.val)).eval ((q:ℚ)*n)^r*
    raw ε r (q*(n-i.val)) = _
  rw [ha,← Nat.cast_mul,descPochhammer_eval_eq_descFactorial,mul_assoc]

/-- At least one cleared backward coefficient is nonzero. -/
theorem ClearedCertificate.backward_nonzero {r parity : ℕ} (T : ClearedCertificate r parity) (hp : parity ≤ 1) :
    ∃ i, T.backward i ≠ 0 := by
  obtain ⟨i,hi⟩ := T.shifts_nonzero
  have hq : (((2-parity : ℕ):ℚ)) ≠ 0 := by exact_mod_cast (show 2-parity≠0 by omega)
  exact ⟨i,mul_ne_zero (RowSummation.scale_ne_zero hi (div_ne_zero hq (by norm_num))) (pow_ne_zero _
    (RowSummation.scale_ne_zero (monic_descPochhammer ℚ _).ne_zero hq))⟩

/-- The ordinary sequence satisfies this explicit cleared backward certificate. -/
theorem ClearedCertificate.ordinary_backward {r : ℕ} (T : ClearedCertificate r 1) (hr : 0<r) :
    ∀ᶠ n : ℕ in atTop, ∑ i, (T.backward i).eval (n:ℚ)*(ordinary r (n-i.val):ℚ)=0 := by
  simpa [raw_one] using T.backward_recurrence 1 (by norm_num) hr (by decide) (by simp)
    (by intro n j hn hj; have H : Odd j := Nat.odd_iff.mpr hj; simp [H.neg_one_pow])


end

end BinomialPowerSums.Telescoping
