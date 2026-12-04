import BinomialPowerSums.MinimalSolutionTransfer

/-!
# Multiplication of rational-coefficient shift operators

The coefficient at shift `i` of a product is the convolution over `t+j=i`,
with the coefficient of the right factor evaluated at `X+t`. Its action on
eventual sequences is composition, including when coefficients have poles
at finitely many natural arguments.
-/

noncomputable section
namespace BinomialPowerSums.OreProduct

open Polynomial Finset Filter FactorCriterion MinimalAnnihilator MinimalSolutionTransfer
open scoped BigOperators

/-- Substitute `X+t` into the reduced numerator and denominator. -/
def translate (t : ℕ) (b : RatFunc ℂ) : RatFunc ℂ :=
  algebraMap ℂ[X] (RatFunc ℂ) (b.num.comp (X+C (t:ℂ))) /
    algebraMap ℂ[X] (RatFunc ℂ) (b.denom.comp (X+C (t:ℂ)))

private abbrev ev (b : RatFunc ℂ) (n : ℕ) := RatFunc.eval (RingHom.id ℂ) (n:ℂ) b

/-- Translation and specialization commute away from the finitely many poles. -/
theorem eventually_translate (t : ℕ) (b : RatFunc ℂ) :
    ∀ᶠ n : ℕ in atTop, ev (translate t b) n = ev b (n+t) := by
  let A := b.num.comp (X+C (t:ℂ))
  let B := b.denom.comp (X+C (t:ℂ))
  let ι := algebraMap ℂ[X] (RatFunc ℂ)
  have hB : B ≠ 0 := comp_X_add_C_ne_zero_iff.mpr b.denom_ne_zero
  have hι : ι B ≠ 0 := (map_ne_zero_iff ι (RatFunc.algebraMap_injective ℂ)).mpr hB
  have hmul : translate t b * ι B = ι A := div_mul_cancel₀ _ hι
  filter_upwards [ArithmeticTransfer.eventually_eval_ne_zero (translate t b).denom_ne_zero,
    ArithmeticTransfer.eventually_eval_ne_zero (ι B).denom_ne_zero,
    ArithmeticTransfer.eventually_eval_ne_zero hB] with n ha hb hn
  have he := congrArg (RatFunc.eval (RingHom.id ℂ) (n:ℂ)) hmul
  rw [RatFunc.eval_mul _ _ ha hb] at he
  simp only [ι, RatFunc.eval_algebraMap, Algebra.algebraMap_self_apply, eval₂_id] at he
  have hh : ev (translate t b) n = A.eval (n:ℂ) / B.eval (n:ℂ) := (eq_div_iff hn).mpr he
  simpa [A,B,ev,RatFunc.eval] using hh

private theorem eventually_eval_sum {ι : Type*} (s : Finset ι) (f : ι → RatFunc ℂ) :
    ∀ᶠ n : ℕ in atTop, ev (∑ i ∈ s, f i) n = ∑ i ∈ s, ev (f i) n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ev]
  | insert i s hi ih =>
    filter_upwards [ih, ArithmeticTransfer.eventually_eval_ne_zero (f i).denom_ne_zero,
      ArithmeticTransfer.eventually_eval_ne_zero (∑ j ∈ s, f j).denom_ne_zero] with n hn ha hb
    simp only [sum_insert hi,ev] at hn ⊢
    rw [RatFunc.eval_add _ _ ha hb, hn]

/-- Coefficients of the Ore product, with shift law `S b(X)=b(X+1) S`. -/
def product {a b : ℕ} (A : Fin (a+1) → RatFunc ℂ) (B : Fin (b+1) → RatFunc ℂ)
    (i : Fin ((a+b)+1)) : RatFunc ℂ :=
  ∑ t, ∑ j, if t.val+j.val=i.val then A t * translate t.val (B j) else 0

private theorem eventually_product {a b : ℕ}
    (A : Fin (a+1) → RatFunc ℂ) (B : Fin (b+1) → RatFunc ℂ) (i : Fin ((a+b)+1)) :
    ∀ᶠ n : ℕ in atTop, ev (product A B i) n =
      ∑ t, ∑ j, if t.val+j.val=i.val then ev (A t) n * ev (B j) (n+t.val) else 0 := by
  let F (t : Fin (a+1)) (j : Fin (b+1)) :=
    if t.val+j.val=i.val then A t * translate t.val (B j) else 0
  have hterm (t : Fin (a+1)) (j : Fin (b+1)) :
      ∀ᶠ n : ℕ in atTop, ev (F t j) n =
        if t.val+j.val=i.val then ev (A t) n * ev (B j) (n+t.val) else 0 := by
    by_cases h : t.val+j.val=i.val
    · filter_upwards [eventually_translate t.val (B j),
        ArithmeticTransfer.eventually_eval_ne_zero (A t).denom_ne_zero,
        ArithmeticTransfer.eventually_eval_ne_zero (translate t.val (B j)).denom_ne_zero] with n hn ha hb
      simp only [F,h,if_true,ev] at hn ⊢
      rw [RatFunc.eval_mul _ _ ha hb, hn]
    · simp [F,h,ev]
  filter_upwards [eventually_eval_sum univ (fun t => ∑ j, F t j),
    eventually_all.mpr (fun t => eventually_eval_sum univ (F t)),
    eventually_all.mpr (fun t => eventually_all.mpr (hterm t))] with n h0 h1 h2
  exact h0.trans (sum_congr rfl (fun t _ => (h1 t).trans (sum_congr rfl (fun j _ => h2 t j))))

private theorem convolution {a b : ℕ} (w : Fin (a+1) → Fin (b+1) → ℂ)
    (v : ℕ → ℂ) (n : ℕ) :
    (∑ i : Fin ((a+b)+1), (∑ t, ∑ j, if t.val+j.val=i.val then w t j else 0) * v (n+i.val)) =
      ∑ t, ∑ j, w t j * v ((n+t.val)+j.val) := by
  let idx (t : Fin (a+1)) (j : Fin (b+1)) : Fin ((a+b)+1) :=
    ⟨t.val+j.val,by have := t.isLt; have := j.isLt; omega⟩
  let f (i : Fin ((a+b)+1)) (t : Fin (a+1)) (j : Fin (b+1)) :=
    (if t.val+j.val=i.val then w t j else 0) * v (n+i.val)
  have hs (t : Fin (a+1)) (j : Fin (b+1)) :
      ∑ i, f i t j = w t j * v ((n+t.val)+j.val) := by
    have hi (i : Fin ((a+b)+1)) : t.val+j.val=i.val ↔ idx t j=i :=
      show (idx t j).val = i.val ↔ idx t j = i from Fin.ext_iff.symm
    simp [f,hi,ite_mul,idx,Nat.add_assoc]
  calc
    _ = ∑ i, ∑ t, ∑ j, f i t j := by simp only [f,sum_mul]
    _ = ∑ t, ∑ i, ∑ j, f i t j := sum_comm
    _ = ∑ t, ∑ j, ∑ i, f i t j := sum_congr rfl (fun _ _ => sum_comm)
    _ = _ := sum_congr rfl (fun t _ => sum_congr rfl (fun j _ => hs t j))

/-- Multiplication of formal operators agrees with composition of their actions
on the tail of every sequence. -/
theorem action_product {a b : ℕ} (A : Fin (a+1) → RatFunc ℂ) (B : Fin (b+1) → RatFunc ℂ)
    (v : ℕ → ℂ) : applyOp (product A B) v =ᶠ[atTop] applyOp A (applyOp B v) := by
  filter_upwards [eventually_all.mpr (eventually_product A B)] with n hn
  unfold applyOp
  change (∑ i, ev (product A B i) n * v (n+i.val)) = _
  simp_rw [hn]
  rw [convolution]
  simp [ev,mul_sum,mul_assoc]

/-- Every solution of a right factor solves its product with a left factor. -/
theorem ann_product {a b : ℕ} (A : Fin (a+1) → RatFunc ℂ) (B : Fin (b+1) → RatFunc ℂ)
    (v : ℕ → ℂ) (h : Ann B v) : Ann (product A B) v := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  filter_upwards [action_product A B v,eventually_ge_atTop N] with n hn hge
  rw [hn]
  exact sum_eq_zero (fun t _ => by rw [hN (n+t.val) (by omega),mul_zero])

/-- Polynomial coefficients viewed in the rational function field. -/
def ofPolynomial (k : ℕ) (P : Coefficients) (i : Fin (k+1)) : RatFunc ℂ :=
  algebraMap ℂ[X] (RatFunc ℂ) (P i.val)

theorem ann_ofPolynomial_iff (k : ℕ) (P : Coefficients) (v : ℕ → ℂ) :
    Ann (ofPolynomial k P) v ↔ Vanishes k P v := by
  have h (n : ℕ) : applyOp (ofPolynomial k P) v n = action k P v n := by
    unfold applyOp action
    rw [← Fin.sum_univ_eq_sum_range]
    simp [ofPolynomial,RatFunc.eval_algebraMap]
  simp only [Ann,Vanishes,h]

theorem first_right {a b : ℕ} (A : Fin (a+1) → RatFunc ℂ)
    (B : Fin (b+1) → RatFunc ℂ) (h : B 0 = 0) : product A B 0 = 0 := by
  apply sum_eq_zero
  intro t _
  apply sum_eq_zero
  intro j _
  split_ifs with he
  · have hj : j = 0 := Fin.ext (by change j.val = 0; change t.val+j.val=0 at he; omega)
    simp [hj,h,translate]
  · rfl

theorem last_right {a b : ℕ} (A : Fin (a+1) → RatFunc ℂ)
    (B : Fin (b+1) → RatFunc ℂ) (h : B (Fin.last b) = 0) :
    product A B (Fin.last (a+b)) = 0 := by
  apply sum_eq_zero
  intro t _
  apply sum_eq_zero
  intro j _
  split_ifs with he
  · have hj : j = Fin.last b := Fin.ext (by
      change j.val = b
      change t.val+j.val=a+b at he
      have := t.isLt
      have := j.isLt
      omega)
    simp [hj,h,translate]
  · rfl

/-- The exclusion on solution germs forbids an equality of Ore coefficient
vectors with both factor orders positive. No nonvanishing assumption on the
proposed factors is necessary. -/
theorem no_product {a b : ℕ} (M : Coefficients) (h0 : M 0 ≠ 0)
    (hlast : M ((a+1)+(b+1)) ≠ 0) (h : NoProperRightFactor ((a+1)+(b+1)) M)
    (A : Fin ((a+1)+1) → RatFunc ℂ) (B : Fin ((b+1)+1) → RatFunc ℂ) :
    ofPolynomial ((a+1)+(b+1)) M ≠ product A B := by
  intro he
  have hM (j : Fin (((a+1)+(b+1))+1)) (hj : M j.val ≠ 0) :
      ofPolynomial _ M j ≠ 0 :=
    (map_ne_zero_iff _ (RatFunc.algebraMap_injective ℂ)).mpr hj
  have hb0 : B 0 ≠ 0 := fun hB => hM 0 h0 ((congrFun he 0).trans (first_right A B hB))
  have hbl : B (Fin.last (b+1)) ≠ 0 := fun hB => hM (Fin.last _) hlast
    ((congrFun he (Fin.last _)).trans (last_right A B hB))
  obtain ⟨v,hv,hnot⟩ := h b (by omega) B hb0 hbl
  have hp := ann_product A B v hv
  rw [← he] at hp
  exact hnot ((ann_ofPolynomial_iff _ _ _).mp hp)

/-- Literal irreducibility over ℂ(X) of a least ordinary annihilator. -/
theorem ordinary_no_product {s a b : ℕ} (M : Coefficients) (h0 : M 0 ≠ 0)
    (hlast : M ((a+1)+(b+1)) ≠ 0)
    (hm : HasLeastRecurrenceOrder (fun n => (BinomialPowerSums.ordinary (s+1) n:ℂ)) ((a+1)+(b+1)))
    (hf : Vanishes ((a+1)+(b+1)) M (fun n => (BinomialPowerSums.ordinary (s+1) n:ℂ)))
    (A : Fin ((a+1)+1) → RatFunc ℂ) (B : Fin ((b+1)+1) → RatFunc ℂ) :
    ofPolynomial ((a+1)+(b+1)) M ≠ product A B :=
  no_product M h0 hlast (ordinary_irreducible M hlast hm hf) A B

/-- Literal irreducibility over ℂ(X) of a least alternating annihilator. -/
theorem alternating_no_product {s a b : ℕ} (hs : 0 < s) (M : Coefficients) (h0 : M 0 ≠ 0)
    (hlast : M ((a+1)+(b+1)) ≠ 0)
    (hm : HasLeastRecurrenceOrder (fun n => (BinomialPowerSums.alternating (s+1) n:ℂ)) ((a+1)+(b+1)))
    (hf : Vanishes ((a+1)+(b+1)) M (fun n => (BinomialPowerSums.alternating (s+1) n:ℂ)))
    (A : Fin ((a+1)+1) → RatFunc ℂ) (B : Fin ((b+1)+1) → RatFunc ℂ) :
    ofPolynomial ((a+1)+(b+1)) M ≠ product A B :=
  no_product M h0 hlast (alternating_irreducible hs M hlast hm hf) A B

end BinomialPowerSums.OreProduct
