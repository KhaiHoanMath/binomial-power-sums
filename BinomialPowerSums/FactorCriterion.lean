import BinomialPowerSums.RationalTransfer
import BinomialPowerSums.SolutionGerms

/-!
# Annihilators and right-factor solution spaces

Each nonzero companion combination transfers its rational-function
annihilators to the base solution. If the companions span the solution
space, the transfer applies to every nonzero solution germ. The space of
solutions of a positive-width recurrence with nonzero endpoints always
contains a nonzero germ. Together these results exclude any smaller right
factor whose solution germs lie in the given solution space.
-/

namespace BinomialPowerSums.FactorCriterion

open Filter Finset ArithmeticTransfer
open scoped BigOperators

noncomputable section

/-- The pointwise action on a sequence of an operator with rational-function
coefficients, in increasing order of shifts. -/
def applyOp {k : ℕ} (Q : Fin (k+1) → RatFunc ℂ) (v : ℕ → ℂ) (n : ℕ) : ℂ :=
  ∑ i, RatFunc.eval (RingHom.id ℂ) (n:ℂ) (Q i) * v (n+i.val)

/-- Vanishing of the operator action eventually. -/
def Ann {k : ℕ} (Q : Fin (k+1) → RatFunc ℂ) (v : ℕ → ℂ) : Prop :=
  ∀ᶠ n in atTop, applyOp Q v n = 0

/-- Changing a representative within its germ preserves annihilation. -/
theorem ann_of_eventuallyEq {k : ℕ} (Q : Fin (k+1) → RatFunc ℂ)
    {v w : ℕ → ℂ} (h : v =ᶠ[atTop] w) (hv : Ann Q v) : Ann Q w := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  filter_upwards [hv, eventually_ge_atTop N] with n hn hge
  rw [← hn]
  exact sum_congr rfl (fun i _ => congrArg (_ * ·) (hN (n+i.val) (by omega)).symm)

/-- Forming a finite linear combination commutes with passing to germs. -/
theorem germ_combo {q : ℕ} (c : Fin q → ℂ) (u : Fin q → ℕ → ℚ) :
    ∑ i, c i • ((fun n => (u i n:ℂ)) : Germ (atTop : Filter ℕ) ℂ) =
    Germ.ofFun (fun n => ∑ i, c i * (u i n : ℂ)) := by
  change ∑ i, (Germ.coeAddHom (atTop : Filter ℕ)) (c i • (fun n => (u i n:ℂ))) = _
  rw [← map_sum]
  apply congrArg (fun f : ℕ → ℂ => (Germ.ofFun f : Germ atTop ℂ))
  ext n
  simp [smul_eq_mul]

/-- Transfer for every nonzero germ in the span of the companions. -/
theorem transfer_on_span {q : ℕ}
    (f : ℕ → ℚ) (u : Fin q → ℕ → ℚ) (w : Fin q → ℕ) (d : Fin q → ℚ)
    (hw : StrictMono w) (hd : ∀ j, d j ≠ 0)
    (hres : ∀ j k, Tracks (fun p => (p : ℚ)^(w j) * u j (p+k)) (d j * f k))
    {k : ℕ} (Q : Fin (k+1) → RatFunc ℂ) {v : ℕ → ℂ}
    (hs : (v : Germ (atTop : Filter ℕ) ℂ) ∈ Submodule.span ℂ
      (Set.range (fun j => ((fun n => (u j n:ℂ)) : Germ (atTop : Filter ℕ) ℂ))))
    (hn : (v : Germ (atTop : Filter ℕ) ℂ) ≠ 0) (hv : Ann Q v) :
    Ann Q (fun n => (f n : ℂ)) := by
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hs
  have hne : ∃ j, c j ≠ 0 := by
    by_contra! h
    exact hn (by simpa [h] using hc.symm)
  have heq : Germ.ofFun (fun n => ∑ i, c i * (u i n : ℂ)) =
      (v : Germ (atTop : Filter ℕ) ℂ) := (germ_combo c u).symm.trans hc
  have ha := ann_of_eventuallyEq Q (Germ.coe_eq.mp heq).symm hv
  exact transfer_rational f u w d hw hd hres c hne Q Fin.val ha

private theorem eventually_regular {a : RatFunc ℂ} (ha : a ≠ 0) :
    ∀ᶠ n : ℕ in atTop, RatFunc.eval (RingHom.id ℂ) (n:ℂ) a ≠ 0 := by
  filter_upwards [eventually_eval_ne_zero (RatFunc.num_ne_zero ha),
    eventually_eval_ne_zero a.denom_ne_zero] with n hn hd
  exact div_ne_zero hn hd

/-- A positive-width recurrence with nonzero first and last coefficients has
a nonzero eventual solution. All poles and zeros may be discarded by
starting on a suitable tail. -/
theorem exists_nonzero_solution {m : ℕ} (Q : Fin ((m+1)+1) → RatFunc ℂ)
    (hfirst : Q 0 ≠ 0) (hlast : Q (Fin.last (m+1)) ≠ 0) :
    ∃ v : ℕ → ℂ, (v : Germ (atTop : Filter ℕ) ℂ) ≠ 0 ∧ Ann Q v := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 ((eventually_regular hfirst).and (eventually_regular hlast))
  let a (n : ℕ) (i : Fin ((m+1)+1)) := RatFunc.eval (RingHom.id ℂ) ((N+n:ℕ):ℂ) (Q i)
  let R : Recurrence.Rule ℂ (m+1) := fun n v =>
    -(∑ i : Fin (m+1), a n i.castSucc * v i) / a n (Fin.last (m+1))
  let x := Recurrence.extend R (fun _ => (1:ℂ))
  have h0 : x 0 = 1 := Recurrence.extend_initial R (fun _ => 1) 0
  have hx (n : ℕ) : ∑ i, a n i * x (n+i.val) = 0 := by
    rw [Fin.sum_univ_castSucc]
    have hs := Recurrence.extend_solves R (fun _ => (1:ℂ)) n
    change x (n+(m+1)) = -(∑ i : Fin (m+1), a n i.castSucc * x (n+i.val)) /
      a n (Fin.last (m+1)) at hs
    simp only [Fin.val_last, Fin.val_castSucc, hs]
    have hd : a n (Fin.last (m+1)) ≠ 0 := (hN _ (by omega)).2
    field_simp
    ring
  let v (k : ℕ) := x (k-N)
  have hv : Ann Q v := by
    filter_upwards [eventually_ge_atTop N] with n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    simpa [applyOp, a, v, Nat.add_assoc] using hx k
  refine ⟨v, ?_, hv⟩
  intro he
  have he' : v =ᶠ[atTop] (fun _ => (0:ℂ)) := Germ.coe_eq.mp he
  obtain ⟨M,hM⟩ := eventually_atTop.1 he'
  have htail : ∀ n ≥ M, x n = 0 := by
    intro n hn
    simpa [v] using hM (N+n) (by omega)
  have hz (k : ℕ) : ∀ n, M ≤ n+k → x n = 0 := by
    induction k with
    | zero => simpa using htail
    | succ k ih =>
      intro n hn
      have h := hx n
      rw [Fin.sum_univ_succ] at h
      have ht : ∑ i : Fin (m+1), a n i.succ * x (n+i.succ.val) = 0 := by
        apply Finset.sum_eq_zero
        intro i _
        rw [ih (n+i.succ.val) (by simp only [Fin.val_succ]; omega), mul_zero]
      have ha : a n 0 ≠ 0 := (hN _ (by omega)).1
      simpa only [ht, add_zero, Fin.val_zero, Nat.add_zero, mul_eq_zero, ha, false_or] using h
  exact one_ne_zero (h0.symm.trans (hz M 0 (by omega)))

/-- Suppose the companions span the solution germs of `L`. A positive-width
candidate right factor with nonzero endpoints that fails to annihilate `f`
has a solution outside that space. In particular minimality of the order of
`L` on `f` excludes all candidate right factors of smaller positive order. -/
theorem excludes_right_factor {q m ℓ : ℕ}
    (f : ℕ → ℚ) (u : Fin q → ℕ → ℚ) (w : Fin q → ℕ) (d : Fin q → ℚ)
    (hw : StrictMono w) (hd : ∀ j, d j ≠ 0)
    (hres : ∀ j k, Tracks (fun p => (p : ℚ)^(w j) * u j (p+k)) (d j * f k))
    (L : Fin (ℓ+1) → RatFunc ℂ)
    (hspan : ∀ v : ℕ → ℂ, Ann L v → (v : Germ (atTop : Filter ℕ) ℂ) ∈
      Submodule.span ℂ (Set.range (fun j => ((fun n => (u j n:ℂ)) : Germ (atTop : Filter ℕ) ℂ))))
    (Q : Fin ((m+1)+1) → RatFunc ℂ) (hfirst : Q 0 ≠ 0)
    (hlast : Q (Fin.last (m+1)) ≠ 0) (hf : ¬Ann Q (fun n => (f n:ℂ))) :
    ∃ v : ℕ → ℂ, Ann Q v ∧ ¬ Ann L v := by
  obtain ⟨v,hne,hv⟩ := exists_nonzero_solution Q hfirst hlast
  exact ⟨v,hv,fun h => hf (transfer_on_span f u w d hw hd hres Q (hspan v h) hne hv)⟩

end
end BinomialPowerSums.FactorCriterion
