module

public import BinomialPowerSums.SeedFactorialContinuation
public import Mathlib.Algebra.Polynomial.Roots

/-! # Indicial bounds for the full logarithmic solution space

A nonzero polynomial-coefficient Euler operator has at most its order
many independent solutions in K[log x][[x]]. Its first nonzero row q
gives a finer bound. At a natural exponent n the only free data are
the coefficients of log degrees below the multiplicity of n as a root
of q. We retain these jets at every natural root and prove uniqueness
by induction on n, without imposing a uniform bound on log degrees.
-/

@[expose] public section

namespace BinomialPowerSums.SeedIndicialBound

open SeedFactorialContinuation Polynomial
noncomputable section

variable {K : Type*} [Field K] {d m : ℕ} {Q : Fin (d+1) → K[X]}

/-- All logarithmic solutions of the given Euler operator. -/
def solutionSpace (Q : Fin (d+1) → K[X]) : Submodule K (LogSeries K) where
  carrier := {f | applyOperator Q f = 0}
  zero_mem' := by
    change applyOperator Q 0 = 0
    funext n
    simp [applyOperator,shift,eulerAction]
  add_mem' := by
    intro f g hf hg
    change applyOperator Q f = 0 at hf
    change applyOperator Q g = 0 at hg
    change applyOperator Q (f+g) = 0
    have he : applyOperator Q (f+g) = applyOperator Q f + applyOperator Q g := by
      funext n
      simp only [applyOperator,Pi.add_apply,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : i.val ≤ n <;> simp [shift,hi,eulerAction]
    rw [he,hf,hg,zero_add]
  smul_mem' := by
    intro a f hf
    change applyOperator Q f = 0 at hf
    change applyOperator Q (a • f) = 0
    have he : applyOperator Q (a • f) = a • applyOperator Q f := by
      funext n
      simp only [applyOperator,Pi.smul_apply,Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : i.val ≤ n <;> simp [shift,hi,eulerAction]
    rw [he,hf,smul_zero]

@[simp] theorem mem_solutionSpace {f : LogSeries K} :
    f ∈ solutionSpace Q ↔ applyOperator Q f = 0 := Iff.rfl

/-- The shifted indicial action has the same kernel as a pure derivative. -/
theorem indicial_kernel {q : K[X]} (hq : q ≠ 0) (a : K) (p : K[X]) :
    action (q.comp (X + C a)) p = 0 ↔ derivative^[rootMultiplicity a q] p = 0 := by
  obtain ⟨r,he,hr⟩ := q.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hq a
  have hr0 : (r.comp (X + C a)).coeff 0 ≠ 0 := by
    rw [coeff_zero_eq_eval_zero,eval_comp,eval_add,eval_X,eval_C,zero_add]
    exact fun h => hr (dvd_iff_isRoot.mpr h)
  have hq' : q.comp (X + C a) = r.comp (X + C a) * X ^ rootMultiplicity a q := by
    conv_lhs => rw [he,mul_comp,pow_comp,sub_comp,X_comp,C_comp,add_sub_cancel_right,mul_comm]
  rw [hq',action_mul,action_X_pow]
  exact map_eq_zero_iff _ (action_injective _ hr0)

/-- When lower coefficients vanish, just one row contributes to the
coefficient at n plus the first nonzero operator index. -/
theorem first_row {k : Fin (d+1)} (hk : ∀ i < k, Q i = 0)
    {f : LogSeries K} (hf : applyOperator Q f = 0)
    (n : ℕ) (h : ∀ j < n, f j = 0) :
    action ((Q k).comp (X + C (n : K))) (f n) = 0 := by
  have he := congrFun hf (n+k.val)
  rw [applyOperator,Finset.sum_eq_single k] at he
  · simpa only [shift,if_pos (Nat.le_add_left k.val n),eulerAction,
      Nat.add_sub_cancel,Pi.zero_apply] using he
  · intro i _ hi
    rcases lt_or_gt_of_ne hi with hlt | hgt
    · simp [hk i hlt,shift,eulerAction,action]
    · by_cases he' : i.val ≤ n+k.val
      · rw [shift,if_pos he',eulerAction,h _ (by omega),map_zero]
      · rw [shift,if_neg he']
  · simp

variable [CharZero K]

/-- The restriction to the indicial jets is injective. -/
theorem zero_of_jets {k : Fin (d+1)} (hne : Q k ≠ 0) (hk : ∀ i < k, Q i = 0)
    {f : LogSeries K} (hf : applyOperator Q f = 0)
    (hj : ∀ n : ℕ, ∀ i < rootMultiplicity (n : K) (Q k), (f n).coeff i = 0) :
    f = 0 := by
  funext n
  change f n = 0
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hder := (indicial_kernel hne (n : K) (f n)).mp (first_row hk hf n ih)
    rcases (iterate_derivative_zero_iff _ _).mp hder with he | hd
    · exact he
    · exact leadingCoeff_eq_zero.mp (hj n (f n).natDegree hd)

section Coordinates

variable [DecidableEq K]

private abbrev Jets (q : K[X]) :=
  Σ a : ↥q.roots.toFinset, Fin (rootMultiplicity a.val q)

omit [CharZero K] in
private theorem card_jets (q : K[X]) : Fintype.card (Jets q) = q.roots.card := by
  unfold Jets
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin,← count_roots]
  rw [Finset.sum_coe_sort q.roots.toFinset (fun a => q.roots.count a)]
  exact Multiset.toFinset_sum_count_eq q.roots

private def jetMap (Q : Fin (d+1) → K[X]) (k : Fin (d+1)) :
    solutionSpace Q →ₗ[K] (Jets (Q k) → K) where
  toFun f j := (f.val (Function.invFun (Nat.cast : ℕ → K) j.1.val)).coeff j.2.val
  map_add' f g := by funext j; simp
  map_smul' a f := by funext j; simp

private theorem jetMap_injective {k : Fin (d+1)} (hne : Q k ≠ 0)
    (hk : ∀ i < k, Q i = 0) : Function.Injective (jetMap Q k) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro f hf
  apply Subtype.ext
  apply zero_of_jets hne hk f.property
  intro n i hi
  have hroot : (n : K) ∈ (Q k).roots.toFinset := by
    rw [Multiset.mem_toFinset,mem_roots',← rootMultiplicity_pos']
    exact Nat.zero_lt_of_lt hi
  have he := congrFun hf ⟨⟨(n : K),hroot⟩,⟨i,hi⟩⟩
  change (f.val (Function.invFun (Nat.cast : ℕ → K) (n : K))).coeff i = 0 at he
  rwa [Function.leftInverse_invFun (Nat.cast_injective (R := K)) n] at he

end Coordinates

/-- A fine bound counting roots with multiplicity of the first nonzero
row. Only natural roots enter the injectivity argument. -/
theorem first_row_bound {k : Fin (d+1)} (hne : Q k ≠ 0) (hk : ∀ i < k, Q i = 0) :
    FiniteDimensional K (solutionSpace Q) ∧
      Module.finrank K (solutionSpace Q) ≤ (Q k).roots.card := by
  classical
  have hi := jetMap_injective hne hk
  refine ⟨FiniteDimensional.of_injective (jetMap Q k) hi,?_⟩
  simpa only [Module.finrank_pi,card_jets] using LinearMap.finrank_le_finrank_of_injective hi

/-- A nonzero Euler operator of order at most m admits at most m
independent logarithmic solutions. -/
theorem dimension_bound (hne : Q ≠ 0) (ho : ∀ j, (Q j).natDegree ≤ m) :
    FiniteDimensional K (solutionSpace Q) ∧ Module.finrank K (solutionSpace Q) ≤ m := by
  classical
  let s := Finset.univ.filter (fun i => Q i ≠ 0)
  have hs : s.Nonempty := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
    exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  let k := s.min' hs
  have hk : Q k ≠ 0 := (Finset.mem_filter.mp (s.min'_mem hs)).2
  have hmin (i) (hi : i < k) : Q i = 0 := by
    by_contra h
    exact hi.not_ge (Finset.min'_le s i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))
  obtain ⟨hfd,hb⟩ := first_row_bound hk hmin
  exact ⟨hfd,hb.trans ((Polynomial.card_roots' _).trans (ho k))⟩

/-- A full-dimensional family of solutions exhausts the solution space. -/
theorem eq_of_le {W : Submodule K (LogSeries K)} (hne : Q ≠ 0)
    (ho : ∀ j, (Q j).natDegree ≤ m) (h : W ≤ solutionSpace Q)
    (hr : Module.finrank K W = m) : W = solutionSpace Q := by
  obtain ⟨hfd,hb⟩ := dimension_bound hne ho
  exact Submodule.eq_of_le_of_finrank_le h (hb.trans_eq hr.symm)

/-- On attaining the indicial bound, every prescribed list of initial
jets occurs. In particular a coefficient identically zero on the
solution space bounds the corresponding multiplicity. -/
theorem multiplicity_le_of_full {n i : ℕ}
    (hne : Q 0 ≠ 0) (ho : (Q 0).natDegree ≤ m)
    (hd : m ≤ Module.finrank K (solutionSpace Q))
    (hz : ∀ f ∈ solutionSpace Q, (f n).coeff i = 0) :
    rootMultiplicity (n:K) (Q 0) ≤ i := by
  classical
  have hi := jetMap_injective (Q := Q) hne (by simp)
  have : FiniteDimensional K (solutionSpace Q) := FiniteDimensional.of_injective (jetMap Q 0) hi
  have he : Module.finrank K (solutionSpace Q) = Module.finrank K (Jets (Q 0) → K) := by
    refine le_antisymm (LinearMap.finrank_le_finrank_of_injective hi) ?_
    rw [Module.finrank_pi,card_jets]
    exact ((Polynomial.card_roots' _).trans ho).trans hd
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).mp hi
  obtain ⟨f,hf⟩ := hs (fun _ => 1)
  by_contra! hlt
  have hroot : (n : K) ∈ (Q 0).roots.toFinset := by
    rw [Multiset.mem_toFinset,mem_roots',← rootMultiplicity_pos']
    exact Nat.zero_lt_of_lt hlt
  have hv := congrFun hf ⟨⟨(n : K),hroot⟩,⟨i,hlt⟩⟩
  change (f.val (Function.invFun (Nat.cast : ℕ → K) (n : K))).coeff i = 1 at hv
  rw [Function.leftInverse_invFun (Nat.cast_injective (R := K)) n,hz _ f.prop] at hv
  exact zero_ne_one hv

end
end BinomialPowerSums.SeedIndicialBound
