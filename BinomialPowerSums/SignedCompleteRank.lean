import BinomialPowerSums.SignedCompleteJacobian

/-!
# From two directions to simultaneous independence

A relation of minimum degree gives a nonzero homogeneous relation of
no larger degree, by high-digit extraction. Its gradient vanishes if
the two columns at each exponent are independent. A nonconstant
relation would then have a nonzero derivative of smaller degree.
-/

namespace BinomialPowerSums.SignedComplete

open Finset MvPolynomial Coincident DigitTangent AperyConstants
open scoped PowerSeries
noncomputable section
set_option maxHeartbeats 650000

variable {ι σ : Type*} [Fintype ι] [Fintype σ]
variable {e : ι → ℕ} {w : σ → ℕ} {x : σ → ℚ⟦X⟧} {v : σ → ι × Bool → ℚ⟦X⟧}

private theorem highest (h : ∀ j, Law e (w j) (x j) (v j)) (P : MvPolynomial σ ℚ)
    (hp : aeval x P = 0) (d : ℕ) (hd : ∀ m ∈ P.support, Finsupp.weight w m ≤ d) :
    aeval x (weightedHomogeneousComponent w d P) = 0 := by
  classical
  let m := fun k : P.support ↦ monomial k.val (P.coeff k.val)
  have hsum : ∑ k : P.support, 1 * aeval x (m k) = 0 := by
    simp only [one_mul]
    rw [← map_sum,← Finset.attach_eq_univ]
    dsimp only [m]
    rw [Finset.sum_attach P.support (fun y ↦ monomial y (coeff y P)),P.as_sum.symm,hp]
  have hs := leading_sum (fun k : P.support ↦ Finsupp.weight w k.val)
    (fun k ↦ aeval x (m k)) (fun _ ↦ 1) (fun k ↦ (monomial_law h _ _).leading)
    (fun _ ↦ Filter.Eventually.of_forall (fun p _ ↦ Bounded.one p))
    hsum d (fun k _ ↦ hd _ k.property)
  have ht := extract_constants _ (fun _ : P.support ↦ 1) hs 0
  rw [weightedHomogeneousComponent_apply,map_sum,Finset.sum_filter,← Finset.sum_attach,
    Finset.attach_eq_univ]
  simpa only [PowerSeries.coeff_one,if_true,one_smul] using ht

omit [Fintype σ] in
private theorem lower_derivative {P : MvPolynomial σ ℚ} (j : σ) (h : pderiv j P ≠ 0) :
    (pderiv j P).totalDegree < P.totalDegree := by
  classical
  rw [totalDegree_eq,totalDegree_eq]
  obtain ⟨m,hm,he⟩ := Finset.exists_mem_eq_sup _ (support_nonempty.mpr h)
    (fun m ↦ Multiset.card (Finsupp.toMultiset m))
  rw [he]
  have hh : m + Finsupp.single j 1 ∈ P.support := by
    rw [mem_support_iff,coeff_pderiv] at hm
    exact mem_support_iff.mpr (left_ne_zero_of_mul hm)
  have hl := le_sup (f:=fun m ↦ Multiset.card (Finsupp.toMultiset m)) hh
  simpa only [Finsupp.toMultiset_add,Finsupp.toMultiset_single,
    Multiset.card_add,one_smul,Multiset.card_singleton,Nat.succ_le_iff] using hl

omit [Fintype σ] in
private theorem constant_of_partials (P : MvPolynomial σ ℚ)
    (h : ∀ j, pderiv j P = 0) : P = C (P.coeff 0) := by
  classical
  ext1 m
  rw [coeff_C]
  split_ifs with he
  · subst m; rfl
  obtain ⟨j,hj⟩ := Function.ne_iff.mp (show (fun i ↦ m i) ≠ (fun _ ↦ 0) from
    fun h' ↦ he (Finsupp.ext (congrFun h'.symm)))
  have hh := congrArg (coeff (m - Finsupp.single j 1)) (h j)
  rw [coeff_pderiv,coeff_zero,Finsupp.sub_add_single_one_cancel hj] at hh
  exact (mul_eq_zero.mp hh).resolve_right (by positivity)

theorem independent_of_partials (he : Function.Injective e) (hr : ∀ i,3 ≤ e i)
    (h : ∀ j, Law e (w j) (x j) (v j))
    (rank : ∀ P : MvPolynomial σ ℚ, aeval x P = 0 → direction x v P = 0 →
      (∀ j, aeval x (pderiv j P) = 0 → pderiv j P = 0) → P = 0) :
    AlgebraicIndependent ℚ x := by
  classical
  rw [algebraicIndependent_iff]
  suffices ∀ n (P : MvPolynomial σ ℚ), P.totalDegree ≤ n → aeval x P = 0 → P = 0 from
    fun P ↦ this _ P le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro P hn hp
    by_contra hne
    obtain ⟨m,hm,hmax⟩ := exists_max_image P.support (Finsupp.weight w)
      (support_nonempty.mpr hne)
    let d := Finsupp.weight w m
    let Q := weightedHomogeneousComponent w d P
    have hq : aeval x Q = 0 := highest h P hp d hmax
    have hq' : Q ≠ 0 := by
      intro hz
      have hc := congrArg (coeff m) hz
      rw [coeff_zero] at hc
      exact mem_support_iff.mp hm (by simpa [Q,coeff_weightedHomogeneousComponent,d] using hc)
    have ht := homogeneous_law h Q (weightedHomogeneousComponent_isWeightedHomogeneous d P)
    rw [hq] at ht
    have hs : Q.totalDegree ≤ n := by
      refine (totalDegree_le_of_support_subset ?_).trans hn
      intro l hl
      rw [mem_support_iff,coeff_weightedHomogeneousComponent] at hl
      split_ifs at hl
      · exact mem_support_iff.mpr hl
      · contradiction
    apply hq'
    apply rank Q hq (ht.zero_tangent he hr)
    intro j hg
    by_contra hj
    exact hj (ih _ ((lower_derivative j hj).trans_le hs) _ le_rfl hg)

theorem independent (he : Function.Injective e) (hr : ∀ i,3 ≤ e i)
    (h : ∀ j, Law e (w j) (x j) (v j))
    (rank : ∀ P : MvPolynomial σ ℚ, direction x v P = 0 →
      ∀ j, aeval x (pderiv j P) = 0) :
    AlgebraicIndependent ℚ x := by
  apply independent_of_partials he hr h
  intro Q hq hv ih
  have hc := constant_of_partials Q (fun j ↦ ih j (rank Q hv j))
  rw [hc,aeval_C] at hq
  rw [hc,(injective_iff_map_eq_zero _).mp (algebraMap ℚ ℚ⟦X⟧).injective _ hq,map_zero]

/-- The two fields of directions at one exponent. -/
def det (s a b : ℕ) :=
  euler (value s a) * marked s b - euler (value s b) * marked s a

theorem solve {A B C D x y : ℚ⟦X⟧} (h : A * D - B * C ≠ 0)
    (h₀ : y * B + x * A = 0) (h₁ : y * D + x * C = 0) : x = 0 ∧ y = 0 := by
  constructor
  · apply mul_left_cancel₀ h
    rw [mul_zero]
    linear_combination D * h₀ - B * h₁
  · apply mul_left_cancel₀ h
    rw [mul_zero]
    linear_combination A * h₁ - C * h₀

theorem paired (he : Function.Injective e) (hr : ∀ i, 3 ≤ e i)
    (d : ι × Bool → ℕ)
    (hrank : ∀ i, det (e i) (d (i,false)) (d (i,true)) ≠ 0) :
    AlgebraicIndependent ℚ (fun i : ι × Bool ↦ value (e i.1) (d i)) := by
  classical
  let x (i : ι × Bool) := value (e i.1) (d i)
  apply independent (x:=x) he hr (fun i ↦ Law.value i.1 (by have := hr i.1; omega) (d i))
  intro P h
  let g (i : ι × Bool) := aeval x (pderiv i P)
  have hh (i : ι) (k : Bool) :
      g (i,true) * (if k then marked (e i) (d (i,true)) else euler (x (i,true))) +
      g (i,false) * (if k then marked (e i) (d (i,false)) else euler (x (i,false))) = 0 := by
    have hu := congrFun h (i,k)
    rw [direction,Fintype.sum_prod_type,Finset.sum_eq_single_of_mem i (mem_univ _)] at hu
    · simpa only [Fintype.sum_bool,vector,if_true,Pi.zero_apply] using hu
    · intro j _ hj
      simp [vector,Ne.symm hj]
  rintro ⟨i,k⟩
  change g (i,k) = 0
  have hdet := hrank i
  unfold det at hdet
  have hv := solve (x:=g (i,false)) (y:=g (i,true)) hdet (hh i false) (hh i true)
  cases k
  · exact hv.1
  · exact hv.2

end
end BinomialPowerSums.SignedComplete
