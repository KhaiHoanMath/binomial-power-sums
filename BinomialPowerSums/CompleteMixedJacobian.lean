import BinomialPowerSums.CompleteMixedDirections

/-!
# Mixed relations in arbitrary weights

Separate the top weight of a polynomial of least degree, then apply
the mixed digit identities. An evaluated partial which vanishes in
this component must already be zero as a polynomial. This lets us
discard entire groups of variables without rank assumptions on the rest.
-/

namespace BinomialPowerSums.CompleteMixed

open PowerSeries Finset Filter Coincident DigitTangent
open scoped PowerSeries
noncomputable section
set_option maxHeartbeats 600000

variable {ι κ : Type*} [Fintype ι] {e : ι → Exponent}
    {t u : Slots ι → ℚ⟦X⟧} {d k : ℕ} {f g : ℚ⟦X⟧}

theorem Law.add (hf : Law e d f t) (hg : Law e d g u) : Law e d (f+g) (t+u) := by
  filter_upwards [hf,hg] with p h₁ h₂ hp
  simpa only [action,map_add,mul_add,Pi.add_apply,sum_add_distrib] using (h₁ hp).add hp (h₂ hp)

theorem Law.mul (hf : Law e d f t) (hg : Law e k g u) :
    Law e (d+k) (f*g) (fun i ↦ t i*g+f*u i) := by
  filter_upwards [hf,hg] with p h₁ h₂ hp
  have hv := (h₁ hp).mul hp (h₂ hp)
  rw [pow_add,map_mul,map_mul,mul_mul_mul_comm (C ((p:ℚ)^d))]
  convert hv using 1
  simp only [action,map_add,map_mul,mul_add,sum_add_distrib,Finset.sum_mul,Finset.mul_sum,
    mul_assoc,mul_left_comm]

theorem Law.constant (q : ℚ) : Law e 0 (C q) 0 := by
  filter_upwards [HarmonicDigits.rational_norm_le_one q] with p hh hp
  simpa only [action,Pi.zero_apply,map_zero,mul_zero,sum_const_zero,pow_zero,map_one,
    one_mul,expand_C] using Approx.exact (Bounded.constant q (hh hp))

theorem Law.one : Law e 0 1 0 := by simpa using Law.constant (e:=e) 1

theorem Law.zero (d : ℕ) : Law e d 0 0 := by
  filter_upwards with p hp
  simpa only [action,Pi.zero_apply,map_zero,mul_zero,sum_const_zero] using Approx.exact (Bounded.zero p)

theorem Law.sum (s : Finset κ) (F : κ → ℚ⟦X⟧) (T : κ → Slots ι → ℚ⟦X⟧)
    (h : ∀ i ∈ s, Law e d (F i) (T i)) :
    Law e d (∑ i ∈ s,F i) (∑ i ∈ s,T i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Law.zero (e:=e) d)
  | insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (h i (mem_insert_self ..)).add (ih fun j hj ↦ h j (mem_insert_of_mem hj))

theorem Law.pow (h : Law e d f t) (k : ℕ) :
    Law e (d*k) (f^k) (fun i ↦ k*f^(k-1)*t i) := by
  induction k with
  | zero =>
    simpa only [Nat.mul_zero,pow_zero,Nat.cast_zero,zero_mul,Pi.zero_def]
      using (Law.one (e:=e))
  | succ k ih =>
    rw [Nat.mul_succ,pow_succ]
    convert ih.mul h using 1
    funext i
    cases k with
    | zero => simp
    | succ k =>
      simp only [Nat.succ_sub_one,Nat.cast_succ,pow_succ]
      ring


section Polynomial

open MvPolynomial
variable {σ : Type*} [Fintype σ]
variable {w : σ → ℕ} {x : σ → ℚ⟦X⟧} {v : σ → Slots ι → ℚ⟦X⟧}

omit [Fintype ι] in
private theorem direction_mul (P Q : MvPolynomial σ ℚ) :
    direction x v (P*Q) =
      fun i ↦ direction x v P i * aeval x Q + aeval x P * direction x v Q i := by
  funext i
  simp only [direction, pderiv_mul, map_add, map_mul, add_mul, sum_add_distrib,
    Finset.sum_mul, Finset.mul_sum]
  congr 1 <;> apply sum_congr rfl <;> intro j _ <;> ring

omit [Fintype ι] in
private theorem direction_pow (P : MvPolynomial σ ℚ) (n : ℕ) :
    direction x v (P^n) = fun i ↦ n * aeval x P ^ (n-1) * direction x v P i := by
  funext i
  simp only [direction, pderiv_pow, map_mul, map_pow, map_natCast, Finset.mul_sum, mul_assoc]

omit [Fintype ι] in
private theorem direction_X (j : σ) : direction x v (MvPolynomial.X j) = v j := by
  classical
  funext i
  unfold direction
  rw [sum_eq_single_of_mem j (mem_univ _),pderiv_X_self,map_one,one_mul]
  intro k _ hkj
  rw [pderiv_X_of_ne hkj.symm,map_zero,zero_mul]

omit [Fintype ι] in
private theorem direction_C (q : ℚ) : direction x v (MvPolynomial.C q) = 0 := by
  funext i
  simp [direction]

theorem monomial_law (h : ∀ j, Law e (w j) (x j) (v j)) (m : σ →₀ ℕ) (q : ℚ) :
    Law e (Finsupp.weight w m) (aeval x (monomial m q))
      (direction x v (monomial m q)) := by
  induction m using Finsupp.induction with
  | zero =>
    rw [map_zero, ← MvPolynomial.C_apply, direction_C, aeval_C]
    exact Law.constant q
  | @single_add j a m _ _ ih =>
    rw [add_comm, monomial_add_single, map_add, Finsupp.weight_single, smul_eq_mul,
      mul_comm a, map_mul, map_pow, aeval_X, direction_mul, direction_pow, direction_X,
      map_pow, aeval_X]
    exact ih.mul ((h j).pow a)

omit [Fintype ι] in
private theorem direction_sum {κ : Type*} (s : Finset κ) (F : κ → MvPolynomial σ ℚ) :
    direction x v (∑ k ∈ s, F k) = ∑ k ∈ s,direction x v (F k) := by
  funext i
  simp only [direction,map_sum,Finset.sum_mul,Finset.sum_apply]
  rw [sum_comm]

theorem homogeneous_law (h : ∀ j, Law e (w j) (x j) (v j)) {d : ℕ}
    (P : MvPolynomial σ ℚ) (hd : P.IsWeightedHomogeneous w d) :
    Law e d (aeval x P) (direction x v P) := by
  rw [P.as_sum, map_sum, direction_sum]
  apply Law.sum
  intro m hm
  rw [← hd (mem_support_iff.mp hm)]
  exact monomial_law h m _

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

theorem independent_of_partials (he : Function.Injective e)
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
    apply rank Q hq (ht.zero_tangent he)
    intro j hg
    by_contra hj
    exact hj (ih _ ((lower_derivative j hj).trans_le hs) _ le_rfl hg)

end Polynomial
end
end BinomialPowerSums.CompleteMixed
