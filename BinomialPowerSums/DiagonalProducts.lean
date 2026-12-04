import BinomialPowerSums.RationalDiagonals

/-! # Products of independent coefficient sequences -/

namespace BinomialPowerSums.RationalDiagonals

open MvPowerSeries Finset

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Multivariate series whose coefficient is a product over the coordinates. -/
def separated (f : ι → ℕ → ℚ) : MvPowerSeries ι ℚ := fun d => ∏ i, f i (d i)

private def shift (f : ℕ → ℚ) (m : ℕ) : ℚ := if m = 0 then 0 else f (m-1)

private theorem coeff_separated_update (f : ι → ℕ → ℚ) (i : ι) (g : ℕ → ℚ) (d : ι →₀ ℕ) :
    coeff d (separated (Function.update f i g)) =
      (∏ j ∈ univ.erase i, f j (d j)) * g (d i) := by
  change (∏ j, Function.update f i g j (d j)) = _
  rw [← prod_erase_mul univ _ (mem_univ i), Function.update_self]
  apply congrArg (· * g (d i))
  apply prod_congr rfl
  intro j hj
  simp [Function.update_of_ne (mem_erase.mp hj).1]

private theorem coeff_X_separated (f : ι → ℕ → ℚ) (i : ι) (d : ι →₀ ℕ) :
    coeff d (X i * separated f) = (∏ j ∈ univ.erase i, f j (d j)) * shift (f i) (d i) := by
  rw [X_def, coeff_monomial_mul]
  have hs : Finsupp.single i 1 ≤ d ↔ 1 ≤ d i := by
    constructor
    · intro h
      simpa using h i
    · intro h j
      by_cases hj : j = i <;> simp [hj, h]
  by_cases h : 1 ≤ d i
  · rw [if_pos (hs.mpr h), one_mul]
    let d' := d - Finsupp.single i 1
    change (∏ j, f j (d' j)) = _
    rw [← prod_erase_mul univ _ (mem_univ i)]
    have hme : d' i = d i-1 := by simp [d']
    rw [hme]
    simp only [shift, if_neg (by omega : d i ≠ 0)]
    apply congrArg (· * f i (d i-1))
    apply prod_congr rfl
    intro j hj
    simp [d', (mem_erase.mp hj).1.symm]
  · rw [if_neg (hs.not.mpr h)]
    simp [show d i = 0 by omega, shift]

private theorem step_X (f : ι → ℕ → ℚ) (i : ι) :
    X i * separated f = separated (Function.update f i (shift (f i))) := by
  ext d
  rw [coeff_X_separated, coeff_separated_update]

private theorem step_sub (f : ι → ℕ → ℚ) (i : ι) :
    (1-X i) * separated f = separated (Function.update f i (fun n => f i n - shift (f i) n)) := by
  ext d
  rw [sub_mul, one_mul, map_sub, coeff_X_separated, coeff_separated_update, mul_sub]
  have h := coeff_separated_update f i (f i) d
  simpa only [Function.update_eq_self] using congrArg (· - (∏ j ∈ univ.erase i, f j (d j)) * shift (f i) (d i)) h

/-- Multiplying by one linear factor in each variable applies the corresponding
one-variable difference or shift to each of the independent factors. -/
theorem product_separated (b : Bool) (f : ι → ℕ → ℚ) :
    (∏ i, (if b then 1-X i else X i : MvPowerSeries ι ℚ)) * separated f =
      separated (fun i n => if b then f i n - shift (f i) n else shift (f i) n) := by
  let T (g : ℕ → ℚ) := fun n => if b then g n - shift g n else shift g n
  have h (s : Finset ι) : (∏ i ∈ s, (if b then 1-X i else X i : MvPowerSeries ι ℚ)) * separated f =
      separated (fun i => if i ∈ s then T (f i) else f i) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [prod_insert hi, mul_assoc, ih]
      let g := fun j => if j ∈ s then T (f j) else f j
      have hstep : (if b then 1-X i else X i : MvPowerSeries ι ℚ) * separated g =
          separated (Function.update g i (T (g i))) := by
        cases b <;> first | exact step_X g i | exact step_sub g i
      rw [show separated (fun j => if j ∈ s then T (f j) else f j) = separated g from rfl, hstep]
      apply congrArg separated
      funext j
      by_cases hji : j = i <;> simp [hji, Function.update_of_ne, g, hi]
  simpa [T] using h univ

/-- An independent binomial-column product in all variables. -/
def column (k : ℕ) : MvPowerSeries ι ℚ := separated fun _ n => n.choose k

theorem column_succ (k : ℕ) :
    (∏ i, (1-X i : MvPowerSeries ι ℚ)) * column (k+1) = (∏ i, X i) * column k := by
  rw [column, column]
  have ha := product_separated (ι := ι) true (fun _ n => (n.choose (k+1) : ℚ))
  have hb := product_separated (ι := ι) false (fun _ n => (n.choose k : ℚ))
  simp only [if_true, Bool.false_eq_true, if_false] at ha hb
  rw [ha, hb]
  apply congrArg separated
  funext i n
  cases n with
  | zero => simp [shift]
  | succ n => simp [shift, Nat.choose_succ_succ]

theorem column_zero :
    (∏ i, (1-X i : MvPowerSeries ι ℚ)) * column 0 = 1 := by
  have h := product_separated (ι := ι) true (fun _ n => (n.choose 0 : ℚ))
  simp only [if_true] at h
  rw [column, h]
  ext d
  change (∏ i : ι, (((d i).choose 0 : ℚ) - shift (fun n => (n.choose 0 : ℚ)) (d i))) = coeff d 1
  by_cases hd : d = 0
  · subst d; simp [shift]
  · have hh : ∃ j, d j ≠ 0 := by simpa [Finsupp.ext_iff] using hd
    obtain ⟨j, hj⟩ := hh
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [shift, hj])]
    simp [coeff_one, hd]

end

end BinomialPowerSums.RationalDiagonals
