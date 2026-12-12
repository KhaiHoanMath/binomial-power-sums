import BinomialPowerSums.PositiveProductMinors
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith

/-! # Separation by mixed moments

We use two evaluation determinants on the same product space. The first
has zero entries outside its two diagonal blocks. The second evaluates
monomials at the two families of nodes. Their product has a fixed sign
because sorting the variables within each block permutes both determinants
in exactly the same way.
-/

namespace BinomialPowerSums.MixedMoments

open Finset Matrix MeasureTheory

noncomputable section

section Integration

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Column `j` is evaluated at the variable `x j`. -/
def evaluation (F : ι → ι → ℝ → ℝ) (x : ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ F i j (x j)

private theorem integral_evaluation (μ : Measure ℝ) [SigmaFinite μ]
    (F : ι → ι → ℝ → ℝ) (h : ∀ i j, Integrable (F i j) μ) :
    Integrable (fun x ↦ (evaluation F x).det) (Measure.pi fun _ ↦ μ) ∧
    (∫ x, (evaluation F x).det ∂(Measure.pi fun _ ↦ μ)) =
      (Matrix.of fun i j ↦ ∫ y, F i j y ∂μ).det := by
  let f (σ : Equiv.Perm ι) (x : ι → ℝ) :=
    ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, F (σ i) i (x i)
  have hf (σ : Equiv.Perm ι) : Integrable (f σ) (Measure.pi fun _ ↦ μ) :=
    (Integrable.fintype_prod (f := fun i ↦ F (σ i) i) (fun i ↦ h _ _)).const_mul _
  have he (x : ι → ℝ) : (evaluation F x).det = ∑ σ, f σ x := det_apply' _
  simp_rw [he]
  refine ⟨integrable_finsetSum _ (fun i _ ↦ hf i),?_⟩
  rw [integral_finsetSum _ (fun i _ ↦ hf i), det_apply']
  refine sum_congr rfl fun σ _ ↦ ?_
  unfold f
  rw [integral_const_mul, integral_fintype_prod_eq_prod (fun i ↦ F (σ i) i)]
  rfl

/-- A finite product integral version of the two-determinant expansion.
The columns may use different functions. Only the pairwise products have
to be integrable. -/
theorem integral_two_determinants (μ : Measure ℝ) [SigmaFinite μ]
    (F G : ι → ι → ℝ → ℝ)
    (h : ∀ a i j, Integrable (fun y ↦ F a j y * G i j y) μ) :
    Integrable (fun x ↦ (evaluation F x).det * (evaluation G x).det)
      (Measure.pi fun _ ↦ μ) ∧
    (∫ x, (evaluation F x).det * (evaluation G x).det ∂(Measure.pi fun _ ↦ μ)) =
      ∑ σ : Equiv.Perm ι, ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        (Matrix.of fun i j ↦ ∫ y, F (σ j) j y * G i j y ∂μ).det := by
  let H (σ : Equiv.Perm ι) (i j : ι) (y : ℝ) := F (σ j) j y * G i j y
  let f (σ : Equiv.Perm ι) (x : ι → ℝ) :=
    ((Equiv.Perm.sign σ : ℤ) : ℝ) * (evaluation (H σ) x).det
  have hh (σ : Equiv.Perm ι) := integral_evaluation μ (H σ) (fun i j ↦ h _ i j)
  have hf (σ : Equiv.Perm ι) : Integrable (f σ) (Measure.pi fun _ ↦ μ) :=
    (hh σ).1.const_mul _
  have he (x : ι → ℝ) : (evaluation F x).det * (evaluation G x).det = ∑ σ, f σ x := by
    rw [det_apply',sum_mul]
    refine sum_congr rfl fun σ _ ↦ ?_
    unfold f
    rw [mul_assoc, ← det_mul_row (fun j ↦ (evaluation F x) (σ j) j) (evaluation G x)]
    rfl
  simp_rw [he]
  refine ⟨integrable_finsetSum _ (fun i _ ↦ hf i),?_⟩
  rw [integral_finsetSum _ (fun i _ ↦ hf i)]
  refine sum_congr rfl fun σ _ ↦ ?_
  unfold f
  rw [integral_const_mul,(hh σ).2]

end Integration

/-- Two disjoint, strictly monotone branches, with the orientation arising
from the even and odd lines of the contour argument. -/
structure Branches (u v : ℝ → ℝ) : Prop where
  left : StrictAntiOn u (Set.Ioi 0)
  right : StrictMonoOn v (Set.Ioi 0)
  separated : ∀ x y, 0 < x → 0 < y → v y < u x

/-- Strict positivity on every ordered tuple, including the empty tuple. -/
def StrictSystem {m : ℕ} (A : Fin m → ℝ → ℝ) : Prop :=
  ∀ z : Fin m → ℝ, (∀ i, 0 < z i) → StrictMono z →
    0 < (Matrix.of fun i j ↦ A i (z j)).det

abbrev Index (m n : ℕ) := Fin m ⊕ Fin n

variable {m n : ℕ}

/-- The branch chosen by each row index. -/
def node (u v : ℝ → ℝ) : Index m n → ℝ → ℝ :=
  Sum.elim (fun _ ↦ u) (fun _ ↦ v)

/-- The real mixed moments with rows grouped by parity and columns indexed
by their powers via `finSumFinEquiv`. -/
def momentMatrix (A : Fin m → ℝ → ℝ) (B : Fin n → ℝ → ℝ) (u v : ℝ → ℝ) :
    Matrix (Index m n) (Index m n) ℝ :=
  Matrix.of fun i j ↦ ∫ y in Set.Ioi (0:ℝ),
    Sum.elim A B i y * node u v i y ^ (finSumFinEquiv j).val

private def block (A : Fin m → ℝ → ℝ) (B : Fin n → ℝ → ℝ) :
    Index m n → Index m n → ℝ → ℝ
  | .inl i, .inl _ => A i
  | .inr i, .inr _ => B i
  | _, _ => fun _ ↦ 0

private def powers (u v : ℝ → ℝ) (i j : Index m n) (y : ℝ) :=
  node u v j y ^ (finSumFinEquiv i).val

private def density (A : Fin m → ℝ → ℝ) (B : Fin n → ℝ → ℝ) (u v : ℝ → ℝ)
    (x : Index m n → ℝ) : ℝ :=
  (evaluation (block A B) x).det * (evaluation (powers u v) x).det

private def Ordered (x : Index m n → ℝ) : Prop :=
  (∀ i, 0 < x i) ∧ StrictMono (fun i ↦ x (.inl i)) ∧ StrictMono (fun j ↦ x (.inr j))

private theorem block_det (A : Fin m → ℝ → ℝ) (B : Fin n → ℝ → ℝ)
    (x : Index m n → ℝ) :
    (evaluation (block A B) x).det =
      (Matrix.of fun i j ↦ A i (x (.inl j))).det * (Matrix.of fun i j ↦ B i (x (.inr j))).det := by
  let C := Matrix.of fun i j ↦ A i (x (.inl j))
  let D := Matrix.of fun i j ↦ B i (x (.inr j))
  have he : evaluation (block A B) x = Matrix.fromBlocks C 0 0 D := by
    ext i j
    cases i <;> cases j <;> rfl
  rw [he,det_fromBlocks_zero₂₁]

private theorem block_pos {A : Fin m → ℝ → ℝ} {B : Fin n → ℝ → ℝ}
    (ha : StrictSystem A) (hb : StrictSystem B) {x : Index m n → ℝ} (hx : Ordered x) :
    0 < (evaluation (block A B) x).det := by
  rw [block_det]
  exact mul_pos (ha _ (fun i ↦ hx.1 (.inl i)) hx.2.1) (hb _ (fun j ↦ hx.1 (.inr j)) hx.2.2)

private theorem power_det (u v : ℝ → ℝ) (x : Index m n → ℝ) :
    (evaluation (powers u v) x).det =
      ∏ i : Fin (m+n), ∏ j ∈ Ioi i,
        (node u v (finSumFinEquiv.symm j) (x (finSumFinEquiv.symm j)) -
         node u v (finSumFinEquiv.symm i) (x (finSumFinEquiv.symm i))) := by
  let e : Index m n ≃ Fin (m+n) := finSumFinEquiv
  let z i := node u v (e.symm i) (x (e.symm i))
  have he : (evaluation (powers u v) x).transpose = (vandermonde z).submatrix e e := by
    ext i j
    simp [z,e,evaluation,powers,vandermonde_apply]
  rw [← det_transpose, he, det_submatrix_equiv_self, det_vandermonde]

private theorem same_orientation {u v : ℝ → ℝ} (hu : Branches u v)
    {x y : Index m n → ℝ} (hx : Ordered x) (hy : Ordered y)
    (i j : Index m n) (h : i ≠ j) :
    0 < (node u v j (x j) - node u v i (x i)) * (node u v j (y j) - node u v i (y i)) := by
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      rcases lt_or_gt_of_ne (show i ≠ j from fun e ↦ h (congrArg Sum.inl e)) with h | h
      · exact mul_pos_of_neg_of_neg
          (sub_neg.mpr (hu.left (hx.1 _) (hx.1 _) (hx.2.1 h)))
          (sub_neg.mpr (hu.left (hy.1 _) (hy.1 _) (hy.2.1 h)))
      · exact mul_pos (sub_pos.mpr (hu.left (hx.1 _) (hx.1 _) (hx.2.1 h)))
          (sub_pos.mpr (hu.left (hy.1 _) (hy.1 _) (hy.2.1 h)))
    | inr j =>
      exact mul_pos_of_neg_of_neg
        (sub_neg.mpr (hu.separated _ _ (hx.1 _) (hx.1 _)))
        (sub_neg.mpr (hu.separated _ _ (hy.1 _) (hy.1 _)))
  | inr i =>
    cases j with
    | inl j =>
      exact mul_pos (sub_pos.mpr (hu.separated _ _ (hx.1 _) (hx.1 _)))
        (sub_pos.mpr (hu.separated _ _ (hy.1 _) (hy.1 _)))
    | inr j =>
      rcases lt_or_gt_of_ne (show i ≠ j from fun e ↦ h (congrArg Sum.inr e)) with h | h
      · exact mul_pos (sub_pos.mpr (hu.right (hx.1 _) (hx.1 _) (hx.2.2 h)))
          (sub_pos.mpr (hu.right (hy.1 _) (hy.1 _) (hy.2.2 h)))
      · exact mul_pos_of_neg_of_neg
          (sub_neg.mpr (hu.right (hx.1 _) (hx.1 _) (hx.2.2 h)))
          (sub_neg.mpr (hu.right (hy.1 _) (hy.1 _) (hy.2.2 h)))

private theorem density_pos {A : Fin m → ℝ → ℝ} {B : Fin n → ℝ → ℝ} {u v : ℝ → ℝ}
    (ha : StrictSystem A) (hb : StrictSystem B) (hu : Branches u v)
    {x y : Index m n → ℝ} (hx : Ordered x) (hy : Ordered y) :
    0 < density A B u v x * density A B u v y := by
  rw [density, density, mul_mul_mul_comm]
  refine mul_pos (mul_pos (block_pos ha hb hx) (block_pos ha hb hy)) ?_
  rw [power_det,power_det,← prod_mul_distrib]
  apply prod_pos
  intro i _
  rw [← prod_mul_distrib]
  apply prod_pos
  intro j hj
  exact same_orientation hu hx hy _ _ (finSumFinEquiv.symm.injective.ne (mem_Ioi.mp hj).ne)

private theorem density_permute (A : Fin m → ℝ → ℝ) (B : Fin n → ℝ → ℝ)
    (u v : ℝ → ℝ) (x : Index m n → ℝ) (σ : Equiv.Perm (Fin m)) (τ : Equiv.Perm (Fin n)) :
    density A B u v (x ∘ Equiv.sumCongr σ τ) = density A B u v x := by
  let e := Equiv.sumCongr σ τ
  have hf : evaluation (block A B) (x ∘ e) = (evaluation (block A B) x).submatrix id e := by
    ext i j
    cases i <;> cases j <;> rfl
  have hg : evaluation (powers u v) (x ∘ e) = (evaluation (powers u v) x).submatrix id e := by
    ext i j
    cases j <;> rfl
  rw [density,density,hf,hg,det_permute',det_permute',mul_mul_mul_comm]
  rw [← Int.cast_mul, Int.units_coe_mul_self, Int.cast_one, one_mul]

private theorem density_nonneg {A : Fin m → ℝ → ℝ} {B : Fin n → ℝ → ℝ} {u v : ℝ → ℝ}
    (ha : StrictSystem A) (hb : StrictSystem B) (hu : Branches u v)
    {x y : Index m n → ℝ} (hx : Ordered x) (hy : ∀ i, 0 < y i) :
    0 ≤ density A B u v x * density A B u v y := by
  let l := fun i ↦ y (.inl i)
  let r := fun i ↦ y (.inr i)
  by_cases hl : Function.Injective l
  · by_cases hr : Function.Injective r
    · rw [← density_permute A B u v y (Tuple.sort l) (Tuple.sort r)]
      exact (density_pos ha hb hu hx (y := y ∘ Equiv.sumCongr (Tuple.sort l) (Tuple.sort r))
        ⟨fun _ ↦ hy _,
        (Tuple.monotone_sort l).strictMono_of_injective (hl.comp (Tuple.sort l).injective),
        (Tuple.monotone_sort r).strictMono_of_injective (hr.comp (Tuple.sort r).injective)⟩).le
    · obtain ⟨i,j,hij,hn⟩ := Function.not_injective_iff.mp hr
      have hz : (Matrix.of fun i j ↦ B i (r j)).det = 0 :=
        Matrix.det_zero_of_column_eq hn (fun k ↦ congrArg (B k) hij)
      rw [density,density,block_det _ _ y,hz,mul_zero,zero_mul,mul_zero]
  · obtain ⟨i,j,hij,hn⟩ := Function.not_injective_iff.mp hl
    have hz : (Matrix.of fun i j ↦ A i (l j)).det = 0 :=
      Matrix.det_zero_of_column_eq hn (fun k ↦ congrArg (A k) hij)
    rw [density,density,block_det _ _ y,hz,zero_mul,zero_mul,mul_zero]

private abbrev positiveHalf : Measure ℝ := volume.restrict (Set.Ioi 0)

private theorem ae_positive {ι : Type} [Fintype ι] :
    ∀ᵐ x : ι → ℝ ∂(Measure.pi fun _ ↦ positiveHalf), ∀ i, 0 < x i := by
  refine Filter.eventually_all.mpr fun i ↦ ?_
  exact (Measure.tendsto_eval_ae_ae (μ := fun _ : ι ↦ positiveHalf) (i := i)).eventually
    (ae_restrict_mem measurableSet_Ioi)

/-- The ordered configurations have positive product measure. The boxes
for the two groups may overlap as their images lie in disjoint ranges. -/
private theorem ordered_measure_pos :
    0 < (Measure.pi fun _ : Index m n ↦ positiveHalf) {x | Ordered x} := by
  let t : Index m n → ℝ := Sum.elim (fun i ↦ (i.val:ℝ)+1) (fun j ↦ (j.val:ℝ)+1)
  let S := fun i ↦ Set.Ioo (t i) (t i + 1)
  have ht (i) : 0 < t i := by cases i <;> simp [t] <;> positivity
  have hb : 0 < (Measure.pi fun _ ↦ positiveHalf) (Set.univ.pi S) := by
    rw [Measure.pi_pi]
    refine pos_iff_ne_zero.mpr (prod_ne_zero_iff.mpr fun i _ ↦ ?_)
    have he : S i ⊆ Set.Ioi 0 := fun _ h ↦ (ht i).trans h.1
    rw [positiveHalf, Measure.restrict_apply measurableSet_Ioo, Set.inter_eq_left.mpr he]
    exact (isOpen_Ioo.measure_pos volume (Set.nonempty_Ioo.mpr (by linarith))).ne'
  apply hb.trans_le
  apply measure_mono
  intro x hx
  have h (i) : t i < x i ∧ x i < t i + 1 := hx i (Set.mem_univ _)
  refine ⟨fun i ↦ (ht i).trans (h i).1,?_,?_⟩
  · intro i j hij
    apply ((h (.inl i)).2.trans_le _).trans (h (.inl j)).1
    change (i.val:ℝ)+1+1 ≤ (j.val:ℝ)+1
    exact add_le_add_left (by exact_mod_cast (show i.val+1 ≤ j.val from hij)) _
  · intro i j hij
    apply ((h (.inr i)).2.trans_le _).trans (h (.inr j)).1
    change (i.val:ℝ)+1+1 ≤ (j.val:ℝ)+1
    exact add_le_add_left (by exact_mod_cast (show i.val+1 ≤ j.val from hij)) _

private theorem integral_density_ne_zero {A : Fin m → ℝ → ℝ} {B : Fin n → ℝ → ℝ}
    {u v : ℝ → ℝ} (ha : StrictSystem A) (hb : StrictSystem B) (hu : Branches u v)
    (h : Integrable (density A B u v) (Measure.pi fun _ ↦ positiveHalf)) :
    (∫ x, density A B u v x ∂(Measure.pi fun _ ↦ positiveHalf)) ≠ 0 := by
  let μ := Measure.pi fun _ : Index m n ↦ positiveHalf
  let D := density A B u v
  have hpos : 0 < μ {x | Ordered x} := ordered_measure_pos
  obtain ⟨x,hx⟩ := nonempty_of_measure_ne_zero hpos.ne'
  have hn : 0 ≤ᵐ[μ] (fun y ↦ D x * D y) := by
    filter_upwards [ae_positive] with y hy
    exact density_nonneg ha hb hu hx hy
  have hp : 0 < ∫ y, D x * D y ∂μ := by
    apply (integral_pos_iff_support_of_nonneg_ae hn (h.const_mul _)).mpr
    exact hpos.trans_le (measure_mono fun y hy ↦ (density_pos ha hb hu hx hy).ne')
  rw [integral_const_mul] at hp
  exact right_ne_zero_of_mul hp.ne'

private def mask : Index m n → Index m n → ℝ
  | .inl _, .inl _ => 1
  | .inr _, .inr _ => 1
  | _, _ => 0

private theorem block_mul_power (A : Fin m → ℝ → ℝ) (B : Fin n → ℝ → ℝ)
    (u v : ℝ → ℝ) (a i j : Index m n) (y : ℝ) :
    block A B a j y * powers u v i j y =
      mask a j * (Sum.elim A B a y * powers u v i a y) := by
  cases a <;> cases j <;> simp [mask,block,powers,node]

/-- Mixed-moment determinant criterion. Integrability is required only for
the entries of the moment matrix, with no separate integrability assumptions
on the weights or their squares. The row systems need no smoothness.
Either group may be empty. -/
theorem momentMatrix_det_ne_zero {A : Fin m → ℝ → ℝ} {B : Fin n → ℝ → ℝ}
    {u v : ℝ → ℝ} (ha : StrictSystem A) (hb : StrictSystem B) (hu : Branches u v)
    (hia : ∀ i k, k < m+n → IntegrableOn (fun y ↦ A i y * u y ^ k) (Set.Ioi 0))
    (hib : ∀ i k, k < m+n → IntegrableOn (fun y ↦ B i y * v y ^ k) (Set.Ioi 0)) :
    (momentMatrix A B u v).det ≠ 0 := by
  have hi (a i j : Index m n) :
      Integrable (fun y ↦ block A B a j y * powers u v i j y) positiveHalf := by
    simp_rw [block_mul_power]
    apply Integrable.const_mul
    cases a with
    | inl a => exact hia a _ (finSumFinEquiv i).isLt
    | inr a => exact hib a _ (finSumFinEquiv i).isLt
  obtain ⟨hint,he⟩ := integral_two_determinants positiveHalf _ _ hi
  intro hz
  apply integral_density_ne_zero ha hb hu hint
  unfold density
  rw [he]
  apply sum_eq_zero
  intro σ _
  let M := momentMatrix A B u v
  let t j := mask (σ j) j
  have hm : (Matrix.of fun i j ↦ ∫ y,
      block A B (σ j) j y * powers u v i j y ∂positiveHalf) =
      Matrix.of fun i j ↦ t j * (M.transpose.submatrix id σ) i j := by
    ext i j
    simp only [of_apply,block_mul_power,integral_const_mul]
    rfl
  rw [hm,det_mul_row,det_permute',det_transpose,show M.det = 0 from hz]
  simp

end
end BinomialPowerSums.MixedMoments
