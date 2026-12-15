import BinomialPowerSums.ComparisonPositiveLinearization

/-! # Uniform Taylor estimates in a submersive presentation

The evaluated partial derivatives of the relations form a basis.
Inverting this one fixed basis at each order only costs one generator.
Thus the implicit coordinates satisfy the same type of linear estimate
as free variables, even when the cover is algebraic.
-/

namespace BinomialPowerSums.AffineComparison
open PeriodSubquotient RelativePeriodAlgebra GeometricObstruction.Ramified.Arithmetic
open scoped Differential Classical
noncomputable section
local notation "K" => RatFunc ℚ
local notation "z" => (RatFunc.X : K)
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] rationalParameter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

variable {A : Type} [CommRing A] [Algebra K A] (P : Derivation ℤ A A)
  (hP : ∀ r : K, P (algebraMap K A r) = algebraMap K A r′)

open MvPolynomial
local notation "T" => taylor (functions P hP)
variable {ι σ : Type} [Fintype σ] (Q : Algebra.SubmersivePresentation K A ι σ)
    (hf : ∀ j, j ∉ Set.range Q.map → P (Q.val j) = 0)

private def coeff (j i : σ) := Q.basisDeriv.repr (Pi.single j 1) i

private theorem coeff_identity (j k : σ) :
    ∑ i, coeff Q j i * aeval Q.val (pderiv (Q.map k) (Q.relation i)) =
      (Pi.single j (1 : A) : σ → A) k := by
  have h := congrFun (Q.basisDeriv.sum_repr (Pi.single j 1)) k
  simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
    Algebra.SubmersivePresentation.basisDeriv_apply,coeff] using h

private theorem solve (j : σ) (n : ℕ) :
    T (Q.val (Q.map j)) (n+1) =
      -(∑ i, coeff Q j i * remainder P hP Q.val Q.map (Q.relation i) (n+1)) := by
  have h (i : σ) : remainder P hP Q.val Q.map (Q.relation i) (n+1) =
      -linearTerm P hP Q.val Q.map (Q.relation i) (n+1) := by
    rw [remainder,Q.aeval_val_relation,taylor_vanish P hP (map_zero _),zero_sub]
  simp only [h,mul_neg,Finset.sum_neg_distrib,neg_neg,linearTerm,Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [← mul_assoc,← Finset.sum_mul,coeff_identity]
  simp [Pi.single_apply]

private theorem solve_budget {n d c : ℕ} (hn : 0 < n) (hd : c+1 ≤ d) :
    1+(3*d*n-2*d+c) ≤ 3*d*n-d := by
  have : 3*d ≤ 3*d*n := Nat.le_mul_of_pos_right _ hn
  omega

include hf in
theorem moderate_coordinates (j : ι) : Moderate P hP (Q.val j) := by
  choose u c hu using fun i => remainder_bound P hP Q.val Q.map Q.map_inj hf (Q.relation i)
  let v := Finset.univ.image (fun p : σ × σ => coeff Q p.1 p.2)
  let s := Finset.univ.biUnion u ∪ v
  let d := Finset.univ.sup c + 1
  have hs (i : σ) : u i ⊆ s := fun _ hx => Finset.mem_union_left _
    (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ i,hx⟩)
  have hd (i : σ) : c i + 1 ≤ d := Nat.succ_le_succ (Finset.le_sup (f := c) (Finset.mem_univ i))
  have hb (n : ℕ) (hn : 0 < n) : ∀ k : ι, Weight s (3*d*n-d) (T (Q.val k) n) := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro k
      obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
      by_cases hk : k ∈ Set.range Q.map
      · obtain ⟨l,rfl⟩ := hk
        rw [solve P hP Q]
        apply Weight.neg
        apply Weight.sum
        intro i _
        have ha : prior P hP Q.val s d (n+1) := fun k m hm hlt => ih m hlt hm k
        have hm := hu i s (hs i) d (Nat.le_of_succ_le (hd i)) (n+1) hn ha
        have hv : coeff Q l i ∈ s := by
          apply Finset.mem_union_right
          exact Finset.mem_image.mpr ⟨(l,i),Finset.mem_univ _,rfl⟩
        exact .raise (solve_budget hn (hd i)) (.mul (.atom _ hv) hm)
      · rw [taylor_vanish P hP (hf k hk)]
        exact .zero _
  refine ⟨insert (Q.val j) s,3*d,fun n => ?_⟩
  cases n with
  | zero =>
    rw [taylor_zero]
    exact .raise (by unfold d; omega) (.atom _ (Finset.mem_insert_self ..))
  | succ n =>
    apply Weight.raise _ ((hb _ (Nat.succ_pos n) j).mono (Finset.subset_insert ..))
    exact (Nat.sub_le ..).trans (Nat.mul_le_mul_left _ (Nat.le_succ _))

include hf in
theorem moderate_chart (a : A) : Moderate P hP a := by
  obtain ⟨f,rfl⟩ := Q.aeval_val_surjective a
  induction f using MvPolynomial.induction_on with
  | C c => rw [aeval_C]; exact Moderate.scalar P hP c
  | add _ _ ih jh => rw [map_add]; exact ih.add jh
  | mul_X _ i ih =>
    rw [map_mul,aeval_X]
    exact ih.mul (moderate_coordinates P hP Q hf i)

end
end BinomialPowerSums.AffineComparison
