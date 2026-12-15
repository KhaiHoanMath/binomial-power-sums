import BinomialPowerSums.ComparisonPositiveLie

/-! # Explicit differentiation of generators

The connection differentiates the coefficient and replaces each
daᵢ in turn by d(Paᵢ). The expression is valid for a module of
Kähler differentials with arbitrary relations.
-/

namespace BinomialPowerSums.AffineComparison

open KaehlerDifferential UniversalExterior ParameterCotangent LogBoundary
open RelativePeriodAlgebra PeriodSubquotient
open scoped ExteriorAlgebra Differential
noncomputable section
local notation "K" => RatFunc ℚ
attribute [local instance] rationalParameter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

variable {A : Type} [CommRing A] [Algebra ℚ A] [Algebra K A] [IsScalarTower ℚ K A]
  (P : Derivation ℤ A A)
  (hP : ∀ r : K, P (algebraMap K A r) = algebraMap K A r′)

variable {n : ℕ}

omit [IsScalarTower ℚ K A] [Algebra ℚ A] in
private theorem exact_cons (a : A) (v : Fin n → A) :
    exactWedge K (Fin.cons a v) =
      exteriorPower.ιMulti A (n+1) (Matrix.vecCons (D K A a) (D K A ∘ v)) :=
  congrArg (exteriorPower.ιMulti A (n+1)) (Fin.comp_cons _ _ _)

omit [IsScalarTower ℚ K A] in
private theorem normal_exact (v : Fin (n+1) → A) :
    normal P n (exactWedge ℚ v) =
      ∑ i, (-1 : ℤ)^i.val • (P (v i) • exactWedge K (i.removeNth v)) := by
  rw [normal,LinearMap.comp_apply,exactWedge,contraction_wedge,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_zsmul,Derivation.liftKaehlerDifferential_comp_D,map_smul,
    projection,exteriorPower.map_apply_ιMulti]
  apply congrArg ((-1 : ℤ)^i.val • ·)
  apply congrArg (P (v i) • ·)
  apply congrArg (exteriorPower.ιMulti A n)
  exact funext fun j => map_D ℚ K A A _

omit [IsScalarTower ℚ K A] in
private theorem d_normal (a : A) (v : Fin (n+1) → A) :
    deRhamDifferential (A := K) n (normal P n (a • exactWedge ℚ v)) =
      ∑ i, (-1 : ℤ)^i.val •
        (a • exactWedge K (Fin.cons (P (v i)) (i.removeNth v)) +
         P (v i) • exactWedge K (Fin.cons a (i.removeNth v))) := by
  rw [map_smul,normal_exact,Finset.smul_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [smul_comm a ((-1:ℤ)^i.val),smul_smul,map_zsmul,d_exactWedge,exact_cons,exact_cons,
    exact_cons,Derivation.leibniz,AlternatingMap.map_vecCons_add,
    AlternatingMap.map_vecCons_smul,AlternatingMap.map_vecCons_smul]

omit [IsScalarTower ℚ K A] in
private theorem normal_d (a : A) (v : Fin (n+1) → A) :
    normal P (n+1) (deRhamDifferential (A := ℚ) (n+1) (a • exactWedge ℚ v)) =
      P a • exactWedge K v -
        ∑ i, (-1 : ℤ)^i.val • (P (v i) • exactWedge K (Fin.cons a (i.removeNth v))) := by
  rw [d_exactWedge,normal_exact,Fin.sum_univ_succ]
  simp only [Fin.cons_zero,Fin.val_zero,pow_zero,one_smul,Fin.removeNth_zero,Fin.tail_cons,
    Fin.cons_succ,Fin.val_succ,pow_succ,mul_neg_one,neg_smul,sub_eq_add_neg,Finset.sum_neg_distrib]
  congr 2
  apply Finset.sum_congr rfl
  intro i _
  change _ • (_ • exactWedge K (Fin.cons a v ∘ i.succ.succAbove)) = _
  rw [Fin.cons_comp_succ_succAbove]

omit [IsScalarTower ℚ K A] [Algebra ℚ A] in
private theorem permute (a : A) (v : Fin (n+1) → A) (i : Fin (n+1)) (b : A) :
    (-1 : ℤ)^i.val • (a • exactWedge K (Fin.cons b (i.removeNth v))) =
      a • exactWedge K (Function.update v i b) := by
  have h := (exteriorPower.ιMulti A (n+1)).map_insertNth i (D K A b) (D K A ∘ i.removeNth v)
  have he : D K A ∘ i.removeNth v = i.removeNth (D K A ∘ v) := rfl
  rw [he,Fin.insertNth_removeNth,← Function.comp_update] at h
  rw [smul_comm,exact_cons,he]
  exact congrArg (a • ·) h.symm

theorem lie_generator (a : A) (v : Fin (n+1) → A) :
    (lie P hP (n+1)).deriv (a • exactWedge K v) =
      P a • exactWedge K v +
        ∑ i, a • exactWedge K (Function.update v i (P (v i))) := by
  have hp : projection (n+1) (a • exactWedge ℚ v) = a • exactWedge K v := by
    simp only [map_smul,projection,exactWedge,exteriorPower.map_apply_ιMulti,Function.comp_def,
      map_D,Algebra.algebraMap_self_apply]
  rw [← hp,lie_lift,d_normal,normal_d]
  simp only [smul_add,Finset.sum_add_distrib,permute]
  abel

end
end BinomialPowerSums.AffineComparison
