import BinomialPowerSums.ComparisonPositiveFormula
import BinomialPowerSums.ComparisonPositiveFlag
import BinomialPowerSums.KaehlerLieDerivative

/-! # First-order factorizations and exterior products

For a lift whose generators satisfy triangular differential systems, the
same factorization property holds on the entire algebra and in all exterior
degrees. Only finitely many first-order operators are used for each vector,
with no uniform bound on their number.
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

open KaehlerLie ProductLogResidue.SplitLaurent

variable {n : ℕ}

abbrev functions : Connection K A := (⟨P,hP⟩ : Lift K A).functions

omit [Algebra ℚ A] [IsScalarTower ℚ K A] in
/-- It suffices to check first-order factorization on algebra generators. -/
theorem split_algebra (s : Set A) (hs : Algebra.adjoin K s = ⊤)
    (hp : ∀ x ∈ s, Split (functions P hP) x) (x : A) : Split (functions P hP) x := by
  have hx : x ∈ Algebra.adjoin K s := by rw [hs]; trivial
  induction hx using Algebra.adjoin_induction with
  | mem x h => exact hp x h
  | algebraMap a =>
    have h : Split (functions P hP) 1 := by
      apply Split.step _ 0
      change Split _ (P 1 - _)
      rw [Derivation.map_one_eq_zero,zero_smul,sub_zero]
      exact .zero
    simpa only [Algebra.smul_def,mul_one] using h.smul a
  | add _ _ _ _ h g => exact h.add g
  | mul x y _ _ h g =>
    refine Split.bilinear (LinearMap.mul K A) ?_ h g
    intro x y
    change P (x*y) = P x * y + x * P y
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,add_comm,mul_comm y]

omit [Algebra ℚ A] [IsScalarTower ℚ K A] in
private def front (n : ℕ) : A →ₗ[K] Rel A n →ₗ[K] Rel A (n+1) :=
  let g := (exteriorPower.alternatingMapLinearEquiv (R := A) (M := Ω[A⁄K])
    (N := Rel A (n+1)) (n := n)).toLinearMap.comp (exteriorPower.ιMulti A (n+1)).curryLeft
  { toFun := fun a => (g (D K A a)).restrictScalars K
    map_add' := fun x y => LinearMap.ext fun w => by
      change g (D K A (x+y)) w = g (D K A x) w + g (D K A y) w
      rw [map_add,map_add,LinearMap.add_apply]
    map_smul' := fun c x => LinearMap.ext fun w => by
      change g (D K A (c • x)) w = c • g (D K A x) w
      rw [show D K A (c • x) = c • D K A x from map_smul (D K A).toLinearMap c x,
        ← IsScalarTower.algebraMap_smul A c (D K A x),map_smul,
        LinearMap.smul_apply,IsScalarTower.algebraMap_smul] }

omit [Algebra ℚ A] [IsScalarTower ℚ K A] in
private theorem front_apply (a b : A) (v : Fin n → A) :
    front n b (a • exactWedge K v) = a • exactWedge K (Fin.cons b v) := by
  change exteriorPower.alternatingMapLinearEquiv
    ((exteriorPower.ιMulti A (n+1)).curryLeft (D K A b)) (a • exactWedge K v) = _
  rw [map_smul,exactWedge,exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  exact congrArg (a • ·) (congrArg (exteriorPower.ιMulti A (n+1))
    (Fin.comp_cons (D K A) b v).symm)

private theorem generator (a : A) (v : Fin n → A) :
    (lie P hP n).deriv (a • exactWedge K v) =
      P a • exactWedge K v + ∑ i, a • exactWedge K (Function.update v i (P (v i))) := by
  cases n with
  | succ n => exact lie_generator P hP a v
  | zero =>
    rw [Fintype.sum_empty,add_zero]
    have h : spatialSection P hP 0 (exactWedge K v) = exactWedge ℚ v := by
      rw [spatialSection,exactWedge,exteriorPower.map_apply_ιMulti]
      exact congrArg (exteriorPower.ιMulti A 0) (funext fun i => Fin.elim0 i)
    change normal P 0 (deRhamDifferential (A := ℚ) 0
      (spatialSection P hP 0 (a • exactWedge K v))) = _
    rw [map_smul,h,d_exactWedge,normal,LinearMap.comp_apply,exactWedge,contraction_wedge,
      Fin.sum_univ_one,Fin.val_zero,pow_zero,one_smul,Fin.cons_zero,
      Derivation.liftKaehlerDifferential_comp_D,map_smul,projection,
      exteriorPower.map_apply_ιMulti]
    exact congrArg (P a • ·) (congrArg (exteriorPower.ιMulti A 0) (funext fun i => Fin.elim0 i))

private theorem front_lie (b : A) (x : Rel A n) :
    (lie P hP (n+1)).deriv (front n b x) =
      front n (P b) x + front n b ((lie P hP n).deriv x) := by
  let L := (lie P hP (n+1)).deriv.comp (front n b).toAddMonoidHom
  let R := (front n (P b)).toAddMonoidHom +
    (front n b).toAddMonoidHom.comp (lie P hP n).deriv
  suffices L = R from DFunLike.congr_fun this x
  apply ext_on_exact_generators («K» := K)
  intro a v
  change (lie P hP (n+1)).deriv (front n b (a • exactWedge K v)) =
      front n (P b) (a • exactWedge K v) + front n b ((lie P hP n).deriv (a • exactWedge K v))
  rw [front_apply,generator,generator,Fin.sum_univ_succ,Fin.cons_zero,map_add,map_sum,
    front_apply,front_apply]
  have hz : Function.update (Fin.cons (α := fun _ => A) b v) 0 (P b) =
      Fin.cons (α := fun _ => A) (P b) v := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp
  have hs (i : Fin n) : Function.update (Fin.cons (α := fun _ => A) b v) i.succ
      (P (Fin.cons (α := fun _ => A) b v i.succ)) =
      Fin.cons (α := fun _ => A) b (Function.update v i (P (v i))) := by
    funext j
    refine Fin.cases ?_ (fun k => ?_) j
    · rw [Function.update_of_ne i.succ_ne_zero.symm]; rfl
    · by_cases hk : k = i
      · subst k; simp
      · simp [hk]
  simp only [hz,hs,front_apply]
  abel

private theorem split_wedge (h : ∀ x, Split (functions P hP) x) (a : A) (v : Fin n → A) :
    Split (lie P hP n) (a • exactWedge K v) := by
  induction n with
  | zero =>
    let g : A →ₗ[K] Rel A 0 := (LinearMap.toSpanSingleton A (Rel A 0)
      (exactWedge K v)).restrictScalars K
    have hg : (functions P hP).Horizontal (lie P hP 0) g := by
      intro b
      change P b • exactWedge K v = (lie P hP 0).deriv (b • exactWedge K v)
      rw [generator,Fintype.sum_empty,add_zero]
    exact (h a).horizontal hg
  | succ n ih =>
    have he := Split.bilinear (D := functions P hP) (E := lie P hP n) (F := lie P hP (n+1))
      (front n) (fun b w => front_lie P hP b w) (h (v 0)) (ih (Fin.tail v))
    rwa [front_apply,Fin.cons_self_tail] at he

/-- The factorization property is inherited by every differential form. -/
theorem split_forms (h : ∀ x, Split (functions P hP) x) (n : ℕ) (x : Rel A n) :
    Split (lie P hP n) x := by
  have hs := exteriorPower.ιMulti_span_of_span A n Ω[A⁄K] (span_range_derivation K A)
  have hx := hs.ge (show x ∈ ⊤ from trivial)
  have hh : ∀ a : A, Split (lie P hP n) (a • x) := by
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨v,hv,rfl⟩ := hx
      obtain ⟨f,hf⟩ := Set.range_subset_range_iff_exists_comp.mp hv
      subst v
      exact fun a => split_wedge P hP h a f
    | zero =>
      intro a
      rw [smul_zero]
      exact .zero
    | add _ _ _ _ hx hy =>
      intro a
      rw [smul_add]
      exact (hx a).add (hy a)
    | smul c _ _ hx =>
      intro a
      rw [smul_smul]
      exact hx _
  simpa only [one_smul] using hh 1

end
end BinomialPowerSums.AffineComparison
