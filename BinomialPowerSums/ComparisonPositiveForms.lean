import BinomialPowerSums.ComparisonPositiveLocalization

/-! # A linear degree bound on representatives of the divided derivatives

All weights are over ℤ, so the bound controls the new denominators
in addition to the pole orders in the chosen generators. The bound
is on the relative forms themselves, before passing to cohomology.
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
set_option maxHeartbeats 550000

variable {A : Type} [CommRing A] [Algebra K A] (P : Derivation ℤ A A)
  (hP : ∀ r : K, P (algebraMap K A r) = algebraMap K A r′)

open UniversalExterior KaehlerDifferential

/-- Integer combinations of a da₁∧⋯∧daₖ, with each aᵢ in s and the
coefficient a an integral polynomial of total degree at most m in s. -/
def formsAt (s : Finset A) (m k : ℕ) : Submodule ℤ (Rel A k) :=
  Submodule.span ℤ {x | ∃ (a : A) (v : Fin k → A), Weight s m a ∧
    (∀ i, v i ∈ s) ∧ a • exactWedge K v = x}

theorem formsAt_mono {s t : Finset A} {m n k : ℕ} (hs : s ⊆ t) (h : m ≤ n) :
    formsAt s m k ≤ formsAt t n k := by
  apply Submodule.span_le.mpr
  rintro _ ⟨a,v,ha,hv,rfl⟩
  exact Submodule.subset_span ⟨a,v,.raise h (ha.mono hs),fun i => hs (hv i),rfl⟩

/-- Every function has controlled Taylor coefficients, and the fixed
functions provide generators for the relative cotangent module. -/
structure GrowthLift : Prop where
  moderate : ∀ x : A, Moderate P hP x
  cotangent : Submodule.span A (D K A '' {x : A | P x = 0}) = ⊤

theorem LocalizationLift.growthLift (h : LocalizationLift P) : GrowthLift P hP :=
  ⟨h.moderate hP,h.cotangent⟩

variable [Algebra ℚ A] [IsScalarTower ℚ K A]

private theorem fixed_wedge {k : ℕ} (v : Fin (k+1) → A) (hv : ∀ i, P (v i) = 0) (a : A) :
    (lie P hP (k+1)).deriv (a • exactWedge K v) = P a • exactWedge K v := by
  rw [lie_generator,Finset.sum_eq_zero,add_zero]
  intro i _
  have h : exactWedge K (Function.update v i (P (v i))) = 0 := by
    apply (exteriorPower.ιMulti A (k+1)).map_coord_zero (i := i)
    rw [Function.update_self,hv,map_zero]
  rw [h,smul_zero]

private theorem taylor_fixed_wedge {k : ℕ} (v : Fin (k+1) → A) (hv : ∀ i, P (v i) = 0)
    (a : A) (n : ℕ) :
    taylor (lie P hP (k+1)) (a • exactWedge K v) n =
      taylor (functions P hP) a n • exactWedge K v := by
  have hd : (lie P hP (k+1)).deriv^[n] (a • exactWedge K v) =
      (functions P hP).deriv^[n] a • exactWedge K v := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply',ih,fixed_wedge P hP v hv,Function.iterate_succ_apply']
      rfl
  rw [taylor,taylor,hd,smul_assoc]

/-- A fixed finite set and a linear degree bound work simultaneously for
all Taylor coefficients of a given form. -/
theorem taylor_growth (h : GrowthLift P hP) {k : ℕ} (x : Rel A (k+1)) :
    ∃ (s : Finset A) (c : ℕ), ∀ n,
      taylor (lie P hP (k+1)) x n ∈ formsAt s (c*(n+1)) (k+1) := by
  have hs := exteriorPower.ιMulti_span_of_span A (k+1) Ω[A⁄K] h.cotangent
  have hx := hs.ge (show x ∈ ⊤ from trivial)
  let D' := lie P hP (k+1)
  have ht (u w : Rel A (k+1)) (n : ℕ) : taylor D' (u+w) n = taylor D' u n + taylor D' w n := by
    have hh : D'.deriv^[n] (u+w) = D'.deriv^[n] u + D'.deriv^[n] w := by
      induction n with
      | zero => rfl
      | succ n ih => simp only [Function.iterate_succ_apply',ih,map_add]
    rw [taylor,taylor,taylor,hh,smul_add]
  have hh : ∀ a : A, ∃ (s : Finset A) (c : ℕ), ∀ n,
      taylor D' (a • x) n ∈ formsAt s (c*(n+1)) (k+1) := by
    induction hx using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨u,hu,rfl⟩ := hw
      choose v hv he using fun i => hu (Set.mem_range_self i)
      have he' : u = D K A ∘ v := funext fun i => (he i).symm
      subst u
      intro a
      obtain ⟨s,c,hc⟩ := h.moderate a
      refine ⟨s ∪ Finset.univ.image v,c,fun n => ?_⟩
      change taylor (lie P hP (k+1)) (a • exactWedge K v) n ∈ _
      rw [taylor_fixed_wedge P hP v hv]
      exact Submodule.subset_span ⟨_,v,(hc n).mono Finset.subset_union_left,fun i =>
        Finset.mem_union_right _ (Finset.mem_image_of_mem v (Finset.mem_univ i)),rfl⟩
    | zero =>
      intro a
      refine ⟨∅,0,fun n => ?_⟩
      have h₀ : D'.deriv^[n] 0 = 0 := by
        induction n with
        | zero => rfl
        | succ n ih => rw [Function.iterate_succ_apply',ih,map_zero]
      rw [smul_zero,taylor,h₀,smul_zero]
      exact Submodule.zero_mem _
    | add x y _ _ h₁ h₂ =>
      intro a
      obtain ⟨s,c,hc⟩ := h₁ a
      obtain ⟨t,d,hd⟩ := h₂ a
      refine ⟨s ∪ t,c+d,fun n => ?_⟩
      rw [smul_add,ht,add_mul]
      exact Submodule.add_mem _ (formsAt_mono Finset.subset_union_left (Nat.le_add_right ..) (hc n))
        (formsAt_mono Finset.subset_union_right (Nat.le_add_left ..) (hd n))
    | smul c x _ ih =>
      intro a
      rw [smul_smul]
      exact ih _
  simpa only [one_smul] using hh 1

end
end BinomialPowerSums.AffineComparison
