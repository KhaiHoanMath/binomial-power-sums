import BinomialPowerSums.CentralBinomialGeometry
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.FieldTheory.RatFunc.Degree
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-! # The two exponent-two hypersurfaces in the torus

Writing z for the parameter, the ordinary equation is z(1+u)² = u.
The signed equation is obtained by setting u = -v². The parameter field
has characteristic zero. Both coordinate algebras are fields. We identify
the ordinary field with the central binomial branch field and construct
the signed field by a quadratic extension of that field.
-/

namespace BinomialPowerSums.CentralBinomialGeometry.Torus
open Polynomial
noncomputable section
attribute [local instance 2500] algBaseCover algBaseExpansion
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false
local notation "z" => (RatFunc.X : Base)
local notation "Z" => (algebraMap Base cover z)

def α : cover := ⟨branch, IntermediateField.mem_adjoin_simple_self Base branch⟩

theorem α_quadratic : (1 - 4 * Z) * α ^ 2 = 1 := by
  have h : algebraMap Base Expansion (1 - 4 * z) * branch ^ 2 = 1 := by
    simpa only [map_sub, map_one, map_mul, map_ofNat, map_pow, RatFunc.coe_X,
      HahnSeries.ofPowerSeries_X, branch] using congrArg (HahnSeries.ofPowerSeries ℤ ℚ) seed_quadratic
  rw [map_sub, map_one, map_mul, map_ofNat] at h
  apply cover.val.injective
  rw [map_mul, map_sub, map_one, map_mul, map_ofNat, map_pow]
  exact h

private theorem z_ne : Z ≠ 0 := by
  intro h
  exact RatFunc.X_ne_zero ((algebraMap Base cover).injective (h.trans (map_zero _).symm))

private theorem α_add_ne : α + 1 ≠ 0 := by
  intro h
  have e := α_quadratic
  rw [eq_neg_of_add_eq_zero_left h] at e
  apply z_ne
  linear_combination -e / 4

/-- The ordinary coordinate in the branch field. -/
def u : cover := (α - 1) / (α + 1)

theorem u_equation : Z * (1 + u) ^ 2 = u := by
  unfold u
  field_simp [α_add_ne]
  linear_combination -α_quadratic

theorem u_ne : u ≠ 0 := by
  intro h
  exact z_ne (by simpa [h] using u_equation)

theorem u_torus : Z * ((1 + u) * (1 + u⁻¹)) = 1 := by
  field_simp [u_ne]
  linear_combination u_equation

/-- The torus coordinate generates the entire branch field. -/
theorem u_generates : Algebra.adjoin Base ({u} : Set cover) = ⊤ := by
  let F := IntermediateField.adjoin Base ({u} : Set cover)
  have hu : u ∈ F := IntermediateField.mem_adjoin_simple_self Base u
  have hα : α ∈ F := by
    have e : α = (1 + u) / (1 - u) := by
      have h : 1 - u ≠ 0 := by
        unfold u
        rw [sub_ne_zero, Ne, eq_div_iff α_add_ne]
        intro he
        have : (2 : cover) = 0 := by linear_combination he
        exact (by norm_num : (2 : cover) ≠ 0) this
      rw [eq_div_iff h]
      unfold u
      field_simp [α_add_ne]
      ring
    rw [e]
    exact F.div_mem (F.add_mem F.one_mem hu) (F.sub_mem F.one_mem hu)
  have hs : cover ≤ F.map cover.val :=
    IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr ⟨α, hα, rfl⟩)
  apply (IntermediateField.adjoin_simple_eq_top_iff_of_isAlgebraic
    (IsAlgebraic.of_finite Base u)).mp
  apply top_unique
  intro x _
  obtain ⟨y,hy,he⟩ := hs x.property
  exact cover.val.injective (show cover.val y = cover.val x from he) ▸ hy

private theorem discriminant_degree : RatFunc.intDegree (1 - 4 * z) = 1 := by
  have h : 1 - 4 * z = algebraMap (Polynomial ℚ) Base (1 - 4 * X) := by
    rw [map_sub, map_one, map_mul, map_ofNat, RatFunc.algebraMap_X]
  rw [h, RatFunc.intDegree_polynomial]
  have hm : (4 * X : Polynomial ℚ).natDegree = 1 := by
    simp
  rw [natDegree_sub_eq_right_of_natDegree_lt (by rw [hm, natDegree_one]; decide), hm]
  rfl

private theorem discriminant_not_square (t : Base) : t ^ 2 ≠ 1 - 4 * z := by
  intro h
  have hd := discriminant_degree
  rw [← h, sq] at hd
  by_cases ht : t = 0
  · simp [ht] at hd
  rw [RatFunc.intDegree_mul ht ht] at hd
  omega

/-- The reciprocal polynomial obtained after clearing the invertible
torus coordinate and dividing the equation by z. -/
def ordinaryPolynomial : Polynomial Base := X ^ 2 + (C (2 - z⁻¹) * X + 1)

private theorem quadratic_degree : ordinaryPolynomial.natDegree = 2 ∧ ordinaryPolynomial.Monic := by
  have h : (C (2 - z⁻¹) * X + 1).natDegree < 2 := by
    apply lt_of_le_of_lt (natDegree_add_le _ _)
    have ht : (C (2 - z⁻¹) * X).natDegree ≤ 1 := by
      simpa only [pow_one] using natDegree_C_mul_X_pow_le (2 - z⁻¹) 1
    exact max_lt (lt_of_le_of_lt ht (show 1 < 2 by decide)) (by simp)
  constructor
  · unfold ordinaryPolynomial
    rw [natDegree_add_eq_left_of_natDegree_lt (by rw [natDegree_X_pow]; exact h), natDegree_X_pow]
  · apply monic_X_pow_add
    rw [← degree_X_pow (R := Base)]
    exact degree_lt_degree (by rw [natDegree_X_pow]; exact h)

private theorem quadratic_irreducible {F : Type} [Field F] {p : Polynomial F}
    (hm : p.Monic) (hd : p.natDegree = 2) (hroot : ∀ x, ¬ IsRoot p x) : Irreducible p := by
  have h : p ≠ 1 := by intro he; rw [he, natDegree_one] at hd; contradiction
  apply (hm.irreducible_iff_lt_natDegree_lt h).mpr
  intro q hq hqdeg hdvd
  rw [hd] at hqdeg
  have hq1 : q.natDegree = 1 := by simpa using hqdeg
  rw [hq.eq_X_add_C hq1, ← sub_neg_eq_add, ← C_neg] at hdvd
  exact hroot _ (dvd_iff_isRoot.mp hdvd)

theorem ordinary_irreducible : Irreducible ordinaryPolynomial := by
  apply quadratic_irreducible quadratic_degree.2 quadratic_degree.1
  intro x hx
  simp only [IsRoot, ordinaryPolynomial, eval_add, eval_pow, eval_X, eval_mul, eval_C,
    eval_one] at hx
  have hz : z ≠ 0 := RatFunc.X_ne_zero
  have he : z * (x + 1)^2 = x := by
    field_simp [hz] at hx
    linear_combination hx
  apply discriminant_not_square (1 - 2*z*(x+1))
  linear_combination 4*z*he

theorem u_minpoly : minpoly Base u = ordinaryPolynomial := by
  symm
  refine minpoly.eq_of_irreducible_of_monic ordinary_irreducible ?_ quadratic_degree.2
  simp only [ordinaryPolynomial, map_add, map_pow, aeval_X, map_mul, aeval_C,
    map_one, map_sub, map_ofNat, map_inv₀]
  apply mul_left_cancel₀ z_ne
  linear_combination u_equation - u * (mul_inv_cancel₀ z_ne)

theorem ordinaryPresentation :
    Function.Surjective (aeval u : Polynomial Base →ₐ[Base] cover) ∧
    RingHom.ker (aeval u : Polynomial Base →ₐ[Base] cover) = Ideal.span {ordinaryPolynomial} := by
  constructor
  · rw [← AlgHom.range_eq_top, ← Algebra.adjoin_singleton_eq_range_aeval, u_generates]
  · rw [minpoly.ker_aeval_eq_span_minpoly, u_minpoly]

theorem ordinary_degree : Module.finrank Base cover = 2 := by
  have h := IntermediateField.adjoin.finrank (IsIntegral.of_finite Base u)
  rw [(IntermediateField.adjoin_simple_eq_top_iff_of_isAlgebraic
    (IsAlgebraic.of_finite Base u)).mpr u_generates, IntermediateField.finrank_top',
    u_minpoly, quadratic_degree.1] at h
  exact h

/-- The signed substitution is a genuine quadratic extension. Any
square root of -u would give one of -z in the Laurent series field,
where squares have even order. -/
theorem neg_u_not_square (t : cover) : t ^ 2 ≠ -u := by
  intro ht
  have hne : 1 + u ≠ 0 := by
    intro h
    apply u_ne
    rw [← u_equation, h, zero_pow (by decide : 2 ≠ 0), mul_zero]
  have h : (t / (1 + u)) ^ 2 = -Z := by
    rw [div_pow, ht, div_eq_iff (pow_ne_zero _ hne), neg_mul, u_equation]
  have he := congrArg cover.val h
  rw [map_pow, map_neg, AlgHom.commutes, RatFunc.coe_X] at he
  have hv := congrArg HahnSeries.order he
  rw [HahnSeries.order_pow, HahnSeries.order_neg, HahnSeries.order_single one_ne_zero,
    two_smul] at hv
  omega

def extensionPolynomial : Polynomial cover := X ^ 2 + C u

theorem extension_irreducible : Irreducible extensionPolynomial := by
  apply quadratic_irreducible (monic_X_pow_add_C u (by decide : 2 ≠ 0)) natDegree_X_pow_add_C
  intro t ht
  simp only [IsRoot, eval_add, eval_pow, eval_X, eval_C] at ht
  exact neg_u_not_square t (eq_neg_of_add_eq_zero_left ht)

instance : Fact (Irreducible extensionPolynomial) := ⟨extension_irreducible⟩

abbrev Signed := AdjoinRoot extensionPolynomial
def v : Signed := AdjoinRoot.root extensionPolynomial

instance (priority := 2600) signedTower : IsScalarTower Base cover Signed :=
  IsScalarTower.of_algebraMap_eq (fun _ => rfl)

instance : FiniteDimensional cover Signed :=
  (AdjoinRoot.powerBasis extension_irreducible.ne_zero).finite

instance : FiniteDimensional Base Signed := Module.Finite.trans cover Signed

theorem signed_degree : Module.finrank Base Signed = 4 := by
  rw [← Module.finrank_mul_finrank Base cover Signed, ordinary_degree,
    PowerBasis.finrank (AdjoinRoot.powerBasis extension_irreducible.ne_zero)]
  change 2 * (X ^ 2 + C u).natDegree = 4
  rw [natDegree_X_pow_add_C]

theorem v_square : v ^ 2 = -algebraMap cover Signed u := by
  have h : aeval v extensionPolynomial = 0 := by
    rw [v, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  change aeval v (X ^ 2 + C u) = 0 at h
  rw [map_add, map_pow, aeval_X, aeval_C] at h
  exact eq_neg_of_add_eq_zero_left h

theorem v_ne : v ≠ 0 := by
  intro e
  have h := v_square
  rw [e, zero_pow (by decide : 2 ≠ 0), eq_comm, neg_eq_zero] at h
  exact u_ne ((algebraMap cover Signed).injective (h.trans (map_zero _).symm))

theorem v_equation : algebraMap Base Signed z * (v ^ 2 - 1) ^ 2 = -v ^ 2 := by
  have h := congrArg (algebraMap cover Signed) u_equation
  rw [map_mul, map_pow, map_add, map_one] at h
  rw [v_square, IsScalarTower.algebraMap_apply Base cover Signed]
  linear_combination h

theorem v_torus : algebraMap Base Signed z * (-(v - v⁻¹) ^ 2) = 1 := by
  field_simp [v_ne]
  linear_combination -v_equation

theorem v_generates : Algebra.adjoin Base ({v} : Set Signed) = ⊤ := by
  let S := Algebra.adjoin Base ({v} : Set Signed)
  have hv : v ∈ S := Algebra.subset_adjoin (Set.mem_singleton _)
  have ht : ∀ x : cover, algebraMap cover Signed x ∈ S := by
    let φ := IsScalarTower.toAlgHom Base cover Signed
    have h : (⊤ : Subalgebra Base cover) ≤ S.comap φ := by
      rw [← u_generates]
      apply Algebra.adjoin_le
      rw [Set.singleton_subset_iff]
      change algebraMap cover Signed u ∈ S
      rw [← neg_neg (algebraMap cover Signed u), ← v_square]
      exact S.neg_mem (S.pow_mem hv 2)
    exact fun x => h (Algebra.mem_top (R := Base) (x := x))
  apply Algebra.eq_top_iff.mpr
  intro x
  have h : x ∈ Algebra.adjoin cover ({v} : Set Signed) := by
    rw [show Algebra.adjoin cover ({v} : Set Signed) = ⊤ from AdjoinRoot.adjoinRoot_eq_top]
    exact Algebra.mem_top
  induction h using Algebra.adjoin_induction with
  | mem x hx => rw [Set.mem_singleton_iff.mp hx]; exact hv
  | algebraMap r => exact ht r
  | add _ _ _ _ h₁ h₂ => exact S.add_mem h₁ h₂
  | mul _ _ _ _ h₁ h₂ => exact S.mul_mem h₁ h₂

def signedPolynomial : Polynomial Base := X ^ 4 + (C (z⁻¹ - 2) * X ^ 2 + 1)

private theorem quartic_degree : signedPolynomial.natDegree = 4 ∧ signedPolynomial.Monic := by
  have h : (C (z⁻¹ - 2) * X ^ 2 + 1).natDegree < 4 := by
    apply lt_of_le_of_lt (natDegree_add_le _ _)
    exact max_lt (lt_of_le_of_lt (natDegree_C_mul_X_pow_le _ 2) (show 2 < 4 by decide)) (by simp)
  constructor
  · unfold signedPolynomial
    rw [natDegree_add_eq_left_of_natDegree_lt (by rw [natDegree_X_pow]; exact h), natDegree_X_pow]
  · apply monic_X_pow_add
    rw [← degree_X_pow (R := Base)]
    exact degree_lt_degree (by rw [natDegree_X_pow]; exact h)

theorem v_minpoly : minpoly Base v = signedPolynomial := by
  have h := IsIntegral.of_finite Base v
  have hd := IntermediateField.adjoin.finrank h
  rw [(IntermediateField.adjoin_simple_eq_top_iff_of_isAlgebraic
    (IsAlgebraic.of_finite Base v)).mpr v_generates, IntermediateField.finrank_top',
    signed_degree] at hd
  symm
  refine eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic h) quartic_degree.2
    (minpoly.dvd _ _ ?_) (by rw [quartic_degree.1, hd])
  have hz : algebraMap Base Signed z ≠ 0 := by
    intro he
    exact RatFunc.X_ne_zero ((algebraMap Base Signed).injective (he.trans (map_zero _).symm))
  simp only [signedPolynomial, map_add, map_pow, aeval_X, map_mul, aeval_C,
    map_one, map_sub, map_ofNat, map_inv₀]
  apply mul_left_cancel₀ hz
  linear_combination v_equation + v^2 * (mul_inv_cancel₀ hz)

theorem signedPresentation :
    Function.Surjective (aeval v : Polynomial Base →ₐ[Base] Signed) ∧
    RingHom.ker (aeval v : Polynomial Base →ₐ[Base] Signed) = Ideal.span {signedPolynomial} := by
  constructor
  · rw [← AlgHom.range_eq_top, ← Algebra.adjoin_singleton_eq_range_aeval, v_generates]
  · rw [minpoly.ker_aeval_eq_span_minpoly, v_minpoly]

end
end BinomialPowerSums.CentralBinomialGeometry.Torus
