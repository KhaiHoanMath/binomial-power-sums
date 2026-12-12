import BinomialPowerSums.InhomogeneousExpansion
import BinomialPowerSums.PrincipalAnnihilator
import BinomialPowerSums.RationalCompanionBasis
import BinomialPowerSums.CentralBinomialSeries

/-! # Scalar extension of the differential order and the inhomogeneous equation

After clearing all denominators at once, a complex equation on a rational
series projects to a rational one under every rational-linear functional on
the constants. One functional detects a chosen nonzero coefficient. The
least order, the monic operator attaining it, and the prescribed rational
right hand side therefore persist over ℂ(z).
-/

namespace BinomialPowerSums.DifferentialBound

open Polynomial Finset DifferentialEquation PrincipalAnnihilator
open scoped LaurentSeries PowerSeries RatFunc HahnSeries nonZeroDivisors

noncomputable section

/-- Evaluate a finite operator after extension of the coefficient field. -/
def differentialValue {F : Type} [Field F] {k : ℕ} (R : Fin (k+1) → RatFunc F)
    (f : PowerSeries F) : LaurentSeries F :=
  ∑ i, (R i : LaurentSeries F) *
    ((((PowerSeries.derivative F)^[i.val]) f : PowerSeries F) : LaurentSeries F)

/-- Complex order bound for the generating series viewed in ℂ((z)). -/
def HasComplexOrderAtMost (k : ℕ) (f : Series) : Prop :=
  ∃ R : Fin (k+1) → RatFunc ℂ, (∃ i, R i ≠ 0) ∧
    differentialValue R (PowerSeries.map (Rat.castHom ℂ) f) = 0

private def polynomialAction {F : Type} [Field F] {k : ℕ} (P : Fin (k+1) → F[X])
    (f : PowerSeries F) : PowerSeries F :=
  ∑ i, (P i:PowerSeries F) * ((PowerSeries.derivative F)^[i.val]) f

private theorem clear_with_target {F : Type} [Field F] {k : ℕ} (R : Fin (k+1) → RatFunc F)
    (z : RatFunc F) :
    ∃ (D A : F[X]) (P : Fin (k+1) → F[X]), D ≠ 0 ∧
      (∀ i, algebraMap F[X] (RatFunc F) (P i) = algebraMap F[X] (RatFunc F) D * R i) ∧
      algebraMap F[X] (RatFunc F) A = algebraMap F[X] (RatFunc F) D * z := by
  let v : Fin (k+2) → RatFunc F := Fin.cons (α := fun _ ↦ RatFunc F) z R
  obtain ⟨D,h⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors F[X]) v
  choose P hP using h
  refine ⟨D.val,P 0,fun i ↦ P i.succ,nonZeroDivisors.ne_zero D.property,fun i ↦ ?_,?_⟩
  · simpa only [Algebra.smul_def, v, Fin.cons_succ] using hP i.succ
  · simpa only [Algebra.smul_def, v, Fin.cons_zero] using hP 0

private theorem cleared_output_iff {F : Type} [Field F] {k : ℕ} (R : Fin (k+1) → RatFunc F)
    (f : PowerSeries F) (z : RatFunc F) {D A : F[X]} {P : Fin (k+1) → F[X]} (hD : D ≠ 0)
    (hP : ∀ i, algebraMap F[X] (RatFunc F) (P i) = algebraMap F[X] (RatFunc F) D * R i)
    (hA : algebraMap F[X] (RatFunc F) A = algebraMap F[X] (RatFunc F) D * z) :
    differentialValue R f = (z:LaurentSeries F) ↔ polynomialAction P f = A := by
  let φ := algebraMap F[X] (RatFunc F)
  let ψ := algebraMap (RatFunc F) (LaurentSeries F)
  have hp (p : F[X]) : (HahnSeries.ofPowerSeries ℤ F) (p:PowerSeries F) =
      ψ (φ p) := RatFunc.coe_coe p
  have hb : ψ (φ D) ≠ 0 := (map_ne_zero_iff ψ ψ.injective).mpr
    ((map_ne_zero_iff φ (RatFunc.algebraMap_injective F)).mpr hD)
  have he : (HahnSeries.ofPowerSeries ℤ F) (polynomialAction P f) = ψ (φ D) * differentialValue R f := by
    rw [polynomialAction, map_sum]
    simp only [map_mul, hp, hP, mul_assoc, ← Finset.mul_sum, φ, differentialValue]
    rfl
  have ht := (HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := F)).eq_iff
    (a := polynomialAction P f) (b := (A:PowerSeries F))
  change differentialValue R f = ψ z ↔ _
  rw [← ht, he, hp,
    show φ A = φ D * z from hA, map_mul, mul_right_inj' hb]

private theorem map_iterated_derivative (f : Series) (i : ℕ) :
    PowerSeries.map (Rat.castHom ℂ) (((PowerSeries.derivative ℚ)^[i]) f) =
      ((PowerSeries.derivative ℂ)^[i]) (PowerSeries.map (Rat.castHom ℂ) f) := by
  ext n
  simp only [PowerSeries.coeff_map, PowerSeries.coeff_iterate_derivative, map_mul, map_natCast]

private theorem map_polynomialAction {k : ℕ} (P : Fin (k+1) → ℚ[X]) (f : Series) :
    PowerSeries.map (Rat.castHom ℂ) (polynomialAction P f) =
      polynomialAction (fun i ↦ (P i).map (Rat.castHom ℂ)) (PowerSeries.map (Rat.castHom ℂ) f) := by
  have hc (p : ℚ[X]) : PowerSeries.map (Rat.castHom ℂ) (p:Series) =
      (p.map (Rat.castHom ℂ) : PowerSeries ℂ) := by
    ext n
    simp
  simp only [polynomialAction, map_sum, map_mul, map_iterated_derivative, hc]

/-- The coefficient embedding carries an inhomogeneous equation with its
prescribed right hand side to the corresponding equation over ℂ(z). -/
theorem operatorValue_complex {k : ℕ} {R : Fin (k+1) → RatFunc ℚ} {f : Series}
    {z : RatFunc ℚ} (h : operatorValue R f = (z:LaurentSeries ℚ)) :
    differentialValue (fun i ↦ ofRational (R i)) (PowerSeries.map (Rat.castHom ℂ) f) =
      (ofRational z : LaurentSeries ℂ) := by
  obtain ⟨D,A,P,hD,hP,hA⟩ := clear_with_target R z
  have hd := (Polynomial.map_ne_zero_iff (Rat.castHom ℂ).injective).mpr hD
  have hc (p : ℚ[X]) (w : RatFunc ℚ)
      (he : algebraMap ℚ[X] (RatFunc ℚ) p = algebraMap ℚ[X] (RatFunc ℚ) D * w) :
      algebraMap ℂ[X] (RatFunc ℂ) (p.map (Rat.castHom ℂ)) =
        algebraMap ℂ[X] (RatFunc ℂ) (D.map (Rat.castHom ℂ)) * ofRational w := by
    rw [← ofRational_poly, ← ofRational_poly, he, map_mul]
  apply (cleared_output_iff (fun i ↦ ofRational (R i)) _ (ofRational z)
    (P := fun i ↦ (P i).map (Rat.castHom ℂ)) hd (fun i ↦ hc _ _ (hP i)) (hc _ _ hA)).mpr
  rw [← map_polynomialAction, (cleared_output_iff R f z hD hP hA).mp h]
  ext n
  simp

private theorem project_coeff {k : ℕ} (P : Fin (k+1) → ℂ[X]) (f : Series)
    (φ : Module.Dual ℚ ℂ) (n : ℕ) :
    PowerSeries.coeff n (polynomialAction (fun i ↦ projectPoly φ (P i)) f) =
      φ (PowerSeries.coeff n (polynomialAction P (PowerSeries.map (Rat.castHom ℂ) f))) := by
  simp only [polynomialAction, map_sum, PowerSeries.coeff_mul, ← map_iterated_derivative]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  simp only [Polynomial.coeff_coe, projectPoly_coeff, PowerSeries.coeff_map, Rat.coe_castHom]
  simpa [Algebra.smul_def, mul_comm] using
    (φ.map_smul (PowerSeries.coeff j.2 (((PowerSeries.derivative ℚ)^[i.val]) f))
      ((P i).coeff j.1)).symm

private theorem projected_equation {k : ℕ} (P : Fin (k+1) → ℂ[X]) (f : Series)
    (φ : Module.Dual ℚ ℂ) (A : ℂ[X])
    (h : polynomialAction P (PowerSeries.map (Rat.castHom ℂ) f) = A) :
    polynomialAction (fun i ↦ projectPoly φ (P i)) f = (projectPoly φ A:Series) := by
  ext n
  rw [project_coeff, h, Polynomial.coeff_coe, Polynomial.coeff_coe, projectPoly_coeff]

/-- Extending the coefficient field to ℂ preserves all rational differential
order bounds, including zero. -/
theorem hasComplexOrderAtMost_iff (k : ℕ) (f : Series) :
    HasComplexOrderAtMost k f ↔ HasRationalOrderAtMost k f := by
  constructor
  · rintro ⟨R,⟨i,hi⟩,h⟩
    obtain ⟨D,A,P,hD,hP,hA⟩ := clear_with_target R 0
    have ha : A = 0 := RatFunc.algebraMap_injective ℂ (by rw [hA, mul_zero, map_zero])
    subst A
    have hp : P i ≠ 0 := by
      intro hz
      exact mul_ne_zero ((map_ne_zero_iff _ (RatFunc.algebraMap_injective ℂ)).mpr hD) hi
        (by rw [← hP,hz,map_zero])
    obtain ⟨φ,hφ⟩ := Module.Projective.exists_dual_ne_zero ℚ (leadingCoeff_ne_zero.mpr hp)
    let Q j := projectPoly φ (P j)
    have hq : Q i ≠ 0 := by
      intro hz
      exact hφ (by change (Q i).coeff (P i).natDegree = 0; rw [hz,coeff_zero])
    have he := (cleared_output_iff R _ _ hD hP hA).mp
      (show differentialValue R (PowerSeries.map (Rat.castHom ℂ) f) =
        algebraMap (RatFunc ℂ) (LaurentSeries ℂ) 0 by rw [h,map_zero])
    have hy : polynomialAction Q f = 0 := by
      ext n
      rw [show Q = fun j ↦ projectPoly φ (P j) from rfl, project_coeff,he]
      simp
    let ι := algebraMap ℚ[X] (RatFunc ℚ)
    refine ⟨fun j ↦ ι (Q j),⟨i,(map_ne_zero_iff ι (RatFunc.algebraMap_injective ℚ)).mpr hq⟩,?_⟩
    exact (rationalOperatorAnnihilates_iff_of_clear _ 1 Q one_ne_zero (fun _ ↦ by
      rw [map_one,one_mul]) f).mpr hy
  · rintro ⟨R,⟨i,hi⟩,h⟩
    refine ⟨fun j ↦ ofRational (R j),⟨i,(map_ne_zero_iff _ ofRational.injective).mpr hi⟩,?_⟩
    have he := operatorValue_complex (R := R) (f := f) (z := 0)
      (by rw [show operatorValue R f = 0 from h]; exact (map_zero _).symm)
    simpa using he

/-- Exact differential order is invariant under extension of the constants. -/
theorem least_complex_order_iff (μ : ℕ) (f : Series) :
    IsLeast {n | HasComplexOrderAtMost n f} μ ↔
      IsLeast {n | HasRationalOrderAtMost n f} μ := by
  simp only [hasComplexOrderAtMost_iff]

end
end BinomialPowerSums.DifferentialBound

/-! ## Descent of the two operator spaces -/

namespace BinomialPowerSums.DifferentialBound

open Polynomial Finset DifferentialEquation PrincipalAnnihilator
open scoped LaurentSeries PowerSeries RatFunc HahnSeries

noncomputable section

private abbrev COp (k : ℕ) := Fin (k+1) → RatFunc ℂ

/-- Extend a finite rational differential operator coefficient by coefficient. -/
def complexifyOperator {k : ℕ} (Q : Fin (k+1) → RatFunc ℚ) : Fin (k+1) → RatFunc ℂ :=
  fun i ↦ ofRational (Q i)

private theorem mem_of_projections {k : ℕ} (R : COp k) (D : ℂ[X]) (P : Fin (k+1) → ℂ[X])
    (hD : D ≠ 0)
    (hP : ∀ i, algebraMap ℂ[X] (RatFunc ℂ) (P i) = algebraMap ℂ[X] (RatFunc ℂ) D * R i)
    (U : Submodule (RatFunc ℂ) (COp k))
    (hU : ∀ φ : Module.Dual ℚ ℂ,
      complexifyOperator (fun j ↦ algebraMap ℚ[X] (RatFunc ℚ) (projectPoly φ (P j))) ∈ U) :
    R ∈ U := by
  classical
  let ι := algebraMap ℂ[X] (RatFunc ℂ)
  let b := Module.Free.chooseBasis ℚ ℂ
  let S := univ.biUnion (fun j ↦ (P j).support.biUnion
    (fun d ↦ (b.repr ((P j).coeff d)).support))
  have hS (j : Fin (k+1)) (d : ℕ) : (b.repr ((P j).coeff d)).support ⊆ S := by
    by_cases hd : d ∈ (P j).support
    · exact (subset_biUnion_of_mem (fun n ↦ (b.repr ((P j).coeff n)).support) hd).trans
        (subset_biUnion_of_mem (fun t ↦ (P t).support.biUnion
          (fun n ↦ (b.repr ((P t).coeff n)).support)) (mem_univ j))
    · simp [notMem_support_iff.mp hd]
  have hre (j : Fin (k+1)) : P j = ∑ i ∈ S,
      C (b i) * (projectPoly (b.coord i) (P j)).map (Rat.castHom ℂ) := by
    ext d
    simp only [finsetSum_coeff, coeff_C_mul, coeff_map, projectPoly_coeff, Rat.coe_castHom]
    let a := (P j).coeff d
    have he := b.linearCombination_repr a
    rw [Finsupp.linearCombination_apply, Finsupp.sum] at he
    change a = ∑ i ∈ S, b i * (b.repr a i:ℂ)
    rw [← sum_subset (hS j d) (fun i _ hi ↦ by simp [a,Finsupp.notMem_support_iff.mp hi])]
    simpa [Algebra.smul_def, mul_comm] using he.symm
  let T := fun i ↦ complexifyOperator (fun j ↦
    algebraMap ℚ[X] (RatFunc ℚ) (projectPoly (b.coord i) (P j)))
  have hv : ι D • R = ∑ i ∈ S, ι (C (b i)) • T i := by
    ext1 j
    rw [Pi.smul_apply, smul_eq_mul, ← show ι (P j) = ι D * R j from hP j,
      hre, map_sum, Finset.sum_apply]
    apply sum_congr rfl
    intro i _
    rw [Pi.smul_apply, smul_eq_mul, map_mul]
    exact congrArg (ι (C (b i)) * ·) (ofRational_poly (projectPoly (b.coord i) (P j))).symm
  have hm : ι D • R ∈ U := by
    rw [hv]
    exact U.sum_mem (fun i _ ↦ U.smul_mem _ (hU (b.coord i)))
  have hdn : ι D ≠ 0 := (map_ne_zero_iff ι (RatFunc.algebraMap_injective ℂ)).mpr hD
  simpa [smul_smul, hdn] using U.smul_mem (ι D)⁻¹ hm

private theorem descend_output {k : ℕ} (R : COp k) (f : Series) (z : RatFunc ℂ)
    (h : differentialValue R (PowerSeries.map (Rat.castHom ℂ) f) = (z:LaurentSeries ℂ))
    (U : Submodule (RatFunc ℂ) (COp k))
    (hU : ∀ (Q : Fin (k+1) → RatFunc ℚ) (w : RatFunc ℚ), operatorValue Q f = (w:LaurentSeries ℚ) →
      (z = 0 → w = 0) → complexifyOperator Q ∈ U) : R ∈ U := by
  obtain ⟨D,A,P,hD,hP,hA⟩ := clear_with_target R z
  refine mem_of_projections R D P hD hP U fun φ ↦ ?_
  have he := projected_equation P f φ A ((cleared_output_iff _ _ _ hD hP hA).mp h)
  let ι := algebraMap ℚ[X] (RatFunc ℚ)
  apply hU _ (ι (projectPoly φ A))
  · exact (cleared_output_iff _ _ _ (D := 1) (P := fun i ↦ projectPoly φ (P i))
      (A := projectPoly φ A) one_ne_zero (fun _ ↦ by rw [map_one,one_mul])
      (by rw [map_one,one_mul])).mpr he
  · intro hz
    have ha : A = 0 := RatFunc.algebraMap_injective ℂ (by rw [hA,hz,mul_zero,map_zero])
    have hp : projectPoly φ A = 0 := by ext n; simp [ha]
    rw [hp,map_zero]

private def complexAction (k : ℕ) (f : Series) :
    COp k →ₗ[RatFunc ℂ] LaurentSeries ℂ where
  toFun R := differentialValue R (PowerSeries.map (Rat.castHom ℂ) f)
  map_add' R S := by
    rw [differentialValue,differentialValue,differentialValue,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [Pi.add_apply, ← add_mul]
    exact congrArg (· * _) (map_add (algebraMap (RatFunc ℂ) (LaurentSeries ℂ)) (R i) (S i))
  map_smul' a R := by
    let ι := algebraMap (RatFunc ℂ) (LaurentSeries ℂ)
    simp only [differentialValue, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [Algebra.smul_def,mul_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    exact congrArg (· * _) (map_mul ι a (R i)) |>.trans (mul_assoc ..)

private def outputSpace (k : ℕ) (f : Series) : Submodule (RatFunc ℂ) (COp k) :=
  (Algebra.linearMap (RatFunc ℂ) (LaurentSeries ℂ)).range.comap (complexAction k f)

private theorem mem_outputSpace_iff {k : ℕ} (R : COp k) (f : Series) :
    R ∈ outputSpace k f ↔ ∃ z : RatFunc ℂ,
      differentialValue R (PowerSeries.map (Rat.castHom ℂ) f) = (z:LaurentSeries ℂ) := by
  exact ⟨fun ⟨z,h⟩ ↦ ⟨z,h.symm⟩,fun ⟨z,h⟩ ↦ ⟨z,h.symm⟩⟩

/-- The equivalence of rational output and homogeneous annihilation holds
for arbitrary operators over ℂ(z), including coefficients with poles. -/
theorem RationalOutputTransfer.complex {f g : Series} (h : RationalOutputTransfer f g)
    {k : ℕ} (R : Fin (k+1) → RatFunc ℂ) :
    (∃ z : RatFunc ℂ, differentialValue R (PowerSeries.map (Rat.castHom ℂ) g) =
      (z:LaurentSeries ℂ)) ↔ differentialValue R (PowerSeries.map (Rat.castHom ℂ) f) = 0 := by
  constructor
  · rintro ⟨z,hz⟩
    change R ∈ LinearMap.ker (complexAction k f)
    refine descend_output R g z hz _ fun Q w hw _ ↦ ?_
    have ha := (h _ Q).mp ⟨w,hw⟩
    change differentialValue (complexifyOperator Q) (PowerSeries.map (Rat.castHom ℂ) f) = 0
    have he := operatorValue_complex (R := Q) (f := f) (z := 0)
      (by rw [show operatorValue Q f = 0 from ha]; exact (map_zero _).symm)
    simp at he
    exact he
  · intro hr
    apply (mem_outputSpace_iff R g).mp
    refine descend_output R f 0 (by rw [hr]; exact (map_zero _).symm) _ fun Q w hw h0 ↦ ?_
    have ha : RationalOperatorAnnihilates Q f := by
      change operatorValue Q f = 0
      rw [hw,h0 rfl]
      exact map_zero _
    obtain ⟨t,ht⟩ := (h _ Q).mpr ha
    exact (mem_outputSpace_iff _ _).mpr ⟨ofRational t,operatorValue_complex ht⟩

/-- At each order bound, the complex rational-output space is precisely the
ℂ(z)-span of the rational left multiples of the monic minimal seed operator
of that order bound. -/
theorem InhomogeneousFormula.complex_principal {f g : Series} {μ : ℕ}
    {L : Fin (μ+1) → RatFunc ℚ} {z : RatFunc ℚ} (h : InhomogeneousFormula f g μ L z)
    {k : ℕ} (R : Fin (k+1) → RatFunc ℂ) :
    (∃ t : RatFunc ℂ, differentialValue R (PowerSeries.map (Rat.castHom ℂ) g) =
      (t:LaurentSeries ℂ)) ↔
    R ∈ Submodule.span (RatFunc ℂ) (complexifyOperator ''
      {P : Fin (k+1) → RatFunc ℚ | ∃ C,
        differentialRightProduct (differentialCoefficients L) C = differentialCoefficients P}) := by
  constructor
  · rintro ⟨t,ht⟩
    refine descend_output R g t ht _ fun Q w hw _ ↦ ?_
    exact Submodule.subset_span ⟨Q,(h.principal k Q).mp ⟨w,hw⟩,rfl⟩
  · intro hr
    apply (mem_outputSpace_iff R g).mp
    refine (Submodule.span_le.mpr ?_) hr
    rintro _ ⟨Q,hQ,rfl⟩
    obtain ⟨w,hw⟩ := (h.principal k Q).mpr hQ
    exact (mem_outputSpace_iff _ _).mpr ⟨ofRational w,operatorValue_complex hw⟩

/-- The same lifted monic coefficient vectors attain the least orders
over ℂ(z). In particular the computed right hand side is unchanged. -/
theorem InhomogeneousFormula.complex_orders {f g : Series} {μ : ℕ}
    {L : Fin (μ+1) → RatFunc ℚ} {z : RatFunc ℚ} (h : InhomogeneousFormula f g μ L z) :
    IsLeast {n | HasComplexOrderAtMost n f} μ ∧
    differentialValue (complexifyOperator L) (PowerSeries.map (Rat.castHom ℂ) f) = 0 ∧
    differentialValue (complexifyOperator L) (PowerSeries.map (Rat.castHom ℂ) g) =
      (ofRational z : LaurentSeries ℂ) ∧
    (z = 0 → IsLeast {n | HasComplexOrderAtMost n g} μ) ∧
    (z ≠ 0 → IsLeast {n | HasComplexOrderAtMost n g} (μ+1) ∧
      differentialValue (complexifyOperator (logarithmicLift L z))
        (PowerSeries.map (Rat.castHom ℂ) g) = 0) := by
  have ho {k : ℕ} {P : Fin (k+1) → RatFunc ℚ} {u : Series}
      (ha : RationalOperatorAnnihilates P u) :
      differentialValue (complexifyOperator P) (PowerSeries.map (Rat.castHom ℂ) u) = 0 := by
    have he := operatorValue_complex (R := P) (f := u) (z := 0)
      (by rw [show operatorValue P u = 0 from ha]; exact (map_zero _).symm)
    simp at he
    exact he
  exact ⟨(least_complex_order_iff _ _).mpr h.seedOrder, ho h.seedEquation,
    operatorValue_complex h.residual,
    fun h0 ↦ (least_complex_order_iff _ _).mpr (h.homogeneous h0).1,
    fun hn ↦ ⟨(least_complex_order_iff _ _).mpr (h.inhomogeneous hn).1,
      ho (h.inhomogeneous hn).2.2⟩⟩

end
end BinomialPowerSums.DifferentialBound

/-! # Canonical representatives and the homogeneous case of Proposition 11.1

An eventual decomposition determines a unique exact expansion including
the polynomial that records every finite initial change. This part is
unconditional for both families. The final criterion isolates the additional
input from Theorem 9.1 as a statement about the space of formal solutions.
-/

namespace BinomialPowerSums.DifferentialBound

open Polynomial Finset Filter FactorCriterion CompanionBasis Companions DifferentialEquation
open scoped LaurentSeries RatFunc

/-- The two coordinates record all the companion coefficients and the
polynomial of finite initial corrections. -/
def ExactExpansion {q : ℕ} (A : Fin q → ℕ → ℚ) (u : ℕ → ℚ)
    (p : (Fin q → ℚ) × ℚ[X]) : Prop :=
  ∀ n, u n = (∑ j, p.1 j * A j n) + p.2.coeff n

theorem ExactExpansion.eventually {q : ℕ} {A : Fin q → ℕ → ℚ} {u : ℕ → ℚ}
    {p : (Fin q → ℚ) × ℚ[X]} (hp : ExactExpansion A u p) :
    ∀ᶠ n in atTop, u n = ∑ j, p.1 j * A j n := by
  filter_upwards [eventually_gt_atTop p.2.natDegree] with n hn
  rw [hp n,coeff_eq_zero_of_natDegree_lt hn,add_zero]

/-- Every nonzero germ has a largest index with nonzero coefficient. -/
theorem ExactExpansion.last {q : ℕ} {A : Fin q → ℕ → ℚ} {u : ℕ → ℚ}
    {p : (Fin q → ℚ) × ℚ[X]} (hp : ExactExpansion A u p) (hn : ¬∀ᶠ n in atTop, u n = 0) :
    ∃ J : Fin q, p.1 J ≠ 0 ∧ ∀ j, p.1 j ≠ 0 → j.val ≤ J.val := by
  let S := univ.filter (fun j ↦ p.1 j ≠ 0)
  have hs : S.Nonempty := by
    by_contra h
    have h0 (j : Fin q) : p.1 j = 0 := by
      by_contra hj
      exact h ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
    exact hn (by simpa [h0] using hp.eventually)
  refine ⟨S.max' hs,(mem_filter.mp (S.max'_mem hs)).2,fun j hj ↦ ?_⟩
  exact S.le_max' j (mem_filter.mpr ⟨mem_univ _,hj⟩)

/-- The truncation threshold need not be the least one where the recurrence
is valid. Uniqueness gives the same polynomial for every threshold. -/
theorem existsUnique_exactExpansion {q : ℕ} {A : Fin q → ℕ → ℚ} {u : ℕ → ℚ}
    (hc : ∃! c : Fin q → ℚ, ∀ᶠ n in atTop, u n = ∑ j, c j * A j n) :
    ∃! p, ExactExpansion A u p := by
  obtain ⟨c,hc,hu⟩ := hc
  obtain ⟨N,hN⟩ := eventually_atTop.mp hc
  let H := PowerSeries.trunc N (PowerSeries.mk (fun n ↦ u n - ∑ j, c j * A j n))
  have he : ExactExpansion A u (c,H) := by
    intro n
    change u n = (∑ j, c j * A j n) + H.coeff n
    unfold H
    rw [PowerSeries.coeff_trunc, PowerSeries.coeff_mk]
    split_ifs with hn
    · ring
    · rw [add_zero,hN n (by omega)]
  refine ⟨(c,H),he,?_⟩
  rintro ⟨d,P⟩ hp
  have hd : d = c := hu d hp.eventually
  subst d
  have hP : P = H := by
    ext n
    exact add_left_cancel ((hp n).symm.trans (he n))
  rw [hP]

/-- Every rational solution of any least ordinary recurrence admits the
exact expansion of Section 11. This includes the zero germ. -/
theorem ordinary_exactExpansion {r d : ℕ} (hr : 2 ≤ r)
    (Q : Fin (d+1) → RatFunc ℂ) (hl : Q (Fin.last d) ≠ 0)
    (hm : HasLeastRecurrenceOrder (fun n ↦ (ordinary r n:ℂ)) d)
    (hf : Ann Q (fun n ↦ (ordinary r n:ℂ)))
    (u : ℕ → ℚ) (hu : Ann Q (fun n ↦ (u n:ℂ))) :
    ∃! p, ExactExpansion (fun j : Fin ((r+1)/2) ↦ ordinaryCompanion r j.val) u p := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  obtain ⟨M,hM,h⟩ := MinimalSolutionTransfer.clear_operator Q
  have hs := MinimalSolutionTransfer.ordinary_mem_span M ((hM (Fin.last d)).mpr hl)
    hm ((h _).mpr hf) ((h _).mpr hu)
  exact existsUnique_exactExpansion
    (rational_coordinates _ _ (ordinaryCompanion_linearIndependent s _) hs)

/-- Every rational solution of any least alternating recurrence admits the
same exact expansion in its own companions. -/
theorem alternating_exactExpansion {r d : ℕ} (hr : 2 ≤ r)
    (Q : Fin (d+1) → RatFunc ℂ) (hl : Q (Fin.last d) ≠ 0)
    (hm : HasLeastRecurrenceOrder (fun n ↦ (alternating r n:ℂ)) d)
    (hf : Ann Q (fun n ↦ (alternating r n:ℂ)))
    (u : ℕ → ℚ) (hu : Ann Q (fun n ↦ (u n:ℂ))) :
    ∃! p, ExactExpansion (fun j : Fin (r/2) ↦ alternatingCompanion r j.val) u p := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  obtain ⟨M,hM,h⟩ := MinimalSolutionTransfer.clear_operator Q
  have hs := MinimalSolutionTransfer.alternating_mem_span (s := s) (by omega) M
    ((hM (Fin.last d)).mpr hl) hm ((h _).mpr hf) ((h _).mpr hu)
  exact existsUnique_exactExpansion
    (rational_coordinates _ _ (alternatingCompanion_linearIndependent s) hs)

/-- The formal solution space assertion needed from Theorem 9.1, restricted
to rational series. Coefficients above the cutoff are padded with zeros. -/
def SeedSolutionSpan {q μ : ℕ} (A : Fin q → ℕ → ℚ) (L : Fin (μ+1) → RatFunc ℚ)
    (b : ℕ) : Prop :=
  ∀ v : ℕ → ℚ, RationalOperatorAnnihilates L (PowerSeries.mk v) ↔
    ∃ c : Fin q → ℚ, (∀ j, c j ≠ 0 → j.val ≤ b) ∧ ∀ n, v n = ∑ j, c j * A j n

/-- Conditional on the formal solution space in Theorem 9.1, the right hand
side vanishes exactly for the canonical representative with index at most
the stated cutoff. In the manuscript the cutoff is `(r-2)/4`. -/
theorem InhomogeneousFormula.zero_iff_canonical {f : Series} {u : ℕ → ℚ} {μ q b : ℕ}
    {L : Fin (μ+1) → RatFunc ℚ} {z : RatFunc ℚ}
    (h : InhomogeneousFormula f (PowerSeries.mk u) μ L z)
    {A : Fin q → ℕ → ℚ} (hs : SeedSolutionSpan A L b)
    (hu : ∃! p, ExactExpansion A u p) {p : (Fin q → ℚ) × ℚ[X]}
    (hp : ExactExpansion A u p) {J : Fin q} (hJ : p.1 J ≠ 0)
    (hm : ∀ j, p.1 j ≠ 0 → j.val ≤ J.val) :
    z = 0 ↔ p.2 = 0 ∧ J.val ≤ b := by
  constructor
  · intro hz
    obtain ⟨c,hc,he⟩ := (hs u).mp (h.homogeneous hz).2
    have he' : ExactExpansion A u (c,0) := by
      intro n
      simpa using he n
    have hpc : p = (c,0) := hu.unique hp he'
    subst p
    exact ⟨rfl,hc J hJ⟩
  · rintro ⟨h0,hb⟩
    have he : operatorValue L (PowerSeries.mk u) = 0 := by
      apply (hs u).mpr
      refine ⟨p.1,fun j hj ↦ (hm j hj).trans hb,fun n ↦ ?_⟩
      simpa [h0] using hp n
    exact (map_eq_zero_iff _ (algebraMap (RatFunc ℚ) (LaurentSeries ℚ)).injective).mp
      (h.residual.symm.trans he)

end BinomialPowerSums.DifferentialBound

/-! # The two quadratic families

Here the canonical condition is unconditional. The quadratic identity gives
a formal integrating factor for the first-order equation of the seed.
-/

namespace BinomialPowerSums.DifferentialBound

open DifferentialEquation CentralBinomialGeometry PowerSeries
open scoped PowerSeries LaurentSeries RatFunc Classical

noncomputable section

private theorem central_equation :
    ∃ P : Fin (1+1) → RatFunc ℚ, P 0 ≠ 0 ∧ ∀ f : Series,
      RationalOperatorAnnihilates P f ↔ (1 - 4 * X) * derivative ℚ f = 2 * f := by
  let Q : Fin (1+1) → Polynomial ℚ := ![-Polynomial.C 2, 1 - Polynomial.C 4 * Polynomial.X]
  let R i := algebraMap (Polynomial ℚ) (RatFunc ℚ) (Q i)
  refine ⟨R,(map_ne_zero_iff _ (RatFunc.algebraMap_injective ℚ)).mpr (by simp [Q]),fun f ↦ ?_⟩
  rw [rationalOperatorAnnihilates_iff_of_clear R 1 Q one_ne_zero
    (fun _ ↦ by rw [map_one,one_mul])]
  simp [Fin.sum_univ_two, Q, neg_add_eq_zero]
  rw [map_ofNat PowerSeries.C 2, map_ofNat PowerSeries.C 4, eq_comm]

private theorem scalar_of_central_equation (g : Series)
    (h : (1 - 4 * X) * derivative ℚ g = 2 * g) : g = C (constantCoeff g) * seed := by
  have he : g * (1 - 4 * X) * seed = C (constantCoeff g) := by
    have d4 : derivative ℚ (4 : Series) = 0 := (derivative ℚ).map_natCast 4
    apply PowerSeries.derivative.ext
    · simp only [Derivation.leibniz, map_sub, Derivation.map_one_eq_zero, derivative_C,
        d4, derivative_X, smul_eq_mul]
      linear_combination g * seed_differential + seed * h
    · simp [seed]
  calc
    g = g * ((1 - 4 * X) * seed^2) := by rw [seed_quadratic,mul_one]
    _ = C (constantCoeff g) * seed := by rw [← he]; ring

/-- When the rational output vanishes, all homogeneous equations agree. -/
theorem InhomogeneousFormula.annihilates_iff_of_zero {f g : Series} {k μ : ℕ}
    {L : Fin (μ+1) → RatFunc ℚ} {z : RatFunc ℚ} (h : InhomogeneousFormula f g μ L z)
    (hz : z = 0) (P : Fin (k+1) → RatFunc ℚ) :
    RationalOperatorAnnihilates P g ↔ RationalOperatorAnnihilates P f := by
  have he (v : Series) : RationalOperatorAnnihilates P v ↔
      differentialCoefficients P ∈ LinearMap.ker (formalJetMap v) := by
    change (∑ i, P i • laurentJet v i.val) = 0 ↔ _
    simp [differentialCoefficients,formalJetMap,laurentJet]
  obtain ⟨ho,hg⟩ := h.homogeneous hz
  rw [he,he,ker_formalJetMap_eq_differentialRightProduct_range ho hg (h.seedMonic ▸ one_ne_zero),
    ker_formalJetMap_eq_differentialRightProduct_range h.seedOrder h.seedEquation
      (h.seedMonic ▸ one_ne_zero)]

/-- For either quadratic family, the order is one for an exact scalar
multiple of the central binomial series and two after any nonzero finite
correction. Both sequences equal `n.centralBinom` by the quadratic identities. -/
theorem InhomogeneousFormula.central_cases {g : Series} {μ : ℕ}
    {L : Fin (μ+1) → RatFunc ℚ} {z : RatFunc ℚ} (h : InhomogeneousFormula seed g μ L z) :
    μ = 1 ∧ (z = 0 ↔ g = C (constantCoeff g) * seed) ∧
    IsLeast {n | HasRationalOrderAtMost n g}
      (if g = C (constantCoeff g) * seed then 1 else 2) := by
  classical
  obtain ⟨P,hP,hiff⟩ := central_equation
  have hp := (hiff seed).mpr seed_differential
  have hμ : μ = 1 := by
    have hb : μ ≤ 1 := h.seedOrder.2 ⟨P,⟨0,hP⟩,hp⟩
    by_contra hne
    have hzero : μ = 0 := by omega
    subst μ
    have hl : L 0 = 1 := h.seedMonic
    have hh : operatorValue L seed = 0 := h.seedEquation
    rw [operatorValue, Fin.sum_univ_one, hl] at hh
    change algebraMap (RatFunc ℚ) (LaurentSeries ℚ) 1 * HahnSeries.ofPowerSeries ℤ ℚ seed = 0 at hh
    rw [map_one,one_mul,map_eq_zero_iff _ (HahnSeries.ofPowerSeries_injective (Γ := ℤ))] at hh
    have hz := congrArg PowerSeries.constantCoeff hh
    simp [seed] at hz
  have hz : z = 0 ↔ g = C (constantCoeff g) * seed := by
    constructor
    · intro h0
      exact scalar_of_central_equation g ((hiff g).mp ((h.annihilates_iff_of_zero h0 P).mpr hp))
    · intro he
      by_contra hn
      have hg : RationalOperatorAnnihilates P g := by
        rw [he,hiff,Derivation.leibniz,derivative_C,smul_eq_mul,smul_eq_mul]
        linear_combination C (constantCoeff g) * seed_differential
      have hb : μ + 1 ≤ 1 := (h.inhomogeneous hn).1.2 ⟨P,⟨0,hP⟩,hg⟩
      omega
  refine ⟨hμ,hz,?_⟩
  split_ifs with he
  · simpa [hμ] using (h.homogeneous (hz.mpr he)).1
  · simpa [hμ] using (h.inhomogeneous (mt hz.mp he)).1

end
end BinomialPowerSums.DifferentialBound
