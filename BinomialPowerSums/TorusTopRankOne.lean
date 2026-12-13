import BinomialPowerSums.TorusLaurentDensities
import BinomialPowerSums.TorusBlockTopComparison

/-! # Top de Rham classes of the actual principal-open torus

Only the logarithmic volume character survives the quotient by exact
ordinary-volume forms. Its coefficient is the shifted constant term, and
the parameter derivative fixes its class. Thus the scalar connection
surjects horizontally onto the top cohomology of this actual affine torus.
-/

namespace BinomialPowerSums.TorusLaurentDensities
open RelativeTopDeRham RelativePeriodAlgebra TorusResidue PeriodSubquotient
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {K : Type} [Field K] [CharZero K] {d : ℕ}

private abbrev cls : Ring K d →ₗ[K] OpenTop (1 : PolynomialRing K d) :=
  topClass (RelativeTopDeRham.coordinate (1 : PolynomialRing K d))
    (fiberDerivative (polarPolynomial (1 : PolynomialRing K d)))

/-- The actual logarithmic volume class. -/
def volumeClass : OpenTop (1 : PolynomialRing K d) :=
  cls (character (K := K) (fun _ : Fin d => -1) : Ring K d)

/-- Taking the Laurent coefficient of the logarithmic volume character
computes every top class in the original ordinary-volume presentation. -/
theorem evaluate_class (f : Laurent K d) :
    cls (evaluate f)=f.coeff (fun _ => -1) • (volumeClass : OpenTop (1 : PolynomialRing K d)) := by
  classical
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg => simp [map_add,hf,hg,add_smul]
  | single m a =>
    by_cases hm : m=fun _ => -1
    · subst m
      simp [volumeClass]
    · have hz : cls (character (K := K) m : Ring K d)=0 :=
        (Submodule.Quotient.mk_eq_zero _).mpr (character_exact hm)
      simp [hm,hz]

/-- A scalar multiple of the logarithmic volume form. -/
def scalarClass : K →ₗ[K] OpenTop (1 : PolynomialRing K d) :=
  LinearMap.toSpanSingleton K _ volumeClass

theorem scalarClass_surjective : Function.Surjective (scalarClass (K := K) (d := d)) := by
  intro x
  obtain ⟨a,rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨f,rfl⟩ := evaluate_surjective a
  exact ⟨f.coeff (fun _ => -1),(evaluate_class f).symm⟩

variable [Differential K]
attribute [local instance 2000] Ring.toIntAlgebra

omit [CharZero K] in
private theorem parameter_character (m : Fin d → ℤ) :
    parameterDerivative (polarPolynomial (1 : PolynomialRing K d))
      (character (K := K) m : Ring K d)=0 := by
  let D := parameterDerivative (polarPolynomial (1 : PolynomialRing K d))
  have hu (i : Fin d) : D (coordinateUnit (K := K) i : Ring K d)=0 := by
    rw [coordinateUnit_val]
    exact parameter_coordinate _ _
  have h := UnitCharacterDerivation.product_eigen D Finset.univ
    (fun i => ((coordinateUnit i ^ m i : (Ring K d)ˣ) : Ring K d)) (fun _ => 0) (by
      intro i _
      simpa using UnitCharacterDerivation.integer_eigen D (coordinateUnit i) 0
        (by simpa using hu i) (m i))
  simpa [character,Units.coe_prod] using h

omit [CharZero K] in
theorem volumeClass_horizontal :
    (openConnection (1 : PolynomialRing K d)).deriv volumeClass=0 := by
  change cls (parameterDerivative (polarPolynomial (1 : PolynomialRing K d))
    (character (K := K) (fun _ : Fin d => -1) : Ring K d))=0
  rw [parameter_character,map_zero]

omit [CharZero K] in
/-- The scalar presentation preserves the canonical parameter connection. -/
theorem scalarClass_horizontal :
    (scalarConnection (K := K)).Horizontal (openConnection (1 : PolynomialRing K d)) scalarClass := by
  intro a
  change Differential.deriv a • volumeClass=
    (openConnection (1 : PolynomialRing K d)).deriv (a • volumeClass)
  rw [Connection.leibniz,volumeClass_horizontal,smul_zero,add_zero]

theorem scalar_top_mem {P : DifferentialProperty.{0,0} K} (hP : SerreClosed P)
    (h : P (scalarConnection (K := K))) : P (openConnection (1 : PolynomialRing K d)) :=
  hP.of_horizontal_surjective _ _ scalarClass scalarClass_horizontal scalarClass_surjective h

end
end BinomialPowerSums.TorusLaurentDensities
