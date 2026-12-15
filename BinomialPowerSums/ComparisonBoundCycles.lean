import BinomialPowerSums.ComparisonBoundProducts

/-!
# One-form functionals modulo exact forms

A cohomology functional extends to a linear functional on all one-forms
annihilating exact forms. In an affine coordinate x, polynomial multiples
of dx and poles of order at least two have zero value. This leaves only
the simple poles.
-/

namespace BinomialPowerSums.AffineComparison

open GeometricObstruction.Ramified.Arithmetic QuarticJet QuarticJet.Frobenius Filter
open CategoryTheory
open UniversalExterior KaehlerDifferential RelativePeriodAlgebra PeriodSubquotient
open scoped ExteriorAlgebra Classical
noncomputable section
local notation "K" => RatFunc ℚ
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance 2500] AffineKatzOda.rationalTower
attribute [local instance] baseAlgebra HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
set_option maxRecDepth 5000

namespace PartialFractions

variable {A : Type} [CommRing A] [Algebra K A] {I : Type}


abbrev dx (x : A) := exactWedge K (fun _ : Fin 1 => x)

theorem one_form {v : Fin 1 → A} {x b : A} (h : D K A (v 0) = b • D K A x) :
    exactWedge K v = b • dx x := by
  apply (exteriorPower.oneEquiv A Ω[A⁄K]).injective
  rw [map_smul,dx,exactWedge,exactWedge,exteriorPower.oneEquiv_ιMulti,
    exteriorPower.oneEquiv_ιMulti]
  exact h

theorem extend (f : Module.Dual K (H A 0)) :
    ∃ F : Module.Dual K (Rel A 1), (∀ y : cycles A 0, F y.val = f (classOf A 0 y)) ∧
      ∀ x : A, F (dx x) = 0 := by
  obtain ⟨F,hF⟩ := (f.comp (classOf A 0)).exists_extend
  have he (y : cycles A 0) : F y.val = f (classOf A 0 y) := LinearMap.congr_fun hF y
  refine ⟨F,he,fun x => ?_⟩
  let u := x • exactWedge K (fun _ : Fin 0 => (0 : A))
  have hu : d A 0 u = dx x := by
    rw [d,show u = _ from rfl,d_exactWedge]
    congr 1
    funext i
    fin_cases i
    rfl
  let y : cycles A 0 := ⟨d A 0 u,deRhamDifferential_comp_self 0 u⟩
  have hz : classOf A 0 y = 0 := by
    change affineEquiv A 0 (Submodule.Quotient.mk y) = 0
    have hmem : y ∈ boundariesInCycles (d A 0) (d A 1) := ⟨u,rfl⟩
    rw [(Submodule.Quotient.mk_eq_zero _).mpr hmem,map_zero]
  rw [← hu,show d A 0 u = y.val from rfl,he,hz,map_zero]

variable {F : Module.Dual K (Rel A 1)} (hF : ∀ x : A, F (dx x) = 0)

include hF in
theorem positive_powers (x : A) (n : ℕ) : F (x^n • dx x) = 0 := by
  have he : dx (x^(n+1)) = (n+1) • (x^n • dx x) := by
    apply (exteriorPower.oneEquiv A Ω[A⁄K]).injective
    rw [map_nsmul,map_smul,dx,dx,exactWedge,exactWedge,exteriorPower.oneEquiv_ιMulti,
      exteriorPower.oneEquiv_ιMulti,Derivation.leibniz_pow,Nat.add_sub_cancel]
  have hz := hF (x^(n+1))
  rw [he,map_nsmul,nsmul_eq_mul] at hz
  exact (mul_eq_zero.mp hz).resolve_left (by exact_mod_cast Nat.succ_ne_zero n)

theorem inverse_derivative {x y : A} {a : K} (h : y * (x - algebraMap K A a) = 1) :
    D K A y = (-y^2) • D K A x := by
  have he := congrArg (fun w => y • D K A w) h
  simp only [Derivation.leibniz,map_sub,Derivation.map_algebraMap,sub_zero,
    Derivation.map_one_eq_zero,smul_add,smul_smul,smul_zero] at he
  rw [h,one_smul] at he
  rw [neg_smul,pow_two]
  exact eq_neg_of_add_eq_zero_right he

include hF in
theorem negative_powers {x y : A} {a : K} (h : y * (x - algebraMap K A a) = 1)
    (n : ℕ) : F (y^(n+2) • dx x) = 0 := by
  have hy : dx y = (-y^2) • dx x := one_form (v:=fun _ => y) (inverse_derivative h)
  have he := positive_powers hF y n
  rw [hy,smul_smul,mul_neg,← pow_add,neg_smul,map_neg,neg_eq_zero] at he
  exact he

end PartialFractions

end
end BinomialPowerSums.AffineComparison
