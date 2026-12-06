import BinomialPowerSums.AffineCechLifting
import Mathlib.CategoryTheory.Abelian.RightDerived
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor

/-! # Degree-one sheaf cohomology of the relative form terms

An injective resolution identifies the first derived functor of global sections
with cohomology in degree one. The preceding Čech correction supplies the
surjectivity onto sections of its first cycle sheaf.
-/

namespace BinomialPowerSums.AffineCechLifting

open CategoryTheory CategoryTheory.Limits
noncomputable section
universe u v
variable {C : Type u} [Category.{v} C] [Abelian C] [EnoughInjectives C]
variable {D : Type*} [Category* D] [Abelian D]
set_option backward.isDefEq.respectTransparency false

/-- If a left exact functor maps the last arrow of every short exact
extension starting in M to an epimorphism, its first right derived functor
vanishes on M. -/
theorem isZero_rightDerived_one_of_extensions (L : C ⥤ D) [L.Additive]
    [PreservesFiniteLimits L] (M : C)
    (h : ∀ (S : ShortComplex C), S.ShortExact → S.X₁ = M → Epi (L.map S.g)) :
    IsZero ((L.rightDerived 1).obj M) := by
  let I := InjectiveResolution.of M
  let Q := ShortComplex.mk _ _ (I.cocomplex.d_comp_d 0 1 2)
  let T := ShortComplex.mk _ _ I.ι_f_zero_comp_complex_d
  have heQ : Q.Exact := I.exact_succ 0
  have hz : I.ι.f 0 ≫ Q.toCycles = 0 := by
    rw [← cancel_mono Q.iCycles, Category.assoc, Q.toCycles_i, zero_comp]
    exact I.ι_f_zero_comp_complex_d
  let S := ShortComplex.mk _ _ hz
  let j : S ⟶ T := ShortComplex.homMk (𝟙 _) (𝟙 _) Q.iCycles
    (by simp [S,T]) (by simp [S,T,Q])
  have : Epi j.τ₁ := by change Epi (𝟙 _); infer_instance
  have : IsIso j.τ₂ := by change IsIso (𝟙 _); infer_instance
  have : Mono j.τ₃ := by change Mono Q.iCycles; infer_instance
  have heS : S.Exact := (ShortComplex.exact_iff_of_epi_of_isIso_of_mono j).mpr I.exact₀
  have hS : S.ShortExact := ShortComplex.ShortExact.mk' heS (inferInstanceAs (Mono (I.ι.f 0))) heQ.epi_toCycles
  have hE : Epi (L.map Q.toCycles) := h S hS rfl
  let Z := ShortComplex.mk _ _ Q.iCycles_g
  have heZ : Z.Exact := ShortComplex.exact_of_f_is_kernel _ Q.cyclesIsKernel
  have heLZ : (Z.map L).Exact := (((Functor.preservesFiniteLimits_tfae L).out 1 3 rfl rfl).mpr
    inferInstance Z ⟨heZ, inferInstanceAs (Mono Q.iCycles)⟩).1
  let g : Q ⟶ Z := ShortComplex.homMk Q.toCycles (𝟙 _) (𝟙 _)
    (by simp [Z]) (by simp [Z])
  let k := L.mapShortComplex.map g
  have : Epi k.τ₁ := hE
  have : IsIso k.τ₂ := by change IsIso (L.map (𝟙 _)); infer_instance
  have : Mono k.τ₃ := by change Mono (L.map (𝟙 _)); infer_instance
  have hex : (Q.map L).Exact := (ShortComplex.exact_iff_of_epi_of_isIso_of_mono k).mpr heLZ
  apply IsZero.of_iso _ (I.isoRightDerivedObj L 1)
  erw [← HomologicalComplex.exactAt_iff_isZero_homology]
  exact (HomologicalComplex.exactAt_iff' _ 0 1 2 (by simp) (by simp)).mpr hex


open AffineRegular RelativeTopDeRham RelativeFormFaces
open AlgebraicGeometry TopologicalSpace Opposite

/-- The first right derived functor of global sections vanishes on every
exterior degree of the sheaf of relative forms on the chart. -/
theorem chart_isZero_rightDerived_one {K : Type u} [Field K] {t c : ℕ}
    (B : MvPolynomial (Index t c) K) (q : ℕ) :
    IsZero (((globalSectionsFunctor K (OpenRing B)).rightDerived 1).obj (chartFormTerm B q)) := by
  let : PreservesLimits (globalSectionsFunctor K (OpenRing B)) :=
    inferInstanceAs (PreservesLimits (sheafToPresheaf _ (ModuleCat K) ⋙
      (evaluation _ _).obj (op (⊤ : Opens (PrimeSpectrum.Top (OpenRing B))))))
  exact isZero_rightDerived_one_of_extensions _ _ (chart_epi_sections B q)

end
end BinomialPowerSums.AffineCechLifting
