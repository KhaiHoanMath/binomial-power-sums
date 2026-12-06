import Mathlib.CategoryTheory.Abelian.RightDerived
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor

/-! # An acyclic class criterion for higher right derived functors

A class closed under cokernels of embeddings into injectives is acyclic for
a left exact functor if all extensions beginning in the class stay exact.
The argument applies the criterion to the successive cycle objects of an
injective resolution.
-/

namespace BinomialPowerSums.AffineCechLifting
open CategoryTheory CategoryTheory.Limits
noncomputable section
universe u v
variable {C : Type u} [Category.{v} C] [Abelian C]
variable {D : Type*} [Category* D] [Abelian D]
set_option backward.isDefEq.respectTransparency false

theorem cycle_zero (Q : ShortComplex C) {X : C} (f : X ⟶ Q.X₁) (hz : f ≫ Q.f = 0) :
    f ≫ Q.toCycles = 0 := by
  rw [← cancel_mono Q.iCycles, Category.assoc, Q.toCycles_i, zero_comp, hz]

theorem cycle_extension (Q : ShortComplex C) (heQ : Q.Exact) {X : C}
    (f : X ⟶ Q.X₁) [Mono f] (hz : f ≫ Q.f = 0)
    (he : (ShortComplex.mk f Q.f hz).Exact) :
    (ShortComplex.mk f Q.toCycles (cycle_zero Q f hz)).ShortExact := by
  let T := ShortComplex.mk f Q.f hz
  let S := ShortComplex.mk f Q.toCycles (cycle_zero Q f hz)
  let j : S ⟶ T := ShortComplex.homMk (𝟙 _) (𝟙 _) Q.iCycles (by simp [S,T]) (by simp [S,T])
  have : Epi j.τ₁ := by change Epi (𝟙 _); infer_instance
  have : IsIso j.τ₂ := by change IsIso (𝟙 _); infer_instance
  have : Mono j.τ₃ := by change Mono Q.iCycles; infer_instance
  exact ShortComplex.ShortExact.mk' ((ShortComplex.exact_iff_of_epi_of_isIso_of_mono j).mpr he)
    (inferInstanceAs (Mono f)) heQ.epi_toCycles

theorem exact_map_of_epi_cycles (L : C ⥤ D) [L.Additive] [PreservesFiniteLimits L]
    (Q : ShortComplex C) (h : Epi (L.map Q.toCycles)) : (Q.map L).Exact := by
  let Z := ShortComplex.mk _ _ Q.iCycles_g
  have he : Z.Exact := ShortComplex.exact_of_f_is_kernel _ Q.cyclesIsKernel
  have hZ : (Z.map L).Exact := (((Functor.preservesFiniteLimits_tfae L).out 1 3 rfl rfl).mpr
    inferInstance Z ⟨he, inferInstanceAs (Mono Q.iCycles)⟩).1
  let g : Q ⟶ Z := ShortComplex.homMk Q.toCycles (𝟙 _) (𝟙 _) (by simp [Z]) (by simp [Z])
  let k := L.mapShortComplex.map g
  have : Epi k.τ₁ := h
  have : IsIso k.τ₂ := by change IsIso (L.map (𝟙 _)); infer_instance
  have : Mono k.τ₃ := by change Mono (L.map (𝟙 _)); infer_instance
  exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono k).mpr hZ

/-- If each short exact extension beginning in a class maps to a right
epimorphism, and the class is closed under injective cokernels, then every
positive right derived functor vanishes on the class. -/
theorem isZero_rightDerived_succ_of_acyclicClass [EnoughInjectives C] (L : C ⥤ D) [L.Additive]
    [PreservesFiniteLimits L] (P : C → Prop)
    (epi : ∀ (S : ShortComplex C), S.ShortExact → P S.X₁ → Epi (L.map S.g))
    (closed : ∀ (S : ShortComplex C), S.ShortExact → Injective S.X₂ → P S.X₁ → P S.X₃)
    (M : C) (hM : P M) (n : ℕ) : IsZero ((L.rightDerived (n+1)).obj M) := by
  let I := InjectiveResolution.of M
  let Q (j : ℕ) := ShortComplex.mk _ _ (I.cocomplex.d_comp_d j (j+1) (j+2))
  have he (j : ℕ) : (Q j).Exact := I.exact_succ j
  let S₀ := ShortComplex.mk _ _ (cycle_zero (Q 0) _ I.ι_f_zero_comp_complex_d)
  have h₀ : S₀.ShortExact := cycle_extension _ (he 0) _ _ I.exact₀
  let S (j : ℕ) := ShortComplex.mk _ _ (cycle_zero (Q (j+1)) _ (Q j).iCycles_g)
  have hs (j : ℕ) : (S j).ShortExact := cycle_extension (Q (j+1)) (he _) (Q j).iCycles (Q j).iCycles_g
    (ShortComplex.exact_of_f_is_kernel (ShortComplex.mk (Q j).iCycles (Q j).g (Q j).iCycles_g) (Q j).cyclesIsKernel)
  have hp (j : ℕ) : P (Q j).cycles := by
    induction j with
    | zero => exact closed S₀ h₀ (inferInstanceAs (Injective (I.cocomplex.X 0))) hM
    | succ j ih => exact closed (S j) (hs j) (inferInstanceAs (Injective (I.cocomplex.X (j+1)))) ih
  have hepi : Epi (L.map (Q n).toCycles) := by
    cases n with
    | zero => exact epi S₀ h₀ hM
    | succ n => exact epi (S n) (hs n) (hp n)
  apply IsZero.of_iso _ (I.isoRightDerivedObj L _)
  erw [← HomologicalComplex.exactAt_iff_isZero_homology]
  exact (HomologicalComplex.exactAt_iff' _ n (n+1) (n+2) (by simp) (by simp)).mpr
    (exact_map_of_epi_cycles L (Q n) hepi)
end
end BinomialPowerSums.AffineCechLifting
