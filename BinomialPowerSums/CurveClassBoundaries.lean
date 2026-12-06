import BinomialPowerSums.CurveFormClass
import BinomialPowerSums.HypercohomologyEdgeMono
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-! # A regular one-form has zero class exactly when it has a primitive -/

namespace BinomialPowerSums.OpenHypercohomology
open CategoryTheory Limits TopologicalSpace
noncomputable section
universe u
variable {k : Type u} [Field k] {X : TopCat.{u}}
set_option backward.isDefEq.respectTransparency false
attribute [local instance] HasDerivedCategory.standard

/-- In degree one the class of a closed section vanishes exactly when it is
the differential of a section over the very same open. -/
theorem closedClass_one_eq_zero_iff (F : CochainComplex.Plus (Sheaves k X)) [F.obj.IsStrictlyGE 0]
    (U : Opens X) {T : ModuleCat.{u} k} (w : T ⟶ (sectionComplex F U).X 1)
    (hw : w ≫ (sectionComplex F U).d 1 2 = 0) (a : T) :
    closedClass F U 1 w hw a = 0 ↔ ∃ b, (sectionComplex F U).d 0 1 b = w a := by
  let C := sectionComplex F U
  have hn : (ComplexShape.up ℤ).next 1 = 2 := (ComplexShape.up ℤ).next_eq' (by decide)
  have hp : (ComplexShape.up ℤ).prev 1 = 0 := (ComplexShape.up ℤ).prev_eq' (by decide)
  let v := C.liftCycles w 2 hn hw
  let S := ShortComplex.mk (C.toCycles 0 1) (C.homologyπ 1) (C.toCycles_comp_homologyπ 0 1)
  have hs : S.Exact := ShortComplex.exact_of_g_is_cokernel S (C.homologyIsCokernel 0 1 hp)
  have hi := (ModuleCat.mono_iff_injective (comparison F U 1)).mp (mono_comparison_one F U)
  have hcy (b : C.X 0) : C.toCycles 0 1 b = v a ↔ C.d 0 1 b = w a := by
    have inj := (ModuleCat.mono_iff_injective (C.iCycles 1)).mp inferInstance
    have h₁ : C.iCycles 1 (C.toCycles 0 1 b) = C.d 0 1 b :=
      congrArg (fun m : C.X 0 ⟶ C.X 1 ↦ m b) (C.toCycles_i 0 1)
    have h₂ : C.iCycles 1 (v a) = w a :=
      congrArg (fun m : T ⟶ C.X 1 ↦ m a) (C.liftCycles_i w 2 hn hw)
    rw [← h₁, ← h₂, inj.eq_iff]
  change comparison F U 1 (C.homologyπ 1 (v a)) = 0 ↔ _
  constructor
  · intro h
    have hz := hi (h.trans (map_zero (comparison F U 1).hom).symm)
    obtain ⟨b,hb⟩ := (ShortComplex.moduleCat_exact_iff S).mp hs (v a) hz
    exact ⟨b,(hcy b).mp hb⟩
  · rintro ⟨b,hb⟩
    rw [← (hcy b).mpr hb]
    have hz : C.homologyπ 1 (C.toCycles 0 1 b) = 0 :=
      congrArg (fun m : C.X 0 ⟶ C.homology 1 ↦ m b) (C.toCycles_comp_homologyπ 0 1)
    rw [hz, map_zero]

end
end BinomialPowerSums.OpenHypercohomology

namespace BinomialPowerSums.SchemeForms
open CategoryTheory TopologicalSpace Opposite AlgebraicGeometry OpenHypercohomology
open scoped AlgebraicGeometry
noncomputable section
universe u
variable {K : Type u} [Field K] {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of K))
set_option backward.isDefEq.respectTransparency false
attribute [local instance] HasDerivedCategory.standard
private abbrev emb := ComplexShape.embeddingUpNat

/-- A regular one-form on an open gives zero in the hypercohomology of
O → Ω¹ exactly when it is the differential of an actual regular function
on that open. -/
theorem regularFormClass_eq_zero_iff (U : Opens X) (w : (omegaSheaf p).obj.obj (op U)) :
    regularFormClass p U w = 0 ↔ ∃ a : (regularAlgebras p).obj (op U),
      regularize p U (KaehlerDifferential.D K ((regularAlgebras p).obj (op U)) a) = w := by
  let Γ := sections K (X := TopCat.of X) U
  let C := sectionComplex (boundedCurve p) U
  let e₀ := Γ.mapIso ((curveComplex p).extendXIso emb (i := 0) rfl)
  let e₁ := Γ.mapIso ((curveComplex p).extendXIso emb (i := 1) rfl)
  have hd : C.d 0 1 = e₀.hom ≫ Γ.map (sheafD p) ≫ e₁.inv := by
    change Γ.map (((curveComplex p).extend emb).d 0 1) = _ 
    rw [(curveComplex p).extend_d_eq emb (i' := (0 : ℤ)) (j' := (1 : ℤ)) (i := 0) (j := 1) rfl rfl]
    have hg : (curveComplex p).d 0 1 = sheafD p := CochainComplex.of_d (curveTerm p) (curveDifferential p) 0
    rw [hg, Functor.map_comp, Functor.map_comp]
    rfl
  let τ := toSheafify (Opens.grothendieckTopology X) (functionsPresheaf p)
  have : IsIso τ := isIso_toSheafify _ (functionsPresheaf_isSheaf p)
  let e := asIso (τ.app (op U))
  have hD (a : (regularAlgebras p).obj (op U)) : Γ.map (sheafD p) (e.hom a) =
      regularize p U (KaehlerDifferential.D K ((regularAlgebras p).obj (op U)) a) :=
    congrArg (fun m : (functionsPresheaf p).obj (op U) ⟶ (omegaSheaf p).obj.obj (op U) ↦ m a)
      (NatTrans.congr_app (toSheafify_naturality _ (presheafD p)) (op U)).symm
  rw [show regularFormClass p U w = 0 ↔ ∃ b : C.X 0, C.d 0 1 b = e₁.inv w by
    unfold regularFormClass
    apply closedClass_one_eq_zero_iff]
  constructor
  · rintro ⟨b,hb⟩
    obtain ⟨a,ha⟩ := (ModuleCat.epi_iff_surjective e.hom).mp inferInstance (e₀.hom b)
    refine ⟨a,?_⟩
    rw [← hD, ha]
    apply (ModuleCat.mono_iff_injective e₁.inv).mp inferInstance
    rw [hd] at hb
    exact hb
  · rintro ⟨a,ha⟩
    refine ⟨e₀.inv (e.hom a),?_⟩
    rw [hd]
    change e₁.inv (Γ.map (sheafD p) (e₀.hom (e₀.inv (e.hom a)))) = e₁.inv w
    have hc : e₀.hom (e₀.inv (e.hom a)) = e.hom a :=
      congrArg (fun m : (Γ.obj (functionsSheaf p)) ⟶ _ ↦ m (e.hom a)) e₀.inv_hom_id
    rw [hc, hD, ha]

end
end BinomialPowerSums.SchemeForms
