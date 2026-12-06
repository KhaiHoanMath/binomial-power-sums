import BinomialPowerSums.DivisorialLogRestriction
import BinomialPowerSums.UniversalLogWeightDifferential

/-! # The divisorial local generators already form a presheaf subcomplex
Restriction preserves inverted functions. Exterior differentiation of a
logarithmic wedge only introduces a regular differential of its coefficient.
Thus taking the generated subcomplex does not enlarge the local modules.
-/
namespace BinomialPowerSums.DivisorialLog
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite GeneratedFormSheaf UniversalExterior
open scoped ExteriorAlgebra
noncomputable section
universe u
variable {K : Type u} [Field K] {X : Scheme.{u}} (p : X ⟶ Spec (.of K)) (U : Opens X)
set_option backward.isDefEq.respectTransparency false

private abbrev M := (Opens.map U.inclusion' ⋙ U.isOpenEmbedding.functor).op
private abbrev Γp := SchemeForms.regularAlgebras p
private def restrictionArrow (V : (Opens X)ᵒᵖ) : V ⟶ (M U).obj V :=
  (homOfLE (show ((M U).obj V).unop ≤ V.unop by
    change U.isOpenEmbedding.functor.obj ((Opens.map U.inclusion').obj V.unop) ≤ V.unop
    rw [Opens.functor_map_eq_inf]
    exact inf_le_left)).op
private abbrev rho (V : (Opens X)ᵒᵖ) := ((Γp p).map (restrictionArrow U V)).hom
private abbrev eta (n : ℕ) (V : (Opens X)ᵒᵖ) :=
  (toSheafify (Opens.grothendieckTopology (TopCat.of X)) (formPresheaf (Γp p) n)).app ((M U).obj V)

private def localModule (w n : ℕ) (V : (Opens X)ᵒᵖ) : Submodule K ((onComplement p U n).obj V) :=
  (ringWeight (rho p U V) n w).map (eta p U n V).hom

private theorem mem_localModule (w n : ℕ) (V : (Opens X)ᵒᵖ) (x) :
    x ∈ localModule p U w n V ↔ x ∈ generators p U w n V := Iff.rfl

private theorem restrict_localModule (w n : ℕ) {V W : (Opens X)ᵒᵖ} (i : V ⟶ W) x
    (hx : x ∈ localModule p U w n V) : (onComplement p U n).map i x ∈ localModule p U w n W := by
  obtain ⟨a,ha,rfl⟩ := hx
  let b := ((Γp p).map i).hom
  let s := ((Γp p).map ((M U).map i)).hom
  have h : (rho p U W).comp b = s.comp (rho p U V) := by
    change (((Γp p).map i) ≫ ((Γp p).map (restrictionArrow U W))).hom =
      (((Γp p).map (restrictionArrow U V)) ≫ ((Γp p).map ((M U).map i))).hom
    rw [← Functor.map_comp, ← Functor.map_comp]
    rfl
  refine ⟨pullForm s n a, ringWeight_pullback _ _ b s h n w ha, ?_⟩
  exact congrArg (fun g : (formPresheaf (Γp p) n).obj ((M U).obj V) ⟶ _ => g a)
    ((toSheafify _ (formPresheaf (Γp p) n)).naturality ((M U).map i))

private theorem differential_localModule (w n : ℕ) (V : (Opens X)ᵒᵖ) x (hx : x ∈ localModule p U w n V) :
    (onComplementD p U n).app V x ∈ localModule p U w (n+1) V := by
  obtain ⟨a,ha,rfl⟩ := hx
  let A := (Γp p).obj V
  let S := (Γp p).obj ((M U).obj V)
  let f := rho p U V
  letI : Algebra A S := f.toRingHom.toAlgebra
  letI : IsScalarTower K A S := IsScalarTower.of_algebraMap_eq fun c => (f.commutes c).symm
  let v := fun c : {a : A // IsUnit (f a)} => c.property.unit
  refine ⟨KaehlerDifferential.deRhamDifferential (A := K) n a, LogBoundary.universalD_weight (A := A) v n w ha, ?_⟩
  exact congrArg (fun g : (formPresheaf (Γp p) n).obj ((M U).obj V) ⟶ _ => g a)
    (NatTrans.congr_app (toSheafify_naturality _ (presheafDifferential (Γp p) n)) ((M U).obj V))

/-- Actual membership is computed by weighted wedges in the rings of sections. -/
theorem member_iff_generator (w n : ℕ) (V : (Opens X)ᵒᵖ) (x) :
    Member (onComplement p U) (onComplementD p U) (generators p U w) n V x ↔ x ∈ generators p U w n V := by
  refine ⟨fun hx => (mem_localModule p U w n V x).mp ?_, .generator n V x⟩
  exact ((generated_le_iff _ _ _ (localModule p U w) (restrict_localModule p U w)
    (differential_localModule p U w)).mpr (fun q W y => (mem_localModule p U w q W y).mpr)) n V hx

end
end BinomialPowerSums.DivisorialLog
