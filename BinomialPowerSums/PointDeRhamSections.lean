import BinomialPowerSums.KatzOdaScalar
import BinomialPowerSums.UniversalAffineStructure
import BinomialPowerSums.VectorSheafCycleClasses

/-! # Global sections of degree zero on the parameter point

Sheafification does not change the value of a presheaf on the whole
one-point space. The absolute unit form is closed, and its projection
generates all relative sections freely over the parameter field. -/

namespace BinomialPowerSums.PointGaussManin
open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace UniversalExterior
open ParameterCotangent AffineRegular VectorSheafScalars KaehlerDifferential
open scoped ExteriorAlgebra
noncomputable section
local notation "K" => RatFunc ℚ
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option maxRecDepth 5000

section Point
variable {X : TopCat.{0}} [Unique X] (P : X.Presheaf (ModuleCat.{0} ℚ))
local notation "J" => Opens.grothendieckTopology X

private theorem top_of_default (U : Opens X) (h : default ∈ U) : U = ⊤ := by
  apply top_unique
  intro x _
  rwa [Subsingleton.elim x default]

/-- Local bijectivity forces bijectivity on the unique nonempty open
of a one-point space. -/
theorem toSheafify_top_bijective :
    Function.Bijective ((toSheafify J P).app (op ⊤)) := by
  constructor
  · intro x y h
    obtain ⟨U,f,hf,hu⟩ := CategoryTheory.Presheaf.equalizerSieve_mem J
      (toSheafify J P) x y h default (show default ∈ (⊤ : Opens X) from trivial)
    change P.map f.op x = P.map f.op y at hf
    have ht := top_of_default U hu
    subst U
    rw [Subsingleton.elim f (𝟙 _), op_id, P.map_id] at hf
    exact hf
  · intro x
    obtain ⟨U,f,⟨y,hy⟩,hu⟩ := CategoryTheory.Presheaf.imageSieve_mem J
      (toSheafify J P) x default (show default ∈ (⊤ : Opens X) from trivial)
    have ht := top_of_default U hu
    subst U
    change (toSheafify J P).app _ y = (sheafify J P).map f.op x at hy
    rw [Subsingleton.elim f (𝟙 _), op_id, (sheafify J P).map_id] at hy
    exact ⟨y,hy⟩

end Point

abbrev point := PrimeSpectrum.Top K
abbrev algebraPresheaf := affineAlgebras K K
abbrev relative := relativeOverBase (k := ℚ) algebraPresheaf
abbrev absolute := fromAlgebraPresheaf (algebraPresheaf ⋙ lowerAlgebras ℚ K)
abbrev proj : absolute ⟶ relative := baseProjectionSheafComplex (k := ℚ) algebraPresheaf

private abbrev S := algebraPresheaf.obj (op ⊤)
private instance : Algebra ℚ S := ((algebraMap K S).comp (algebraMap ℚ K)).toAlgebra
private abbrev absP (n : ℕ) := formPresheaf (algebraPresheaf ⋙ lowerAlgebras ℚ K) n
private abbrev relP := formPresheaf algebraPresheaf 0 ⋙ ModuleCat.restrictScalars (algebraMap ℚ K)
private abbrev J := Opens.grothendieckTopology point
private abbrev Sh := presheafToSheaf J (ModuleCat.{0} ℚ)
private abbrev unitAbs := exactWedge ℚ (0 : Fin 0 → S)
private abbrev unitRel := exactWedge K (0 : Fin 0 → S)
private abbrev η (P : point.Presheaf (ModuleCat.{0} ℚ)) := (toSheafify J P).app (op ⊤)

private theorem eta_map {P Q : point.Presheaf (ModuleCat.{0} ℚ)} (f : P ⟶ Q)
    (x : P.obj (op ⊤)) :
    (Sh.map f).hom.app (op ⊤) (η P x) = η Q (f.app (op ⊤) x) :=
  LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    (congrArg (fun m => m.app (op ⊤)) (toSheafify_naturality J f).symm)) x

/-- The global unit section of the absolute de Rham complex. -/
def absoluteOne : (globalComplex absolute).X 0 := η (absP 0) unitAbs

theorem absoluteOne_closed : (globalComplex absolute).d 0 1 absoluteOne = 0 := by
  let d := presheafDifferential (algebraPresheaf ⋙ lowerAlgebras ℚ K) 0
  have hd : d.app (op ⊤) unitAbs = 0 := by
    change deRhamDifferential (A := ℚ) 0 unitAbs = 0
    rw [← one_smul S unitAbs, unitAbs, d_exactWedge]
    apply (exteriorPower.ιMulti S 1).map_coord_zero 0
    exact Derivation.map_one_eq_zero _
  change ((absolute.d 0 1).hom.app (op ⊤)) (η (absP 0) unitAbs) = 0
  rw [fromAlgebraPresheaf_d]
  change (Sh.map d).hom.app (op ⊤) (η (absP 0) unitAbs) = 0
  rw [eta_map, hd, map_zero]

private theorem proj_one : (proj.f 0).hom.app (op ⊤) absoluteOne = η relP unitRel := by
  let f := Functor.whiskerLeft algebraPresheaf (baseProjectionNat (k := ℚ) 0)
  have hf : f.app (op ⊤) unitAbs = unitRel := by
    change exteriorPower.map 0 (KaehlerDifferential.map ℚ K S S) unitAbs = unitRel
    simp only [unitAbs, unitRel, exactWedge, exteriorPower.map_apply_ιMulti,
      Function.comp_def, map_D, Algebra.algebraMap_self_apply]
  exact (eta_map f unitAbs).trans (congrArg (η relP) hf)

private theorem raw_bijective : Function.Bijective (fun a : K => a • unitRel) := by
  let e := exteriorPower.zeroEquiv S Ω[S⁄K]
  have he (a : K) : e (a • unitRel) = algebraMap K S a := by
    rw [← IsScalarTower.algebraMap_smul S a, map_smul, unitRel, exactWedge,
      exteriorPower.zeroEquiv_ιMulti, smul_eq_mul, mul_one]
  have h : Function.Bijective (algebraMap K S) := by
    have h' : Function.Bijective (algebraMap K (Sections (⊤ : Opens point))) :=
      StructureSheaf.algebraMap_obj_top_bijective
    exact h'
  constructor
  · intro a b hab
    exact h.1 ((he a).symm.trans ((congrArg e hab).trans (he b)))
  · intro y
    obtain ⟨a,ha⟩ := h.2 (e y)
    exact ⟨a,e.injective ((he a).trans ha)⟩

/-- All relative degree-zero sections are unique scalar multiples of the
projection of the closed absolute unit. -/
theorem scalar_proj_one_bijective :
    Function.Bijective (fun a : K => ((scalarRelative algebraPresheaf a).f 0).hom.app (op ⊤)
      ((proj.f 0).hom.app (op ⊤) absoluteOne)) := by
  have h (a : K) : ((scalarRelative algebraPresheaf a).f 0).hom.app (op ⊤)
      ((proj.f 0).hom.app (op ⊤) absoluteOne) = η relP (a • unitRel) := by
    rw [proj_one]
    exact eta_map (scalarRelativeP algebraPresheaf a 0) unitRel
  simp_rw [h]
  let : Unique point := inferInstanceAs (Unique (PrimeSpectrum K))
  exact (toSheafify_top_bijective relP).comp raw_bijective

end
end BinomialPowerSums.PointGaussManin
