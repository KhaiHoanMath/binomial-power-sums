import BinomialPowerSums.BasisQuasiIso
import BinomialPowerSums.DivisorialAdapted
import BinomialPowerSums.DivisorialChartLattice

/-! # Finite logarithmic filtration on a basis of adapted charts

A uniform bound on the dimensions of a basis of adapted charts controls
the entire filtration, independently of the exterior degree. The comparison
is an isomorphism of complexes of sheaves.
-/

namespace BinomialPowerSums
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open KaehlerDifferential GeneratedFormSheaf
noncomputable section
universe u
variable {K : Type u} [Field K]
set_option backward.isDefEq.respectTransparency false

namespace GeneratedFormSheaf
variable {X : TopCat.{u}}
variable (F : ℕ → Pre (K := K) (X := X)) (d : ∀ n, F n ⟶ F (n+1))
variable (g : ∀ n U, Set ((F n).obj U)) (hd : ∀ n, d n ≫ d (n+1) = 0)
variable {g' : ∀ n U, Set ((F n).obj U)} (hg : ∀ n U, g n U ⊆ g' n U)

/-- A filtration step is invertible if its two terms agree on a basis in
each degree. -/
theorem filtrationMap_isIso_of_basis {ι : Type u} (V : ι → Opens X)
    (hV : Opens.IsBasis (Set.range V))
    (h : ∀ i n, term F d g' n (op (V i)) ≤ term F d g n (op (V i))) :
    IsIso (filtrationMap F d g hd hg) := by
  apply +allowSynthFailures HomologicalComplex.Hom.isIso_of_components
  intro n
  let m : presheaf F d g n ⟶ presheaf F d g' n := {
    app := fun W => ModuleCat.ofHom (Submodule.inclusion (fun _ hx => monotone F d g hg hx :
      term F d g n W ≤ term F d g' n W))
    naturality := fun _ _ _ => rfl }
  change IsIso (sheafify.map m)
  apply BasisSheafification.isIso_of_basis V hV
  intro i
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  constructor
  · exact fun _ _ he => Subtype.ext (congrArg (fun x : term F d g' n (op (V i)) => x.val) he)
  · exact fun x => ⟨⟨x.1, h i n x.2⟩, rfl⟩
end GeneratedFormSheaf

namespace DivisorialLog
variable {X : Scheme.{u}} (p : X ⟶ Spec (.of K)) (U : Opens X)

/-- The weight filtration is increasing by monomorphisms of complexes. -/
theorem transition_mono {v w : ℕ} (h : v ≤ w) : Mono (transition p U h) := by
  have : Mono (inclusion p U v) := HomologicalComplex.mono_of_mono_f _ (inclusion_mono p U v)
  exact mono_of_mono_fac (transition_inclusion p U h)

theorem weightToLog_mono (w : ℕ) : Mono (weightToLog p U w) := by
  have : Mono (inclusion p U w) := HomologicalComplex.mono_of_mono_f _ (inclusion_mono p U w)
  exact mono_of_mono_fac (weightToLog_inclusion p U w)

theorem transition_weightToLog {v w : ℕ} (h : v ≤ w) :
    transition p U h ≫ weightToLog p U w = weightToLog p U v := by
  have : Mono (logarithmicInclusion p U) :=
    HomologicalComplex.mono_of_mono_f _ (logarithmicInclusion_mono p U)
  rw [← cancel_mono (logarithmicInclusion p U), Category.assoc,
    weightToLog_inclusion, weightToLog_inclusion, transition_inclusion]

variable {p U} {V : Opens X}

/-- Before sheafification, weight w contains all logarithmic forms on an
adapted affine open of dimension at most w. -/
theorem Adapted.fullTerm_le_weight (C : Adapted p U V) {w : ℕ} (hw : C.dim ≤ w) (n : ℕ) :
    fullTerm p U n (op V) ≤
      term (onComplement p U) (onComplementD p U) (generators p U w) n (op V) := by
  let f := toPuncturedRing p U (op V)
  let A := (SchemeForms.regularAlgebras p).obj (op V)
  let S := (SchemeForms.regularAlgebras p).obj (puncturedOpen U (op V))
  let := f.toRingHom.toAlgebra
  have : IsScalarTower K A S := IsScalarTower.of_algebraMap_eq fun k => (f.commutes k).symm
  let t := C.equation
  let l := (Finset.univ : Finset C.I).toList
  have hall (i : C.I) : i ∈ l := by simp [l]
  have := chartLocalization p U V t C.affine C.cut l (Finset.nodup_toList _) hall
  let b := C.exactCoframe.choose.ofIsLocalizedModule S (Submonoid.powers (l.map t).prod)
    (KaehlerDifferential.map K K A S)
  rw [fullTerm_eq_image]
  rintro x ⟨a, ha, rfl⟩
  refine Member.generator _ _ _ ⟨a, ?_, rfl⟩
  rw [ringWeight_eq_rank f b n] at ha
  exact ringWeight_mono f n hw ha

/-- Once w bounds the dimensions of a basis of adapted charts, the weight
w subcomplex maps isomorphically onto the full logarithmic complex. -/
theorem weightToLog_isIso_of_basis {ι : Type u} (V : ι → Opens X) (hV : Opens.IsBasis (Set.range V))
    (C : ∀ i, Adapted p U (V i)) {w : ℕ} (hw : ∀ i, (C i).dim ≤ w) :
    IsIso (weightToLog p U w) := by
  unfold weightToLog
  apply filtrationMap_isIso_of_basis _ _ _ _ _ V hV
  exact fun i n => (C i).fullTerm_le_weight (hw i) n

end DivisorialLog
end
end BinomialPowerSums
