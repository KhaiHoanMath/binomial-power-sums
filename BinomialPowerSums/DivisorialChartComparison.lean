import BinomialPowerSums.DivisorialAdapted
import BinomialPowerSums.DivisorialAffineForms
import BinomialPowerSums.DivisorialChartLattice
import BinomialPowerSums.DivisorialBasisComparison
import BinomialPowerSums.CartierFrameFromAmbient

/-! # Comparison of the actual inclusion on an adapted affine open

We compare the inclusion of the logarithmic presheaf into the punctured
complex with the inclusion of lattices on the localized coordinate ring.
The comparison on targets is the canonical sheafification unit. Its
restriction to the source is determined by the intrinsic ring weight.
-/

namespace BinomialPowerSums.DivisorialLog
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open KaehlerDifferential ProductLogResidue.SplitLaurent LogBoundary CartierCrossing
open scoped ExteriorAlgebra
noncomputable section
universe u
variable {K : Type u} [Field K]
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

/-- An isomorphism on ambient complexes identifying two subcomplexes
degree by degree preserves the quasi-isomorphism property of the inclusions.
Monicity gives compatibility with the induced differential. -/
theorem quasiIso_of_subcomplex_iso
    {C D E F : CochainComplex (ModuleCat.{u} K) ℕ} (f : C ⟶ D) (g : E ⟶ F)
    (e : D ≅ F) (a : ∀ n, C.X n ≅ E.X n) (hg : ∀ n, Mono (g.f n))
    (h : ∀ n, (a n).hom ≫ g.f n = f.f n ≫ e.hom.f n) :
    QuasiIso f ↔ QuasiIso g := by
  let i : C ≅ E := HomologicalComplex.Hom.isoOfComponents a (by
    intro n m _
    apply (cancel_mono (g.f m)).mp
    rw [Category.assoc, ← g.comm, ← Category.assoc, h, Category.assoc,
      e.hom.comm, ← Category.assoc, f.comm, Category.assoc, Category.assoc, h])
  apply quasiIso_iff_of_arrow_mk_iso
  refine Arrow.isoMk i e ?_
  exact HomologicalComplex.hom_ext _ _ h

variable {X : Scheme.{u}} (p : X ⟶ Spec (.of K)) (U V : Opens X)
private abbrev A := (SchemeForms.regularAlgebras p).obj (op V)
private abbrev S := (SchemeForms.regularAlgebras p).obj (puncturedOpen U (op V))

theorem localInclusion_mono (n : ℕ) : Mono ((localInclusion p U V).f n) :=
  (ModuleCat.mono_iff_injective _).mpr (fullTerm p U n (op V)).subtype_injective

namespace Adapted
variable {p U V} (C : Adapted p U V)

include C in
theorem affine_cut : IsAffineOpen (V ⊓ U) := by
  rw [C.cut]
  exact C.affine.basicOpen _

variable [CharZero K]
include C

/-- The evaluated presheaf inclusion on the actual chart, before sheafification,
is a quasi-isomorphism in all degrees, also for the empty family of equations. -/
theorem localInclusion_quasiIso : QuasiIso (localInclusion p U V) := by
  classical
  let ids := (Finset.univ : Finset C.I).toList
  have hn : ids.Nodup := Finset.nodup_toList _
  have all (i : C.I) : i ∈ ids := by simp [ids]
  let ρ := toPuncturedRing p U (op V)
  let := ρ.toRingHom.toAlgebra
  have : IsScalarTower K (A p V) (S p U V) :=
    IsScalarTower.of_algebraMap_eq fun k => (ρ.commutes k).symm
  have := chartLocalization p U V C.equation C.affine C.cut ids hn all
  obtain ⟨b,hb⟩ := C.exactCoframe
  have ht (i : C.I) : b (C.normal i) = D K (A p V) (C.equation i) := hb _
  have hc := CartierFrameResidue.exactFrame_commutes b C.coords hb
  let v := componentUnit (S:=S p U V) C.equation ids all
  let hd := fun n => universal_weight_stable (S:=S p U V) C.normal b C.equation ht hc ids all n C.dim
  have he (n : ℕ) : ringWeight ρ n n = weightSpace (K:=K) (A:=A p V) v n C.dim :=
    ringWeight_eq_componentLattice ρ C.equation C.prime C.regular b ids hn all (fun _ => rfl) n
  have hi (n : ℕ) : Function.Injective (puncturedUnit p U n (op V)) := by
    have := isIso_puncturedUnit p U (op V) C.affine_cut n
    exact (ModuleCat.mono_iff_injective _).mp inferInstance
  let a (n : ℕ) : ModuleCat.of K (weightSpace (K:=K) (A:=A p V) v n C.dim) ≅
      ModuleCat.of K (fullTerm p U n (op V)) := ((LinearEquiv.ofEq _ _ (he n).symm).trans
    (fullTermEquiv p U n (op V) (hi n))).toModuleIso
  refine (quasiIso_of_subcomplex_iso (latticeInclusion v C.dim hd) (localInclusion p U V)
    (puncturedUnitIso p U (op V) C.affine_cut) a (localInclusion_mono p U V) ?_).mp ?_
  · intro n
    exact ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)
  · exact canonical_quasiIso (S:=S p U V) C.normal b C.equation ht hc ids hn all

end Adapted
end
end BinomialPowerSums.DivisorialLog
