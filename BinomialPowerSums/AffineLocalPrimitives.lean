import BinomialPowerSums.AffineDerivedSections
import Mathlib.Topology.Sheaves.LocallySurjective
import Mathlib.Algebra.Homology.ShortComplex.Exact

/-! # Lifting a sheaf section on a finite standard cover

Epimorphisms of sheaves are locally surjective. On a quasi-compact open in
an affine spectrum we obtain lifts on a finite distinguished cover. Applied to
the map into the cycles of an exact complex, this gives local primitives for
each section of the cycle sheaf.
-/

namespace BinomialPowerSums.AffineRegular
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
noncomputable section
universe u
variable {K R : Type u} [Field K] [CommRing R] {F G : VectorSheaf K R}
set_option backward.isDefEq.respectTransparency false

theorem finite_standard_lifts (φ : F ⟶ G) [Epi φ] (U : Opens (PrimeSpectrum.Top R))
    (hU : IsCompact U.1) (x : G.obj.obj (op U)) :
    ∃ (T : Finset U) (f : T → R) (le : ∀ j, PrimeSpectrum.basicOpen (f j) ≤ U),
      (⨆ j, PrimeSpectrum.basicOpen (f j)) = U ∧ ∀ j, ∃ y,
        (φ.hom.app (op (PrimeSpectrum.basicOpen (f j)))) y =
          (G.obj.map (homOfLE (le j)).op) x := by
  classical
  have localLift (p : U) : ∃ (a : R) (le : PrimeSpectrum.basicOpen a ≤ U),
      p.1 ∈ PrimeSpectrum.basicOpen a ∧ ∃ y, (φ.hom.app (op (PrimeSpectrum.basicOpen a))) y =
        (G.obj.map (homOfLE le).op) x := by
    have hl := (TopCat.Presheaf.isLocallySurjective_iff φ.hom).mp
      ((TopCat.Sheaf.isLocallySurjective_iff_epi φ).mpr inferInstance)
    obtain ⟨V, e, ⟨y, hy⟩, hp⟩ := hl U x p.1 p.2
    obtain ⟨_, ⟨a, rfl⟩, ha, hsub⟩ :=
      Opens.isBasis_iff_nbhd.mp PrimeSpectrum.isBasis_basic_opens hp
    refine ⟨a, hsub.trans e, ha, F.obj.map (homOfLE hsub).op y, ?_⟩
    have hn := CategoryTheory.congr_fun (φ.hom.naturality (homOfLE hsub).op) y
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hn
    rw [hn, hy]
    exact (CategoryTheory.congr_fun (G.obj.map_comp (homOfLE e).op (homOfLE hsub).op) x).symm
  choose g hsub hpoint hlift using localLift
  have cov : U.1 ⊆ ⋃ p : U, (PrimeSpectrum.basicOpen (g p)).1 := by
    intro z hz
    rw [Set.mem_iUnion]
    exact ⟨⟨z, hz⟩, hpoint ⟨z, hz⟩⟩
  obtain ⟨T, hT⟩ := hU.elim_finite_subcover (fun p : U => (PrimeSpectrum.basicOpen (g p)).1)
    (fun p => (PrimeSpectrum.basicOpen _).isOpen) cov
  refine ⟨T, fun p => g p.1, fun p => hsub p.1, le_antisymm (iSup_le fun p => hsub p.1) ?_,
    fun p => hlift p.1⟩
  intro p hp
  obtain ⟨j, hj, h⟩ := Set.mem_iUnion₂.mp (hT hp)
  exact Opens.mem_iSup.mpr ⟨⟨j, hj⟩, h⟩

/-- Local primitives of a cycle section in any exact short complex of vector
sheaves. The cover is finite and all its opens are principal. -/
theorem exact_finite_standard_primitives (E : ShortComplex (VectorSheaf K R)) (he : E.Exact)
    (U : Opens (PrimeSpectrum.Top R)) (hU : IsCompact U.1)
    (x : E.cycles.obj.obj (op U)) :
    ∃ (T : Finset U) (f : T → R) (le : ∀ j, PrimeSpectrum.basicOpen (f j) ≤ U),
      (⨆ j, PrimeSpectrum.basicOpen (f j)) = U ∧ ∀ j, ∃ y,
        (E.toCycles.hom.app (op (PrimeSpectrum.basicOpen (f j)))) y =
          (E.cycles.obj.map (homOfLE (le j)).op) x := by
  let := he.epi_toCycles
  exact finite_standard_lifts E.toCycles U hU x

end
end BinomialPowerSums.AffineRegular
