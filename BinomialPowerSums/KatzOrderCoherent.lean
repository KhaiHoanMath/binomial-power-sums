import BinomialPowerSums.KatzOrderPresheaf
import BinomialPowerSums.KatzCoherentPolynomial

/-!
# Coherence on the projective atlas

After a single enlargement of the coefficient order the lattices
of differential forms form a coherent diagram. The generators and
restriction maps are computed using the given coordinate ratios.
-/

namespace BinomialPowerSums.KatzOrder

open GeometricObstruction.Ramified.Arithmetic PeriodSubquotient RelativePeriodAlgebra
open Filter
open scoped Differential Classical
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] rationalParameter
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 720000
set_option synthInstance.maxHeartbeats 10000
local notation "K" => RatFunc ℚ


open Finset KatzCoherent
namespace ProjectiveAtlas

variable {σ : Type} [Fintype σ] [LinearOrder σ] (P : ProjectiveAtlas σ)
  {U V W : Finset σ} {i j : σ} {s : Finset K} {a b : σ → ℤ}

open UniversalExterior KaehlerDifferential ProductLogResidue.SplitLaurent
open scoped ExteriorAlgebra
variable {n : ℕ}

private theorem generated_closed (u : Finset (P.lattice s n U))
    {c : P.A U} (hc : c ∈ chart s (P.coordinates U)) :
    ∀ y ∈ ((P.action s n).Generated U u).map (P.lattice s n U).subtype,
      c • y ∈ ((P.action s n).Generated U u).map (P.lattice s n U).subtype := by
  induction hc using Algebra.adjoin_induction with
  | mem c hc =>
    obtain ⟨i,hi,j,rfl⟩ := P.mem_coordinates.mp hc
    rintro _ ⟨y,hy,rfl⟩
    refine ⟨_,(P.action s n).generated_stable u (admissible_ratio hi j) hy,?_⟩
    change P.evaluate U (ratio i j) • y.val = P.X U i hi j • y.val
    rw [P.evaluate_ratio hi]
  | algebraMap a =>
    intro y hy
    change algebraMap K (P.A U) a.val • y ∈ _
    rw [IsScalarTower.algebraMap_smul]
    exact Submodule.smul_mem _ a hy
  | add a b _ _ ha hb =>
    intro y hy
    rw [add_smul]; exact add_mem (ha _ hy) (hb _ hy)
  | mul a b _ _ ha hb =>
    intro y hy
    rw [mul_smul]; exact ha _ (hb _ hy)

theorem finite_generators (s : Finset K) (n : ℕ) (hu : U.Nonempty) :
    ∃ u : Finset (P.lattice s n U), (P.action s n).Generated U u = ⊤ := by
  let g (v : Fin n → P.coordinates U) : P.lattice s n U :=
    ⟨exactWedge K (Subtype.val ∘ v),(P.mem_lattice hu).mpr (wedge fun i => coord (v i).prop)⟩
  let u := univ.image g
  let M := (P.action s n).Generated U u
  let N := M.map (P.lattice s n U).subtype
  refine ⟨u,top_unique ?_⟩
  intro y _
  have hy := (P.mem_lattice hu).mp (show y.val ∈ P.lattice s n U from y.prop)
  have hn : y.val ∈ N := by
    refine forms_induction (C := fun w => w ∈ N) hy ?_ N.zero_mem (fun _ _ => N.add_mem)
    intro c hc v
    apply P.generated_closed u hc
    exact ⟨g v,(P.action s n).mem_generated u (mem_image.mpr ⟨v,mem_univ _,rfl⟩),rfl⟩
  obtain ⟨x,hx,he⟩ := hn
  exact (Subtype.ext he : x = y) ▸ hx

/-- All restrictions adjoining one more index satisfy the extension
part of the localization statement after the same enlargement. -/
theorem restrictions (n : ℕ) :
    ∀ᶠ s : Finset K in atTop, ∀ (U : Finset σ) (i : σ) (hi : i ∈ U) (j : σ),
      Extends (P.res (subset_insert j U)) (P.X U i hi j) s
        (P.coordinates U) (P.coordinates (insert j U)) n := by
  apply eventually_all.mpr
  intro U
  apply eventually_all.mpr
  intro i
  apply eventually_all.mpr
  intro hi
  apply eventually_all.mpr
  intro j
  exact extends_forms _ _ (P.away hi j) (P.generate_coordinates ⟨i,hi⟩) _ _

theorem coherent (n : ℕ) :
    ∀ᶠ s : Finset K in atTop, (P.action s n).Coherent := by
  filter_upwards [P.restrictions n] with s hs
  constructor
  · intro x
    exact Subtype.ext (P.empty_eq_zero not_nonempty_empty x)
  · intro i
    exact P.finite_generators s n (singleton_nonempty i)
  · intro U i hi j x
    have hv := insert_nonempty j U
    obtain ⟨m,z,hz,he⟩ := hs U i hi j _ ((P.mem_lattice hv).mp x.prop)
    refine ⟨m,⟨z,(P.mem_lattice ⟨_,hi⟩).mpr hz⟩,?_⟩
    apply Subtype.ext
    change pullForm (P.res (subset_insert j U)) n z = P.evaluate (insert j U) (m • ratio i j) • x.val
    rw [he,P.natural,P.evaluate_pow (mem_insert_of_mem hi)]
  · intro U i hi j y hy
    have he : pullForm (P.res (subset_insert j U)) n y.val = 0 :=
      congrArg Subtype.val hy
    obtain ⟨m,hm⟩ := kill _ _ (P.away hi j) _ he
    refine ⟨m,Subtype.ext ?_⟩
    change P.evaluate U (m • ratio i j) • y.val = 0
    rw [P.evaluate_pow hi,hm]

end ProjectiveAtlas
end
end BinomialPowerSums.KatzOrder
