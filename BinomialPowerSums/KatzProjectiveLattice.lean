import BinomialPowerSums.KatzProjectiveCurvature
import BinomialPowerSums.KatzIntegralClear
import BinomialPowerSums.KatzFreeLattice

/-!
# Uniform integral curvature for projective Gauss–Manin cohomology

A single order works for the images of the integral cycles in all
cohomological degrees. For each fixed degree one can enlarge it again
to obtain an explicit free model in a rational basis. In particular
finite dimensionality of de Rham cohomology follows from the same proof.
-/

namespace BinomialPowerSums.KatzProjective

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite ProjectivePolynomialChart
open KatzCech KatzAbsolute KatzOrder Katz KaehlerLie ParameterCotangent RelativePeriodAlgebra
open GeometricObstruction.Ramified.Arithmetic PeriodSubquotient DivisorialLog Filter
open UniversalExterior
open scoped Differential
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] rationalParameter ProjectiveAtlas.lower HasDerivedCategory.standard
attribute [local instance 2500] AffineKatzOda.rationalTower
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 950000
set_option maxRecDepth 6500
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 450

local notation "K" => RatFunc ℚ
variable {σ : Type} [Fintype σ] [LinearOrder σ] {Y : Scheme.{0}}
  (p : Y ⟶ Spec (.of K)) (e : Y ⟶ projectiveSpace σ K) [IsClosedImmersion e]
  (he : e ≫ ProjectivePolynomialChart.structureMap σ K = p)
  (s : Finset K) (j : ℕ)
  (L : ∀ t : Finset σ, t.Nonempty → Lift K ((topAtlas p e he).A t))

variable (O : Operators ((topAtlas p e he).presheaf s)) (hO : (topAtlas p e he).Formulas L s O)

section Fixed

variable [Smooth p]
variable [IsSeparated p]

local notation "π₀" => KatzAbsolute.value p (cover e) j (iSup_cover e) (affine_cells e)

private abbrev termGroup {R τ : Type} [CommRing R] (F : ℕ → KatzCoherent.Presheaf τ R)
    (m : ℤ) : AddCommGroup (Term F m) := inferInstance

private instance (m : ℤ) : AddCommGroup (Term ((topAtlas p e he).presheaf s) m) :=
  termGroup _ _

private abbrev termAction {R τ : Type} [CommRing R] (F : ℕ → KatzCoherent.Presheaf τ R)
    (m : ℤ) : SMul R (Term F m) := inferInstance

private instance (m : ℤ) : SMul (orderRing s) (Term ((topAtlas p e he).presheaf s) m) :=
  termAction _ _


include hO in
private theorem fixed_lattice (hs : RestrictedOrder s)
    (ht : ∀ n q, ((topAtlas p e he).presheaf s n).Small q)
    (hc : ∀ l : ℕ, l.Prime → O.Cartan l) :
    ∃ M : Submodule (orderRing s) (hypercohomology (sheafDeRhamComplex p) (j:ℤ)),
      Katz.Lattice (gaussManinConnection p j) j M := by
  refine lattice_of_cycles (valid p e he s j L O hO) (projectClasses p e he s j L O hO)
    ?_ (fun n _ => ht n _) (fun l hl U n x => torsion_free p e he n s U x l hl) hc ?_
  · intro y hy a
    change π₀ (toRow p e he s j (a • y)) = a.val • π₀ (toRow p e he s j y)
    rw [toRow_smul]
    exact value_smul p (cover e) j (iSup_cover e) (affine_cells e) a.val _
      (closed_toRow p e he s j L O hO hy)
  · intro v
    obtain ⟨x,hx,rfl⟩ := value_of_cycle p (cover e) j (iSup_cover e) (affine_cells e) v
    obtain ⟨c,hc',y,hy,heq⟩ := clear_cycle p e he s j hs.differential.1 L O hO x hx
    refine ⟨c,hc',y,hy,?_⟩
    change π₀ (toRow p e he s j y) = c.val • π₀ x
    rw [heq]
    exact value_smul p (cover e) j (iSup_cover e) (affine_cells e) c.val x hx

end Fixed

variable [Smooth p]
include he

/-- A single coefficient order and a finite module of full rank in each
degree, with the curvature estimate simultaneously for every prime. -/
theorem common_lattices :
    ∃ s : Finset K, RestrictedOrder s ∧ ∀ j : ℕ,
      ∃ M : Submodule (orderRing s) (hypercohomology (sheafDeRhamComplex p) (j:ℤ)),
        Katz.Lattice (gaussManinConnection p j) j M := by
  have : IsProper p := by rw [← he]; infer_instance
  let P := topAtlas p e he
  obtain ⟨w,hw⟩ := eventually_atTop.mp
    ((P.operators (lifts p e he) (smooth p e he)).and P.small)
  obtain ⟨s,hs,hr⟩ := restricted_order w
  obtain ⟨ho,ht⟩ := hw s hs
  obtain ⟨O,hO,hc⟩ := ho hr
  exact ⟨s,hr,fun j => fixed_lattice p e he s j (lifts p e he) O hO hr ht hc⟩

theorem finite_dimensional :
    FiniteDimensional K (hypercohomology (sheafDeRhamComplex p) (j:ℤ)) := by
  obtain ⟨_,_,h⟩ := common_lattices p e he
  obtain ⟨M,hM⟩ := h j
  exact finite_of_multiples M hM.finite hM.spans

/-- One basis and one finite type order suffice for all reductions of
the Euler action in degree j. -/
theorem free_model :
    ∃ (n : ℕ) (B : Module.Basis (Fin n) K (hypercohomology (sheafDeRhamComplex p) (j:ℤ)))
      (R : Model (gaussManinConnection p j) B),
      RestrictedOrder R.generators ∧ (RatFunc.X : K)⁻¹ ∈ orderRing R.generators ∧
      ∀ l : ℕ, l.Prime → ∀ v ∈ R.lattice,
        (psi (gaussManinConnection p j) l)^[j+1] v ∈ multiples R.lattice l := by
  obtain ⟨_,_,h⟩ := common_lattices p e he
  obtain ⟨_,hM⟩ := h j
  exact hM.free.2

end
end BinomialPowerSums.KatzProjective
