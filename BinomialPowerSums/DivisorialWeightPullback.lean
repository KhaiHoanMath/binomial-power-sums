import BinomialPowerSums.DivisorialLogSheaf
import BinomialPowerSums.LogBoundaryPullback

/-! # Intrinsic logarithmic generators restrict on a commutative square
A function invertible on the original complement stays invertible on the
restricted complement. This gives compatibility for every pole weight and
requires no choice of boundary equations.
-/
namespace BinomialPowerSums.DivisorialLog
open CategoryTheory AlgebraicGeometry TopologicalSpace LogBoundary UniversalExterior
open scoped ExteriorAlgebra
noncomputable section
universe u
variable {K A B S T : Type u} [Field K] [CommRing A] [CommRing B] [CommRing S] [CommRing T]
  [Algebra K A] [Algebra K B] [Algebra K S] [Algebra K T]
set_option backward.isDefEq.respectTransparency false

private theorem restrictIndices {I J : Type u} [Algebra B T] [IsScalarTower K B T]
    (s : I → Tˣ) (t : J → Tˣ) (h : ∀ i, ∃ j, s i = t j) (n w : ℕ) :
    weight (K := K) (A := B) s n w ≤ weight t n w := by
  have h₁ : logOne (K := K) (A := B) s ≤ logOne t := by
    apply sup_le le_sup_left
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    obtain ⟨j,e⟩ := h i
    exact (le_sup_right : Submodule.span B (Set.range fun j => dlog (K := K) (t j)) ≤ logOne (A := B) t)
      (Submodule.subset_span ⟨j,congrArg (dlog (K := K)) e.symm⟩)
  apply Submodule.span_mono
  rintro _ ⟨a,J,hJ,hl,hr,rfl⟩
  exact ⟨a,J,hJ,fun i hi => h₁ (hl i hi),hr,rfl⟩

/-- Restriction of rings of functions induces a map of intrinsic logarithmic lattices. -/
theorem ringWeight_pullback (f : A →ₐ[K] S) (g : B →ₐ[K] T) (a : A →ₐ[K] B)
    (s : S →ₐ[K] T) (h : g.comp a = s.comp f) (n w : ℕ) {x : ⋀[S]^n Ω[S⁄K]}
    (hx : x ∈ ringWeight f n w) : pullForm s n x ∈ ringWeight g n w := by
  let : Algebra A S := f.toRingHom.toAlgebra
  let : Algebra B T := g.toRingHom.toAlgebra
  let : Algebra A B := a.toRingHom.toAlgebra
  let : Algebra S T := s.toRingHom.toAlgebra
  let : Algebra A T := (s.comp f).toRingHom.toAlgebra
  let : IsScalarTower K A S := IsScalarTower.of_algebraMap_eq fun c => (f.commutes c).symm
  let : IsScalarTower K B T := IsScalarTower.of_algebraMap_eq fun c => (g.commutes c).symm
  let : IsScalarTower K A B := IsScalarTower.of_algebraMap_eq fun c => (a.commutes c).symm
  let : IsScalarTower K S T := IsScalarTower.of_algebraMap_eq fun c => (s.commutes c).symm
  let : IsScalarTower A B T := IsScalarTower.of_algebraMap_eq fun c => (AlgHom.congr_fun h c).symm
  let : IsScalarTower A S T := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let I := {c : A // IsUnit (f c)}
  let J := {c : B // IsUnit (g c)}
  let v := fun c : I => c.property.unit
  let v' := fun c : J => c.property.unit
  have hx' : x ∈ weight (K := K) (A := A) v n w := hx
  have ht := exteriorPullback_weight (K := K) (A := A) (B := B) (S := S) (T := T) v n w hx'
  apply restrictIndices (fun i => Units.map s.toRingHom.toMonoidHom (v i)) v' _ n w ht
  intro i
  have e : g (a i.val) = s (f i.val) := AlgHom.congr_fun h i.val
  have hu : IsUnit (g (a i.val)) := e ▸ i.property.map s.toRingHom
  refine ⟨⟨a i.val,hu⟩, Units.ext ?_⟩
  change s (i.property.unit : S) = (hu.unit : T)
  rw [i.property.unit_spec,hu.unit_spec,e]

end
end BinomialPowerSums.DivisorialLog
