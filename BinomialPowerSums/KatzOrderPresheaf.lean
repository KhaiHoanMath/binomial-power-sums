import BinomialPowerSums.KatzOrderLocalization
import BinomialPowerSums.KatzOrderLaurent

/-!
# The integral presheaf of relative forms

On nonempty intersection labels use the lattice of coordinate wedges.
On the empty label put zero, giving the ordinary unaugmented ordered
Čech complex. Homogeneous Laurent monomials act by multiplication and
commute with restriction.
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
set_option synthInstance.maxHeartbeats 26000
local notation "K" => RatFunc ℚ


open Finset KatzCoherent
namespace ProjectiveAtlas

variable {σ : Type} [Fintype σ] [LinearOrder σ] (P : ProjectiveAtlas σ)
  {U V W : Finset σ} {i j : σ} {s : Finset K} {a b : σ → ℤ}

open UniversalExterior KaehlerDifferential ProductLogResidue.SplitLaurent
open scoped ExteriorAlgebra
variable {n : ℕ}

/-- Integral forms supported on nonempty intersection labels. -/
def lattice (s : Finset K) (n : ℕ) (U : Finset σ) :
    Submodule (orderRing s) (⋀[P.A U]^n Ω[P.A U⁄K]) :=
  if U.Nonempty then
    { carrier := forms s (P.coordinates U) n
      zero_mem' := zero_mem _
      add_mem' := add_mem
      smul_mem' := fun c x hx => by
        change c.val • x ∈ forms s (P.coordinates U) n
        rw [← IsScalarTower.algebraMap_smul (P.A U)]
        exact coeff (scalar c.prop) hx }
  else ⊥

theorem mem_lattice (h : U.Nonempty) {w : ⋀[P.A U]^n Ω[P.A U⁄K]} :
    w ∈ P.lattice s n U ↔ w ∈ forms s (P.coordinates U) n := by
  rw [lattice,if_pos h]
  rfl

theorem empty_eq_zero (h : ¬U.Nonempty) (x : P.lattice s n U) : x.val = 0 := by
  obtain ⟨x,hx⟩ := x
  change x = 0
  change x ∈ P.lattice s n U at hx
  rwa [lattice,if_neg h,Submodule.mem_bot] at hx

/-- Integral pullback. -/
def restrict (s : Finset K) (n : ℕ) (h : U ⊆ V) :
    P.lattice s n U →ₗ[orderRing s] P.lattice s n V :=
  (((pullForm (P.res h) n).restrictScalars (orderRing s)).domRestrict
    (P.lattice s n U)).codRestrict (P.lattice s n V) fun x => by
      change pullForm (P.res h) n x.val ∈ _
      by_cases hu : U.Nonempty
      · exact (P.mem_lattice (hu.mono h)).mpr
          (pull (P.maps s h) ((P.mem_lattice hu).mp x.prop))
      · rw [P.empty_eq_zero hu x,map_zero]
        exact zero_mem _

theorem restrict_val (h : U ⊆ V) (x : P.lattice s n U) :
    (P.restrict s n h x).val = pullForm (P.res h) n x.val := rfl

private theorem pull_trans (n : ℕ) (h : U ⊆ V) (k : V ⊆ W) :
    (pullForm (P.res k) n).comp (pullForm (P.res h) n) = pullForm (P.res (h.trans k)) n := by
  apply LinearMap.toAddMonoidHom_injective
  apply ext_on_exact_generators («K» := K)
  intro c v
  change pullForm (P.res k) n (pullForm (P.res h) n (c • exactWedge K v)) =
    pullForm (P.res (h.trans k)) n (c • exactWedge K v)
  rw [← P.trans h k,pull_exactWedge,pull_exactWedge,pull_exactWedge]
  rfl

private theorem pull_refl (n : ℕ) (U : Finset σ) :
    pullForm (P.res (Finset.Subset.refl U)) n = LinearMap.id := by
  rw [P.refl]
  apply LinearMap.toAddMonoidHom_injective
  apply ext_on_exact_generators («K» := K)
  intro c v
  change pullForm (AlgHom.id K (P.A U)) n (c • exactWedge K v) = c • exactWedge K v
  rw [pull_exactWedge]
  rfl

abbrev presheaf (s : Finset K) (n : ℕ) : Presheaf σ (orderRing s) where
  M U := P.lattice s n U
  mod U := Submodule.module (P.lattice s n U)
  res h := P.restrict s n h
  trans h k x := Subtype.ext (LinearMap.congr_fun (P.pull_trans n h k) x.val)
  refl x := Subtype.ext (LinearMap.congr_fun (P.pull_refl n _) x.val)

def multiply (s : Finset K) (n : ℕ) (U : Finset σ) (a : σ → ℤ) :
    P.lattice s n U →ₗ[orderRing s] P.lattice s n U where
  toFun x := ⟨P.evaluate U a • x.val, by
    by_cases hu : U.Nonempty
    · exact (P.mem_lattice hu).mpr (coeff (P.evaluate_mem s _ _) ((P.mem_lattice hu).mp x.prop))
    · rw [P.empty_eq_zero hu x,smul_zero]
      exact zero_mem _⟩
  map_add' x y := Subtype.ext (smul_add _ x.val y.val)
  map_smul' c x := Subtype.ext (smul_comm _ c x.val)

theorem multiply_val (a : σ → ℤ) (x : P.lattice s n U) :
    (P.multiply s n U a x).val = P.evaluate U a • x.val := rfl

def action (s : Finset K) (n : ℕ) : Action (P.presheaf s n) where
  act U a := P.multiply s n U a
  one U x := by
    apply Subtype.ext
    change P.evaluate U 0 • x.val = x.val
    rw [P.evaluate_zero,one_smul]
  add {U a b} ha hb x := by
    apply Subtype.ext
    change P.evaluate U (a+b) • x.val = P.evaluate U a • P.evaluate U b • x.val
    rw [P.evaluate_add ha hb,mul_smul]
  nat {U V a} ha h x := by
    change P.multiply s n V a (P.restrict s n h x) = P.restrict s n h (P.multiply s n U a x)
    apply Subtype.ext
    rw [P.multiply_val,P.restrict_val,P.restrict_val,P.multiply_val,pull_smul]
    by_cases hu : U.Nonempty
    · rw [P.res_evaluate h hu ha]
    · rw [P.empty_eq_zero hu x,map_zero,smul_zero,smul_zero]

end ProjectiveAtlas
end
end BinomialPowerSums.KatzOrder
