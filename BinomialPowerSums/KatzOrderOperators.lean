import BinomialPowerSums.KatzOrderUniform
import BinomialPowerSums.KatzCartanComparison
import BinomialPowerSums.KatzCartanIntegral
import BinomialPowerSums.KatzIntegralTotal

/-!
# Integral operators on the standard projective cover

The lifts on different intersections can be chosen independently.
The edge term measures their discrepancy. After spreading out, the
relative de Rham differential, the Euler action and the edge corrections
all preserve the integral lattices. The local Cartan identities hold
there for every prime.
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
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 30000
local notation "K" => RatFunc ℚ


open Finset KatzCoherent
namespace ProjectiveAtlas

variable {σ : Type} [Fintype σ] [LinearOrder σ] (P : ProjectiveAtlas σ)
  {U V W : Finset σ} {i j : σ} {s : Finset K} {a b : σ → ℤ}

open UniversalExterior KaehlerDifferential ProductLogResidue.SplitLaurent
open scoped ExteriorAlgebra
variable {n : ℕ}

open KaehlerLie Katz
local notation "z" => (RatFunc.X : K)

variable (L : ∀ U : Finset σ, U.Nonempty → Lift K (P.A U))

/-- The scalar restriction used by the absolute de Rham presheaf. -/
@[implicit_reducible] def lower (U : Finset σ) : Algebra ℚ (P.A U) :=
  ((algebraMap K (P.A U)).comp (algebraMap ℚ K)).toAlgebra

attribute [local instance] lower

theorem tower (U : Finset σ) : IsScalarTower ℚ K (P.A U) :=
  by
    constructor
    intro q r a
    rw [RatFunc.smul_eq_C_mul]
    simp only [Algebra.smul_def,map_mul,mul_assoc]
    have h : (algebraMap K (P.A U)).comp RatFunc.C = algebraMap ℚ (P.A U) := Subsingleton.elim _ _
    rw [show algebraMap K (P.A U) (RatFunc.C q) = algebraMap ℚ (P.A U) q from
      RingHom.congr_fun h q]

attribute [local instance] tower

/-- These identities hold in the ambient spaces of rational forms,
so that one can compare integral cochains directly to the sheaf model. -/
structure Formulas (s : Finset K) (O : Operators (P.presheaf s)) : Prop where
  d : ∀ (U : Finset σ) (n : ℕ) (x : P.lattice s n U),
    (O.d U n x).val = deRhamDifferential (A := K) n x.val
  lie : ∀ (U : Finset σ) (h : U.Nonempty) (n : ℕ) (x : P.lattice s n U),
    (O.L U n x).val = euler ((L U h).powerConnection n) x.val
  edge : ∀ (U : Finset σ) (i : σ) (hi : i ∈ U) (h : (U.erase i).Nonempty) (n : ℕ)
    (x : P.lattice s (n+1) (U.erase i)),
    (O.edge U i hi n x).val = z • KatzOrder.edge (L _ h) (L U ⟨i,hi⟩)
      (P.res (erase_subset i U)) n x.val

def dMap (s : Finset K) (U : Finset σ) (n : ℕ) :
    P.lattice s n U →ₗ[orderRing s] P.lattice s (n+1) U :=
  (((deRhamDifferential (A := K) (B := P.A U) n).restrictScalars (orderRing s)).domRestrict
    (P.lattice s n U)).codRestrict (P.lattice s (n+1) U) fun x => by
      change deRhamDifferential (A := K) n x.val ∈ _
      by_cases h : U.Nonempty
      · exact (P.mem_lattice h).mpr (differential ((P.mem_lattice h).mp x.prop))
      · rw [P.empty_eq_zero h x,map_zero]
        exact zero_mem _

def StableLifts (s : Finset K) : Prop :=
  ∀ (U : Finset σ) (h : U.Nonempty), Stable s (P.coordinates U) (L U h).P

def lieMap (hs : DifferentialOrder s) (hL : P.StableLifts L s) (U : Finset σ) (n : ℕ) :
    P.lattice s n U →+ P.lattice s n U :=
  if h : U.Nonempty then
    { toFun x := ⟨euler ((L U h).powerConnection n) x.val,
        (P.mem_lattice h).mpr (power_stable _ hs (hL U h) ((P.mem_lattice h).mp x.prop) 1)⟩
      map_zero' := Subtype.ext (map_zero _)
      map_add' x y := Subtype.ext (map_add _ x.val y.val) }
  else 0

def edgeMap (hs : DifferentialOrder s) (hL : P.StableLifts L s)
    (U : Finset σ) (i : σ) (hi : i ∈ U) (n : ℕ) :
    P.lattice s (n+1) (U.erase i) →+ P.lattice s n U :=
  if h : (U.erase i).Nonempty then
    let f := KatzOrder.edge (L _ h) (L U ⟨i,hi⟩) (P.res (erase_subset i U)) n
    { toFun x := ⟨z • f x.val, by
        apply (P.mem_lattice ⟨i,hi⟩).mpr
        rw [← IsScalarTower.algebraMap_smul (P.A U)]
        exact coeff (scalar hs.1) (edge_integral _ _ _ (P.maps s (erase_subset i U))
          (hL _ h) (hL U ⟨i,hi⟩) ((P.mem_lattice h).mp x.prop))⟩
      map_zero' := by
        apply Subtype.ext
        change z • f 0 = 0
        rw [map_zero,smul_zero]
      map_add' x y := by
        apply Subtype.ext
        change z • f (x.val+y.val) = z • f x.val + z • f y.val
        rw [map_add,smul_add] }
  else 0

def ops (hs : DifferentialOrder s) (hL : P.StableLifts L s) :
    Operators (P.presheaf s) where
  empty _ x := Subtype.ext (P.empty_eq_zero not_nonempty_empty x)
  d := P.dMap s
  L := P.lieMap L hs hL
  edge := P.edgeMap L hs hL

theorem formulas (hs : DifferentialOrder s) (hL : P.StableLifts L s) :
    P.Formulas L s (P.ops L hs hL) where
  d _ _ _ := rfl
  lie U h n x := by
    change (P.lieMap L hs hL U n x).val = _
    rw [lieMap,dif_pos h]
    rfl
  edge U i hi h n x := by
    change (P.edgeMap L hs hL U i hi n x).val = _
    rw [edgeMap,dif_pos h]
    rfl

variable {P L} {O : Operators (P.presheaf s)}

theorem Formulas.curvature_val (hf : P.Formulas L s O)
    (h : U.Nonempty) (p : ℕ) (x : P.lattice s n U) :
    (diffPower (O.L U n) p x).val = curvature (euler ((L U h).powerConnection n)) p x.val := by
  have he : Function.Semiconj (Subtype.val : P.lattice s n U → (⋀[P.A U]^n Ω[P.A U⁄K]))
      (O.L U n) (euler ((L U h).powerConnection n)) := hf.lie U h n
  rw [diffPower,Submodule.coe_sub,curvature_apply,hf.lie U h]
  exact congrArg (_ - ·) ((he.iterate_right p) x)

theorem Formulas.cartan (hf : P.Formulas L s O)
    (hs : DifferentialOrder s) (hL : P.StableLifts L s) {p : ℕ} (hp : p.Prime)
    (hV : ∀ (U : Finset σ) (h : U.Nonempty), ∃ V : Derivation K (P.A U) (P.A U),
      Vertical (L U h) s (P.coordinates U) p V) :
    O.Cartan p := by
  intro U h
  obtain ⟨V,hv⟩ := hV U h
  constructor
  · rintro x ⟨y,hy⟩
    have hd : deRhamDifferential (A := K) 0 x.val = p • y.val := by
      rw [← hf.d,hy]
      rfl
    obtain ⟨w,hw,he⟩ := cartan_start _ hs (hL U h) hp hv ((P.mem_lattice h).mp x.prop)
      ((P.mem_lattice h).mp y.prop) hd
    refine ⟨⟨w,(P.mem_lattice h).mpr hw⟩,Subtype.ext ?_⟩
    exact (hf.curvature_val h p x).trans he
  · rintro n x ⟨y,hy⟩
    have hd : deRhamDifferential (A := K) (n+1) x.val = p • y.val := by
      rw [← hf.d,hy]
      rfl
    obtain ⟨a,ha,w,hw,he⟩ := cartan_step _ hs (hL U h) hp hv ((P.mem_lattice h).mp x.prop)
      ((P.mem_lattice h).mp y.prop) hd
    refine ⟨⟨a,(P.mem_lattice h).mpr ha⟩,⟨w,(P.mem_lattice h).mpr hw⟩,Subtype.ext ?_⟩
    rw [Submodule.coe_add,hf.d]
    exact (hf.curvature_val h p x).trans he

variable (P L)

theorem operators (hP : ∀ U : Finset σ, U.Nonempty → Algebra.FormallySmooth K (P.A U)) :
    ∀ᶠ s : Finset K in atTop, RestrictedOrder s →
      ∃ O : Operators (P.presheaf s), P.Formulas L s O ∧ ∀ p : ℕ, p.Prime → O.Cartan p := by
  have h (U : Finset σ) (hu : U.Nonempty) :=
    let := hP U hu
    vertical_exists (L U hu) (P.generate_coordinates hu)
  filter_upwards [eventually_all.mpr (fun U => eventually_all.mpr (h U))] with s h'
  intro hs
  have hL : P.StableLifts L s := fun U hu => (h' U hu hs).1
  have hf := P.formulas L hs.differential hL
  exact ⟨_,hf,fun p hp => hf.cartan hs.differential hL hp (fun U hu => (h' U hu hs).2 p hp)⟩

end ProjectiveAtlas
end
end BinomialPowerSums.KatzOrder
