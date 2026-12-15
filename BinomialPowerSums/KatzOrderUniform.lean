import BinomialPowerSums.KatzOrderCoherent
import BinomialPowerSums.KatzCoherentFinite
import Mathlib.RingTheory.Adjoin.FG

/-! # Uniform finiteness of the integral Čech rows

Above the number of affine coordinates each wedge repeats a slot.
Consequently one can arrange all exterior and Čech degrees with
the same order, even on an atlas with redundant coordinates.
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
set_option synthInstance.maxHeartbeats 40000
local notation "K" => RatFunc ℚ

variable {A B : Type} [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
  {s : Finset K} {t : Finset A} {u : Finset B}

open UniversalExterior KaehlerDifferential ProductLogResidue.SplitLaurent Function
open scoped ExteriorAlgebra
variable {n : ℕ}

theorem noetherian (s : Finset K) : IsNoetherianRing (orderRing s) :=
  isNoetherianRing_of_fg ⟨s,rfl⟩

theorem forms_zero (ht : t.card < n) {x : ⋀[A]^n Ω[A⁄K]} (hx : x ∈ forms s t n) :
    x = 0 := by
  refine forms_induction (C := fun w => w = 0) hx ?_ rfl ?_
  · intro a _ v
    suffices exactWedge K (Subtype.val ∘ v) = 0 by rw [this,smul_zero]
    apply AlternatingMap.map_eq_zero_of_not_injective
    intro hv
    have hinj : Function.Injective v :=
      fun _ _ h => hv (congrArg (fun y : t => D K A y.val) h)
    have hle : n ≤ t.card := by simpa using Fintype.card_le_of_injective v hinj
    exact (not_le.mpr ht) hle
  · intro x y hx hy; rw [hx,hy,add_zero]

open Finset KatzCoherent
namespace ProjectiveAtlas

variable {σ : Type} [Fintype σ] [LinearOrder σ] (P : ProjectiveAtlas σ)

theorem coherent_all : ∀ᶠ s : Finset K in atTop, ∀ n : ℕ, (P.action s n).Coherent := by
  let N := univ.sup (fun U : Finset σ => (P.coordinates U).card)
  filter_upwards [(eventually_all_finset (range (N+1))).mpr (fun n _ => P.coherent n)] with s hs
  intro n
  by_cases hn : n ≤ N
  · exact hs n (mem_range.mpr (by omega))
  have hz (U : Finset σ) (x : P.lattice s n U) : x = 0 := by
    apply Subtype.ext
    by_cases hu : U.Nonempty
    · have h : (P.coordinates U).card ≤ N :=
        le_sup (f := fun V => (P.coordinates V).card) (mem_univ U)
      exact forms_zero (lt_of_le_of_lt h (not_le.mp hn)) ((P.mem_lattice hu).mp x.prop)
    · exact P.empty_eq_zero hu x
  constructor
  · exact hz ∅
  · exact fun i => P.finite_generators s n (singleton_nonempty i)
  · intro U i hi j x
    exact ⟨0,0,(hz _ _).trans (hz _ _).symm⟩
  · intro U i hi j x _
    exact ⟨0,hz _ _⟩

theorem small : ∀ᶠ s : Finset K in atTop, ∀ n q : ℕ, (P.presheaf s n).Small q := by
  filter_upwards [P.coherent_all] with s hs
  let := noetherian s
  exact fun n q => (hs n).small q

abbrev FiniteRow {σ R : Type} [LinearOrder σ] [CommRing R] (F : Presheaf σ R) (q : ℕ) : Prop :=
  Module.Finite R (F.classes q)

theorem finite : ∀ᶠ s : Finset K in atTop, ∀ n q : ℕ,
    FiniteRow (P.presheaf s n) q := by
  filter_upwards [P.coherent_all] with s hs
  let := noetherian s
  exact fun n q => (hs n).finite q

end ProjectiveAtlas
end
end BinomialPowerSums.KatzOrder
