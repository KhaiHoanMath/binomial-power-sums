import BinomialPowerSums.JetAffineSingletonShifts
import BinomialPowerSums.JetAffineSingletonMixedTower

/-!
# Uniform consequences of the finite derivative theorem

Each step in an enumeration by natural numbers has only finitely many
predecessors. Include all the labels occurring among them, together
with the current label, and apply the finite theorem on that set.
This gives the prescribed degrees in every compatible enumeration,
including infinite sets and arbitrary shifts in individual rows.
-/

namespace BinomialPowerSums.JetProduct

open CompanionJets Set
open FifthComplex (K L)
open scoped RatFunc LaurentSeries Classical
noncomputable section
attribute [local instance 2300] prescribedAlgebra
attribute [local instance] tailsBase tailsModule tailsTower
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 8000

local instance : CharZero L := charZero_of_injective_algebraMap (algebraMap ℂ L).injective

variable {t : Set Label}

theorem basis_values [Fintype t] (hj : AlgebraicIndependent K (jetTuple t))
    (B : ∀ f : t, Module.Basis (Fin f.val.width) ℚ f.val.solutions)
    (u : ∀ f : t, Fin f.val.width → ℕ → ℚ)
    (hu : ∀ f j, (u f j : SequenceGerm) = (B f j).val) :
    AlgebraicIndependent K (fun p : CompanionIndex t => series (u p.1 p.2)) := by
  let e (p : CompanionIndex t) : JetIndex t := ⟨p,⟨0,p.1.val.depth_pos p.2⟩⟩
  have he : Function.Injective e := fun _ _ h => congrArg Sigma.fst h
  have hi : AlgebraicIndependent K (tuple Label.companion t) :=
    (hj.map' (f := (jetField t).val) (jetField t).val.injective).comp e he
  apply independent_of_mem_adjoin hi
  rintro ⟨f,j⟩
  have hm : (f.val.companion j : SequenceGerm) ∈ RationalGermDerivativeFields.germSpan (u f) := by
    let x : f.val.solutions := ⟨_,f.val.companion_mem j⟩
    refine (Submodule.mem_span_range_iff_exists_fun ℚ).mpr ⟨(B f).repr x,?_⟩
    have h := congrArg f.val.solutions.subtype ((B f).sum_repr x)
    rw [map_sum] at h
    simpa only [hu,map_smul,Submodule.subtype_apply] using h
  exact series_mem_of_germ_mem_span (u := f.val.companion j) (v := u f) hm _ fun k =>
    Algebra.subset_adjoin ⟨⟨f,k⟩,rfl⟩

/-- A statement only about the finite subcollections of t. -/
def FiniteTuples (t : Set Label) :=
  ∀ s : Set Label, s ⊆ t → s.Finite → AlgebraicIndependent K (jetTuple s)

variable (h : FiniteTuples t)
include h

theorem FiniteTuples.increments (ord : CompanionIndex t → ℕ)
    (ho : OrderedHomogeneous ord) (hi : Function.Injective ord) :
    Increments K derivatives ord jetLength := by
  intro i
  let P := {j : CompanionIndex t | ord j ≤ ord i}
  have hp : P.Finite :=
    (finite_Iic (ord i)).preimage hi.injOn
  let S := (fun j : CompanionIndex t => j.1.val) '' P
  have hs : S.Finite := hp.image _
  have hst : S ⊆ t := by rintro _ ⟨j,_,rfl⟩; exact j.1.prop
  let : Fintype S := hs.fintype
  let e (j : CompanionIndex S) : CompanionIndex t := ⟨⟨j.1.val,hst j.1.prop⟩,j.2⟩
  let a : CompanionIndex S := ⟨⟨i.1.val,⟨i,(show ord i ≤ ord i from le_rfl),rfl⟩⟩,i.2⟩
  have he : Function.Injective e := by
    rintro ⟨⟨f,hf⟩,j⟩ ⟨⟨g,hg⟩,k⟩ h
    have hfg := congrArg (fun z => z.1.val) h
    change f = g at hfg
    subst g
    have hjk : j = k := Fin.ext (congrArg (fun z => z.2.val) h)
    rw [hjk]
  have he' : OrderedHomogeneous (ord ∘ e) :=
    fun f j k hjk hk => ho ⟨f.val,hst f.prop⟩ j k hjk hk
  have hprev : previous K derivatives ord i = previous K derivatives (ord ∘ e) a := by
    unfold previous
    congr 1
    ext x
    constructor
    · rintro ⟨j,hj,k,hk⟩
      exact ⟨⟨⟨j.1.val,⟨j,(show ord j < ord i from hj).le,rfl⟩⟩,j.2⟩,hj,k,hk⟩
    · rintro ⟨j,hj,k,hk⟩
      exact ⟨e j,hj,k,hk⟩
  rw [hprev]
  exact (increments_iff_lower_bound _ he' (hi.comp he)).mpr
    ((prescribed_iff_trdeg S).mp (h S hst hs)).ge a

theorem FiniteTuples.basis : IsTranscendenceBasis K (jetTuple t) :=
  (FiniteTuples.increments h enumeration (ordered_enumeration t) (enumeration_injective t)).enumerated_basis
    laurentD (enumeration_injective t) stable_ratfunc (fun _ k => laurentD_jet _ k)

theorem FiniteTuples.shifted (u : CompanionIndex t → ℕ → ℚ)
    (hu : ∀ i, (u i : SequenceGerm) = (i.1.val.companion i.2 : SequenceGerm))
    (s : CompanionIndex t → ℕ) :
    IsTranscendenceBasis K (initialTuple K (shiftedRows u s) jetLength) := by
  have h0 := FiniteTuples.increments h enumeration (ordered_enumeration t)
    (enumeration_injective t)
  exact (same_increments (shiftedRows_single u hu s) h0).enumerated_basis laurentD
    (enumeration_injective t) stable_ratfunc (shiftedRows_step u s)

end
end BinomialPowerSums.JetProduct
