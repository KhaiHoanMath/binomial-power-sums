import BinomialPowerSums.KatzTwistCoordinates

/-!
# The induced affine cover of a closed projective subscheme

These opens are the preimages of the standard opens. Every nonempty
intersection is affine, and inserting a label into the intersection
localizes at a coordinate ratio, for the actual ring map on sections.
-/

namespace BinomialPowerSums.KatzProjective

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open ProjectivePolynomialChart MvPolynomial HomogeneousLocalization
noncomputable section
attribute [local instance] MvPolynomial.gradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 700000
set_option maxRecDepth 5000

variable {k σ : Type} [CommRing k]

variable {Y : Scheme.{0}} (e : Y ⟶ projectiveSpace σ k)

abbrev cover (i : σ) : Y.Opens := e ⁻¹ᵁ standard k i

theorem iSup_cover : iSup (cover e) = ⊤ := by
  change (⨆ i, e ⁻¹ᵁ standard k i) = ⊤
  rw [← e.preimage_iSup,show iSup (standard (σ := σ) k) = ⊤ from iSup_coordinateOpens σ k]
  rfl

theorem affine_cover [IsClosedImmersion e] (i : σ) : IsAffineOpen (cover e i) :=
  (Proj.isAffineOpen_basicOpen _ _ (isHomogeneous_X k i) one_pos).preimage e

abbrev region (s : Finset σ) : Y.Opens := ⨅ i ∈ s, cover e i

variable {s t : Finset σ} {i j : σ}

theorem region_anti (hst : s ⊆ t) : region e t ≤ region e s :=
  le_iInf₂ fun i hi => iInf₂_le i (hst hi)

theorem region_le (hi : i ∈ s) : region e s ≤ cover e i := iInf₂_le i hi

def ratio (hi : i ∈ s) (j : σ) : Γ(Y,region e s) :=
  e.appLE (standard k i) (region e s) (region_le e hi) (coord k i j)

theorem ratio_self (hi : i ∈ s) : ratio e hi i = 1 := by
  rw [ratio,coord_self,map_one]

theorem ratio_natural (hst : s ⊆ t) (hi : i ∈ s) (j : σ) :
    Y.presheaf.map (homOfLE (region_anti e hst)).op (ratio e hi j) = ratio e (hst hi) j := by
  rw [ratio,← CommRingCat.comp_apply,Scheme.Hom.appLE_map]
  rfl

theorem ratio_mul (hi : i ∈ s) (hj : j ∈ s) (l : σ) :
    ratio e hi j * ratio e hj l = ratio e hi l := by
  let W := standard k i ⊓ standard k j
  have h : region e s ≤ e ⁻¹ᵁ W := le_inf (region_le e hi) (region_le e hj)
  have hh := congrArg (e.appLE W (region e s) h)
    (coord_mul (i := i) (j := j) inf_le_left inf_le_right l)
  rw [map_mul,← CommRingCat.comp_apply,← CommRingCat.comp_apply,
    ← CommRingCat.comp_apply,Scheme.Hom.map_appLE,Scheme.Hom.map_appLE] at hh
  exact hh

theorem region_singleton (i : σ) : region e {i} = cover e i := by
  simp [region]

theorem region_insert [DecidableEq σ] (j : σ) (s : Finset σ) :
    region e (insert j s) = region e s ⊓ cover e j := by
  refine le_antisymm (le_inf (region_anti e (Finset.subset_insert j s))
    (region_le e (Finset.mem_insert_self _ _))) ?_
  refine le_iInf₂ fun i hi => ?_
  rcases Finset.mem_insert.mp hi with rfl | hs
  · exact inf_le_right
  · exact inf_le_of_left_le (region_le e hs)

theorem region_ratio [DecidableEq σ] (hi : i ∈ s) (j : σ) :
    region e (insert j s) = Y.basicOpen (ratio e hi j) := by
  rw [region_insert,ratio,Scheme.basicOpen_appLE,coord_basicOpen,Scheme.Hom.preimage_inf,
    ← inf_assoc,inf_eq_left.mpr (region_le e hi)]

theorem isAffine_region [IsClosedImmersion e] (s : Finset σ) (hs : s.Nonempty) :
    IsAffineOpen (region e s) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact False.elim (Finset.not_nonempty_empty hs)
  | @insert j s h ih =>
    by_cases hne : s.Nonempty
    · obtain ⟨i,hi⟩ := hne
      rw [region_ratio e hi]
      exact (ih ⟨i,hi⟩).basicOpen _
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne,Finset.insert_empty,region_singleton]
      exact affine_cover e j

theorem localization_of_eq {U V : Y.Opens} (h : V ≤ U) (a : Γ(Y,U)) (hU : IsAffineOpen U)
    (he : V = Y.basicOpen a) :
    letI := (Y.presheaf.map (homOfLE h).op).hom.toAlgebra
    IsLocalization.Away a Γ(Y,V) := by
  subst V
  exact hU.isLocalization_basicOpen a

theorem away_ratio [DecidableEq σ] [IsClosedImmersion e] (hi : i ∈ s) (j : σ) :
    letI := (Y.presheaf.map (homOfLE (region_anti e (Finset.subset_insert j s))).op).hom.toAlgebra
    IsLocalization.Away (ratio e hi j) Γ(Y,region e (insert j s)) :=
  localization_of_eq _ _ (isAffine_region e s ⟨i,hi⟩) (region_ratio e hi j)

end
end BinomialPowerSums.KatzProjective
