import BinomialPowerSums.RelativeFaceProjectiveAmbient
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-! # The projective linear subspaces cut out by the cube faces

Homogenizing an equation `x_j = 0` gives `X_j = 0`. Homogenizing
`x_j = 1` gives `X_j = X₀`. The quotient on homogeneous coordinates
splits by inclusion of the remaining variables. On each projective chart
this gives a surjection, hence a closed immersion.
-/

namespace BinomialPowerSums.RelativeTopDeRham

open MvPolynomial AlgebraicGeometry CategoryTheory ProjectivePolynomialChart
open HomogeneousLocalization SetLike
noncomputable section
attribute [local instance] MvPolynomial.gradedAlgebra
set_option backward.isDefEq.respectTransparency false

variable {K : Type} [Field K] {t c : ℕ}

private def homogeneousFaceVariables (s : Fin c → Option Bool) :
    Option (Index t c) → MvPolynomial (Option (FreeIndex t s)) K
  | none => X none
  | some (.inl i) => X (some (.inl i))
  | some (.inr j) => if h : s j = none then X (some (.inr ⟨j,h⟩))
    else if s j = some true then X none else 0

private lemma faceVariables_degree (s : Fin c → Option Bool) (i : Option (Index t c)) :
    (homogeneousFaceVariables (K := K) s i).IsHomogeneous 1 := by
  cases i with
  | none => exact isHomogeneous_X K _
  | some i =>
    cases i with
    | inl i => exact isHomogeneous_X K _
    | inr j =>
      simp only [homogeneousFaceVariables]
      split <;> first | exact isHomogeneous_X K _ | split <;> first
        | exact isHomogeneous_X K _ | exact isHomogeneous_zero (Option (FreeIndex t s)) K 1

private def faceRestriction (s : Fin c → Option Bool) :
    Grading (Option (Index t c)) K →+*ᵍ Grading (Option (FreeIndex t s)) K where
  toRingHom := eval₂Hom C (homogeneousFaceVariables s)
  map_mem := by
    intro n p hp
    change (p.eval₂ C (homogeneousFaceVariables (K := K) s)).IsHomogeneous n
    simpa only [one_mul] using
      (show p.IsHomogeneous n from hp).eval₂ C _ (isHomogeneous_C _) (faceVariables_degree s)

private def faceSection (s : Fin c → Option Bool) :
    Grading (Option (FreeIndex t s)) K →+*ᵍ Grading (Option (Index t c)) K where
  toRingHom := (rename <| Option.map (Sum.map id Subtype.val)).toRingHom
  map_mem := fun {n p} hp ↦ MvPolynomial.IsHomogeneous.rename_isHomogeneous (show p.IsHomogeneous n from hp)

private lemma restriction_section (s : Fin c → Option Bool) (p : MvPolynomial (Option (FreeIndex t s)) K) :
    faceRestriction s (faceSection s p) = p := by
  have h : (faceRestriction (K := K) (t := t) s).toRingHom.comp (faceSection s).toRingHom =
      RingHom.id _ := by
    apply MvPolynomial.ringHom_ext
    · intro a
      change eval₂Hom C _ (rename _ (C a)) = C a
      simp
    · intro j
      change eval₂Hom C _ (rename _ (X j)) = X j
      rw [rename_X, eval₂Hom_X']
      cases j with
      | none => rfl
      | some j =>
        cases j with
        | inl i => rfl
        | inr j => simp [homogeneousFaceVariables, j.property]
  exact DFunLike.congr_fun h p

private lemma relevant_faceRestriction (s : Fin c → Option Bool) :
    HomogeneousIdeal.irrelevant (Grading (Option (FreeIndex t s)) K) ≤
      (HomogeneousIdeal.irrelevant (Grading (Option (Index t c)) K)).map (faceRestriction s) := by
  apply (HomogeneousIdeal.irrelevant_le _).mpr
  intro n hn p hp
  have hx := HomogeneousIdeal.mem_irrelevant_of_mem _ hn ((faceSection s).map_mem hp)
  exact restriction_section s p ▸ Ideal.mem_map_of_mem (faceRestriction s).toRingHom hx

/-- The linear subspace of the common projective ambient cut out by the selected endpoints. -/
def projectiveFaceMap (s : Fin c → Option Bool) : ambient (FreeIndex t s) K ⟶ ambient (Index t c) K :=
  Proj.map (faceRestriction s) (relevant_faceRestriction s)

private lemma awayRestriction_surjective (s : Fin c → Option Bool)
    {p : MvPolynomial (Option (Index t c)) K} {d : ℕ} (hp : p.IsHomogeneous d) :
    Function.Surjective (Away.map (faceRestriction s) p) := by
  intro z
  obtain ⟨n, a, ha, rfl⟩ := Away.mk_surjective _ ((faceRestriction s).map_mem hp) z
  use Away.mk _ hp n (faceSection s a) ((faceSection s).map_mem ha)
  simp only [Away.map_mk, restriction_section]

instance (s : Fin c → Option Bool) :
    IsClosedImmersion (projectiveFaceMap (K := K) (t := t) s) := by
  let G := Grading (Option (Index t c)) K
  let H := Grading (Option (FreeIndex t s)) K
  let f := faceRestriction (K := K) (t := t) s
  let hf := relevant_faceRestriction (K := K) (t := t) s
  rw [IsZariskiLocalAtTarget.iff_of_iSup_eq_top (P := @IsClosedImmersion) _
    (iSup_coordinateOpens (Option (Index t c)) K)]
  intro i
  let x : MvPolynomial (Option (Index t c)) K := X i
  have hx : x ∈ G 1 := isHomogeneous_X K i
  let a := Proj.basicOpenIsoSpec G x hx one_pos
  let b := Proj.basicOpenIsoSpec H (f x) (f.map_mem hx) one_pos
  let g := Proj.map f hf
  change IsClosedImmersion (g ∣_ Proj.basicOpen G x)
  have heq : b.inv ≫ g ∣_ Proj.basicOpen G x ≫ a.hom =
      Spec.map (CommRingCat.ofHom (Away.map f x)) := by
    apply (cancel_mono (a.inv ≫ (Proj.basicOpen G x).ι)).mp
    simp only [Category.assoc, Iso.hom_inv_id_assoc, morphismRestrict_ι]
    exact (Proj.awayι_comp_map f hf one_pos x hx)
  rw [← MorphismProperty.cancel_left_of_respectsIso (P := @IsClosedImmersion) b.inv,
    ← MorphismProperty.cancel_right_of_respectsIso (P := @IsClosedImmersion) _ a.hom,
    Category.assoc, heq]
  exact IsClosedImmersion.spec_of_surjective _ (awayRestriction_surjective s hx)


private lemma restriction_pivot (s : Fin c → Option Bool) :
    faceRestriction (K := K) (t := t) s (X none) = X none := by
  simp [faceRestriction, homogeneousFaceVariables]

private def mapToPivot (s : Fin c → Option Bool) (y : MvPolynomial (Option (FreeIndex t s)) K)
    (e : faceRestriction s (X (none : Option (Index t c))) = y) :
    Chart K (none : Option (Index t c)) →+* Away (Grading (Option (FreeIndex t s)) K) y :=
  e ▸ Away.map (faceRestriction s) (X none)

private lemma mapToPivot_mk (s : Fin c → Option Bool) (y : MvPolynomial (Option (FreeIndex t s)) K)
    (e : faceRestriction s (X (none : Option (Index t c))) = y)
    (hy : y ∈ Grading (Option (FreeIndex t s)) K 1)
    (n : ℕ) (p : MvPolynomial (Option (Index t c)) K)
    (hp : p ∈ Grading (Option (Index t c)) K (n • (1 : ℕ))) :
    mapToPivot s y e (Away.mk _ (isHomogeneous_X K none) n p hp) =
      Away.mk _ hy n (faceRestriction s p) ((faceRestriction s).map_mem hp) := by
  subst y
  exact Away.map_mk _ _ _ _ _ _

private lemma awayToFace (s : Fin c → Option Bool) (y : MvPolynomial (Option (FreeIndex t s)) K)
    (e : faceRestriction s (X (none : Option (Index t c))) = y)
    (hy : y ∈ Grading (Option (FreeIndex t s)) K 1) :
    Proj.awayι _ y hy one_pos ≫ projectiveFaceMap s =
      Spec.map (CommRingCat.ofHom (mapToPivot s y e)) ≫
      Proj.awayι _ (X (none : Option (Index t c))) (isHomogeneous_X K none) one_pos := by
  subst y
  exact Proj.awayι_comp_map _ _ one_pos _ _

private lemma faceMap_coordinates (s : Fin c → Option Bool) (a : Chart K (none : Option (Index t c))) :
    affineChartEquiv (FreeIndex t s) K (mapToPivot s (X none) (restriction_pivot s) a) =
      restrictPolynomial s (affineChartEquiv (Index t c) K a) := by
  obtain ⟨n, p, hp, rfl⟩ := Away.mk_surjective _ (isHomogeneous_X K (none : Option (Index t c))) a
  rw [mapToPivot_mk s _ _ (isHomogeneous_X K none), affineChartEquiv_mk, affineChartEquiv_mk]
  have h : (atUnitPivot (FreeIndex t s) K).comp (faceRestriction s).toRingHom =
      (restrictPolynomial s).toRingHom.comp (atUnitPivot (Index t c) K) := by
    apply MvPolynomial.ringHom_ext
    · intro b
      simp [atUnitPivot, faceRestriction, restrictPolynomial]
    · rintro (_ | (i | j))
      · simp [atUnitPivot, faceRestriction, homogeneousFaceVariables]
      · simp [atUnitPivot, faceRestriction, homogeneousFaceVariables, restrictPolynomial, faceVariables]
      · cases h : s j with
        | none => simp [atUnitPivot, faceRestriction, homogeneousFaceVariables, restrictPolynomial,
            faceVariables, h]
        | some b => cases b <;> simp [atUnitPivot, faceRestriction, homogeneousFaceVariables,
            restrictPolynomial, faceVariables, h]
  exact DFunLike.congr_fun h p

/-- Restricting the projective linear face map to the common affine chart
gives ordinary substitution of the selected zero and one endpoints. -/
theorem affineInclusion_projectiveFaceMap (s : Fin c → Option Bool) :
    affineInclusion (FreeIndex t s) K ≫ projectiveFaceMap s =
      Spec.map (CommRingCat.ofHom (restrictPolynomial s).toRingHom) ≫
        affineInclusion (Index t c) K := by
  rw [affineInclusion_coordinates, affineInclusion_coordinates, Category.assoc,
    awayToFace s _ (restriction_pivot s) (isHomogeneous_X K none),
    ← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp]
  congr 2
  apply CommRingCat.hom_ext
  exact RingHom.ext (faceMap_coordinates s)

/-- The projective equation of an endpoint in a cube direction.
The extra coordinate is the homogenizing coordinate. -/
def homogeneousEndpointEquation (j : Fin c) (b : Bool) :
    MvPolynomial (Option (Index t c)) K :=
  if b then X none - X (some (.inr j)) else X (some (.inr j))

/-- Every selected endpoint equation vanishes on the projective face. -/
theorem projectiveFaceMap_mem_endpoint (s : Fin c → Option Bool) (j : Fin c) (b : Bool)
    (hj : s j = some b) (P : ambient (FreeIndex t s) K) :
    homogeneousEndpointEquation (t := t) j b ∈
      ((projectiveFaceMap s) P).asHomogeneousIdeal := by
  change faceRestriction s (homogeneousEndpointEquation (t := t) j b) ∈ P.asHomogeneousIdeal
  have hz : faceRestriction s (homogeneousEndpointEquation (K := K) (t := t) j b) = 0 := by
    cases b <;> simp [homogeneousEndpointEquation, faceRestriction, homogeneousFaceVariables, hj]
  rw [hz]
  exact zero_mem _

/-- Opposite affine endpoints can meet after projective closure only on the
hyperplane at infinity. -/
theorem oppositeFaceImages_at_infinity (s₀ s₁ : Fin c → Option Bool) (j : Fin c)
    (h₀ : s₀ j = some false) (h₁ : s₁ j = some true) (P : ambient (Index t c) K)
    (hp₀ : P ∈ Set.range (projectiveFaceMap s₀)) (hp₁ : P ∈ Set.range (projectiveFaceMap s₁)) :
    (X none : MvPolynomial (Option (Index t c)) K) ∈ P.asHomogeneousIdeal := by
  obtain ⟨p, hp⟩ := hp₀
  obtain ⟨q, hq⟩ := hp₁
  have hx : X (some (.inr j)) ∈ P.asHomogeneousIdeal := by
    rw [← hp]
    exact projectiveFaceMap_mem_endpoint s₀ j false h₀ p
  have hzx : X none - X (some (.inr j)) ∈ P.asHomogeneousIdeal := by
    rw [← hq]
    exact projectiveFaceMap_mem_endpoint s₁ j true h₁ q
  simpa only [sub_add_cancel] using add_mem hzx hx

/-- The closure of the open, parametrized face inside the common projective
space is its entire projective linear subspace. -/
theorem closure_openFace_eq_projectiveFace (B : MvPolynomial (Index t c) K)
    (s : Fin c → Option Bool) (hB : restrictPolynomial s B ≠ 0) :
    closure (Set.range (faceProjectiveInclusion B s ≫ projectiveFaceMap s)) =
      Set.range (projectiveFaceMap (K := K) (t := t) s) := by
  have hd := (face_smoothProperCompactification B s hB).2.1
  change closure (Set.range ((projectiveFaceMap s) ∘ (faceProjectiveInclusion B s))) = _
  rw [Set.range_comp, (projectiveFaceMap s).isClosedEmbedding.isClosedMap.closure_image_eq_of_continuous
    (projectiveFaceMap s).continuous, (faceProjectiveInclusion B s).denseRange.closure_range,
    Set.image_univ]

end
end BinomialPowerSums.RelativeTopDeRham
