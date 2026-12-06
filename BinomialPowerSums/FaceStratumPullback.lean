import BinomialPowerSums.FaceStratumKaehler

/-! # Pullback of Kähler exterior forms to a face

Reduction of tangential coefficients takes every decomposable exterior form
to the exterior product of the ordinary Kähler pullbacks of its factors.
Consequently the differential previously constructed using tangent partials
sends a coefficient times a coordinate wedge to its universal derivative
wedged on the left. Both statements apply after arbitrary pole removal.
-/

namespace BinomialPowerSums.FaceStratumDeRham

open RelativeTopDeRham RelativePeriodAlgebra KaehlerDifferential

noncomputable section
open scoped Classical
variable {K : Type*} [Field K] {t c k : ℕ}
variable (B : MvPolynomial (Index t c) K) (E : Set (Fin c × Bool))

private abbrev ambientBasis := (cotangentBasis B).reindex finSumFinEquiv

private theorem stratumPartial_all_coordinates (i : Directions (t := t) E) (j : Fin (t+c)) :
    stratumPartial B E i (stratumCoordinate B E j) = if i.1 = j then 1 else 0 := by
  change Ideal.Quotient.mk (faceIdeal B E) (fiberDerivative (polarPolynomial B) (finSumFinEquiv.symm i.1)
    (algebraMap _ _ (MvPolynomial.X (finSumFinEquiv.symm j) : MvPolynomial (Index t c) K))) = _
  rw [fiberDerivative_algebraMap]
  by_cases h : i.1 = j
  · subst j
    simp
  · have hij : finSumFinEquiv.symm j ≠ (finSumFinEquiv : Index t c ≃ _).symm i.1 :=
      fun he => h (finSumFinEquiv.symm.injective he.symm)
    simp [MvPolynomial.pderiv_X_of_ne hij, h]

/-- A surviving coordinate of a Kähler pullback is the reduction of the
corresponding coefficient of the original one-form. -/
theorem coord_map (i : Directions (t := t) E) (ω : Ω[OpenRing B⁄K]) :
    (stratumCotangentBasis B E).coord i (map K K (OpenRing B) (FaceRing B E) ω) =
      Ideal.Quotient.mk _ ((ambientBasis B).coord i.1 ω) := by
  let lhs := (((stratumCotangentBasis B E).coord i).restrictScalars (OpenRing B)).comp
    (map K K (OpenRing B) (FaceRing B E))
  let rhs := (Algebra.linearMap (OpenRing B) (FaceRing B E)).comp ((ambientBasis B).coord i.1)
  have h : lhs = rhs := by
    apply (ambientBasis B).ext
    intro j
    change (stratumCotangentBasis B E).coord i (map K K (OpenRing B) (FaceRing B E) ((ambientBasis B) j)) =
      Ideal.Quotient.mk _ ((ambientBasis B).coord i.1 ((ambientBasis B) j))
    rw [Module.Basis.coord_apply (ambientBasis B), Module.Basis.repr_self_apply]
    have hj : ambientBasis B j = D K (OpenRing B) (RelativeTopDeRham.coordinate B (finSumFinEquiv.symm j)) := by
      simp [ambientBasis, Module.Basis.reindex_apply]
    rw [hj, map_D, stratumCotangentBasis_coord_D]
    change stratumPartial B E i (stratumCoordinate B E j) = _
    rw [stratumPartial_all_coordinates]
    by_cases hij : i.1 = j
    · subst j; simp
    · simp [hij, Ne.symm hij]
  exact LinearMap.congr_fun h ω

private theorem ambientExteriorCoordinates (v : Fin k → Ω[OpenRing B⁄K]) (s : Fin k ↪o Fin (t+c)) :
    kaehlerFormEquiv B k (exteriorPower.ιMulti _ k v) s =
      (Matrix.of fun i j => (ambientBasis B).coord (s j) (v i)).det := by
  simp only [kaehlerFormEquiv, Module.Basis.equivFun_apply, Module.Basis.repr_reindex_apply,
    Equiv.symm_symm, exteriorPower.basis_repr_apply, exteriorPower.ιMultiDual_apply_ιMulti,
    Equiv.symm_apply_apply, ambientBasis]

private theorem stratumExteriorCoordinates (v : Fin k → Ω[FaceRing B E⁄K]) (s : TangentWedge (t := t) E k) :
    stratumKaehlerFormEquiv B E k (exteriorPower.ιMulti _ k v) s =
      (Matrix.of fun i j => (stratumCotangentBasis B E).coord ⟨s.1 j,s.2 j⟩ (v i)).det := by
  simp only [stratumKaehlerFormEquiv, Module.Basis.equivFun_apply, Module.Basis.repr_reindex_apply,
    Equiv.symm_trans_apply, Equiv.symm_symm, exteriorPower.basis_repr_apply,
    exteriorPower.ιMultiDual_apply_ιMulti, Equiv.symm_apply_apply, tangentWedgeEquiv]
  rfl

/-- Pullback of exterior forms, expressed in Kähler modules over their own rings. -/
def kaehlerPullback (k : ℕ) :
    (⋀[OpenRing B]^k Ω[OpenRing B⁄K]) →ₗ[K] (⋀[FaceRing B E]^k Ω[FaceRing B E⁄K]) :=
  (((stratumKaehlerFormEquiv B E k).symm.toLinearMap.restrictScalars K).comp (pullback B E k)).comp
    ((kaehlerFormEquiv B k).toLinearMap.restrictScalars K)

/-- Pullback takes an exterior product to the product of the canonical
Kähler pullbacks of all its one-form factors. -/
theorem kaehlerPullback_ιMulti (v : Fin k → Ω[OpenRing B⁄K]) :
    kaehlerPullback B E k (exteriorPower.ιMulti _ k v) =
      exteriorPower.ιMulti _ k (fun i => map K K (OpenRing B) (FaceRing B E) (v i)) := by
  apply (stratumKaehlerFormEquiv B E k).injective
  ext s
  change (stratumKaehlerFormEquiv B E k) ((stratumKaehlerFormEquiv B E k).symm _) s = _
  rw [LinearEquiv.apply_symm_apply, stratumExteriorCoordinates]
  change Ideal.Quotient.mk (faceIdeal B E) ((kaehlerFormEquiv B k) (exteriorPower.ιMulti _ k v) s.1) = _
  rw [ambientExteriorCoordinates, RingHom.map_det]
  simp only [coord_map]
  rfl

/-- Exterior differentiation on the face Kähler powers. -/
def stratumExteriorD (k : ℕ) :
    (⋀[FaceRing B E]^k Ω[FaceRing B E⁄K]) →ₗ[K] (⋀[FaceRing B E]^(k+1) Ω[FaceRing B E⁄K]) :=
  (((stratumKaehlerFormEquiv B E (k+1)).symm.toLinearMap.restrictScalars K).comp (d B E k)).comp
    ((stratumKaehlerFormEquiv B E k).toLinearMap.restrictScalars K)

/-- Pullback commutes with exterior differentiation in the Kähler model. -/
theorem stratumExteriorD_pullback (v : ⋀[OpenRing B]^k Ω[OpenRing B⁄K]) :
    stratumExteriorD B E k (kaehlerPullback B E k v) =
      kaehlerPullback B E (k+1) (kaehlerExteriorD B k v) := by
  apply (stratumKaehlerFormEquiv B E (k+1)).injective
  simp only [stratumExteriorD, kaehlerPullback, kaehlerExteriorD, LinearMap.comp_apply,
    LinearMap.restrictScalars_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, d_pullback]

/-- Pullback sends multiplication by a regular function to multiplication by
its class in the quotient ring. -/
theorem kaehlerPullback_smul (a : OpenRing B) (v : ⋀[OpenRing B]^k Ω[OpenRing B⁄K]) :
    kaehlerPullback B E k (a • v) = Ideal.Quotient.mk (faceIdeal B E) a • kaehlerPullback B E k v := by
  apply (stratumKaehlerFormEquiv B E k).injective
  simp only [kaehlerPullback, LinearMap.comp_apply, LinearMap.restrictScalars_apply, LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply, map_smul]
  funext w
  change Ideal.Quotient.mk (faceIdeal B E) (a * (kaehlerFormEquiv B k v) w.1) = _
  exact map_mul (Ideal.Quotient.mk (faceIdeal B E)) _ _

set_option maxHeartbeats 1200000 in
/-- On a regular coefficient times a wedge of free coordinate differentials,
the differential is the universal derivative of the coefficient wedged on the left. -/
theorem stratumExteriorD_coordinate_wedge (a : FaceRing B E) (u : TangentWedge (t := t) E k) :
    let dx := fun i => D K (FaceRing B E) (stratumCoordinate B E (u.1 i))
    stratumExteriorD B E k (a • exteriorPower.ιMulti _ k dx) =
      exteriorPower.ιMulti _ (k+1) (Fin.cons (D K (FaceRing B E) a) dx) := by
  obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective a
  let dx := fun i => D K (OpenRing B) (RelativeTopDeRham.coordinate B (finSumFinEquiv.symm (u.1 i)))
  let φ := map K K (OpenRing B) (FaceRing B E)
  have h := congrArg (kaehlerPullback B E (k+1)) (kaehlerExteriorD_coordinate_wedge B b u.1)
  rw [← stratumExteriorD_pullback, kaehlerPullback_smul, kaehlerPullback_ιMulti, kaehlerPullback_ιMulti] at h
  change stratumExteriorD B E k (_ • exteriorPower.ιMulti _ k (fun i => φ (dx i))) =
    exteriorPower.ιMulti _ (k+1) (fun i => φ (Fin.cons (α := fun _ : Fin (k+1) => Ω[OpenRing B⁄K]) (D K (OpenRing B) b) dx i)) at h
  have hf : (fun i => φ (Fin.cons (α := fun _ : Fin (k+1) => Ω[OpenRing B⁄K]) (D K (OpenRing B) b) dx i)) =
      Fin.cons (α := fun _ : Fin (k+1) => Ω[FaceRing B E⁄K]) (φ (D K (OpenRing B) b)) (fun i => φ (dx i)) := by
    funext i
    refine Fin.cases rfl (fun _ => rfl) i
  rw [hf] at h
  simpa only [φ, dx, map_D, stratumCoordinate, Ideal.Quotient.algebraMap_eq] using h


/-- The coefficientwise relative de Rham condition on an ambient exterior
Kähler form is precisely vanishing of its Kähler pullback to every facet. -/
theorem mem_relative_iff_kaehlerPullback_facets (v : ⋀[OpenRing B]^k Ω[OpenRing B⁄K]) :
    kaehlerFormEquiv B k v ∈ AffineRelativeForms B k ↔
      ∀ j : Fin c, ∀ b : Bool, kaehlerPullback B {(j,b)} k v = 0 := by
  rw [mem_relative_iff_facet_pullback]
  have h (j : Fin c) (b : Bool) :
      kaehlerPullback B {(j,b)} k v = 0 ↔
        pullback B {(j,b)} k (kaehlerFormEquiv B k v) = 0 := by
    change (stratumKaehlerFormEquiv B {(j,b)} k).symm _ = 0 ↔ _
    exact (stratumKaehlerFormEquiv B {(j,b)} k).symm.map_eq_zero_iff
  simp only [h]
/-- Exterior forms in degrees above the number of free coordinates vanish. -/
theorem stratum_form_eq_zero_of_card_lt
    (hk : Fintype.card (Directions (t := t) E) < k)
    (v : ⋀[FaceRing B E]^k Ω[FaceRing B E⁄K]) : v = 0 := by
  apply (stratumKaehlerFormEquiv B E k).injective
  funext w
  let f := (tangentWedgeEquiv E k).symm w
  have h := Fintype.card_le_of_injective f f.injective
  rw [Fintype.card_fin] at h
  exact False.elim (hk.not_ge h)

/-- Any stratum containing at least one face has fewer free directions than
the ambient dimension, even when localization makes the stratum empty. -/
theorem card_directions_lt_of_nonempty (he : E.Nonempty) :
    Fintype.card (Directions (t := t) E) < t+c := by
  obtain ⟨e,he⟩ := he
  have h : ¬ Tangent E ((finSumFinEquiv : Index t c ≃ _) (.inr e.1)) :=
    fun hi => hi e he rfl
  simpa only [Fintype.card_fin] using Fintype.card_subtype_lt h

/-- A regular top form on the polar open has zero Kähler pullback to every
nonempty collection of faces. It therefore has zero face components in
the augmented relative de Rham complex. -/
theorem kaehlerPullback_top_eq_zero (he : E.Nonempty)
    (v : ⋀[OpenRing B]^(t+c) Ω[OpenRing B⁄K]) : kaehlerPullback B E (t+c) v = 0 :=
  stratum_form_eq_zero_of_card_lt B E (card_directions_lt_of_nonempty E he) _

section Nested

variable {E} {F : Set (Fin c × Bool)}

/-- The canonical pullback of Kähler one-forms along the quotient map
between two face rings. -/
def faceMapOne (h : E ⊆ F) : Ω[FaceRing B E⁄K] →+ Ω[FaceRing B F⁄K] :=
  letI := (Ideal.Quotient.factorₐ K (faceIdeal_mono B h)).toRingHom.toAlgebra
  letI : SMulCommClass K (FaceRing B E) (FaceRing B F) :=
    ⟨fun x y z => by
      change x • (Ideal.Quotient.factor (faceIdeal_mono B h) y * z) =
        Ideal.Quotient.factor (faceIdeal_mono B h) y * (x • z)
      exact (mul_smul_comm _ _ _).symm⟩
  (map K K (FaceRing B E) (FaceRing B F)).toAddMonoidHom

theorem faceMapOne_D (h : E ⊆ F) (a : FaceRing B E) :
    faceMapOne B h (D K (FaceRing B E) a) =
      D K (FaceRing B F) (Ideal.Quotient.factor (faceIdeal_mono B h) a) := by
  let := (Ideal.Quotient.factorₐ K (faceIdeal_mono B h)).toRingHom.toAlgebra
  let : SMulCommClass K (FaceRing B E) (FaceRing B F) :=
    ⟨fun x y z => by
      change x • (Ideal.Quotient.factor (faceIdeal_mono B h) y * z) =
        Ideal.Quotient.factor (faceIdeal_mono B h) y * (x • z)
      exact (mul_smul_comm _ _ _).symm⟩
  exact map_D K K (FaceRing B E) (FaceRing B F) a

theorem faceMapOne_smul (h : E ⊆ F) (a : FaceRing B E) (ω : Ω[FaceRing B E⁄K]) :
    faceMapOne B h (a • ω) =
      Ideal.Quotient.factor (faceIdeal_mono B h) a • faceMapOne B h ω := by
  let := (Ideal.Quotient.factorₐ K (faceIdeal_mono B h)).toRingHom.toAlgebra
  let : SMulCommClass K (FaceRing B E) (FaceRing B F) :=
    ⟨fun x y z => by
      change x • (Ideal.Quotient.factor (faceIdeal_mono B h) y * z) =
        Ideal.Quotient.factor (faceIdeal_mono B h) y * (x • z)
      exact (mul_smul_comm _ _ _).symm⟩
  exact (map K K (FaceRing B E) (FaceRing B F)).map_smul a ω

theorem faceMapOne_ambient (h : E ⊆ F) (ω : Ω[OpenRing B⁄K]) :
    faceMapOne B h (map K K (OpenRing B) (FaceRing B E) ω) =
      map K K (OpenRing B) (FaceRing B F) ω := by
  classical
  rw [← (cotangentBasis B).sum_repr ω, map_sum, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [(map K K (OpenRing B) (FaceRing B E)).map_smul,
    (map K K (OpenRing B) (FaceRing B F)).map_smul, cotangentBasis_apply, map_D, map_D]
  let a := (cotangentBasis B).repr ω i
  change faceMapOne B h (Ideal.Quotient.mk (faceIdeal B E) a • _) =
    Ideal.Quotient.mk (faceIdeal B F) a • _
  rw [faceMapOne_smul, faceMapOne_D]
  rfl

/-- Restrict exterior forms along a nested pair of faces. -/
def kaehlerRestrict (h : E ⊆ F) (k : ℕ) :
    (⋀[FaceRing B E]^k Ω[FaceRing B E⁄K]) →ₗ[K] (⋀[FaceRing B F]^k Ω[FaceRing B F⁄K]) :=
  (((stratumKaehlerFormEquiv B F k).symm.toLinearMap.restrictScalars K).comp (restrict B h k)).comp
    ((stratumKaehlerFormEquiv B E k).toLinearMap.restrictScalars K)

theorem kaehlerRestrict_pullback (h : E ⊆ F) (v : ⋀[OpenRing B]^k Ω[OpenRing B⁄K]) :
    kaehlerRestrict B h k (kaehlerPullback B E k v) = kaehlerPullback B F k v := by
  simp only [kaehlerRestrict, kaehlerPullback, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
    LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, restrict_pullback]

/-- For each inclusion of face strata, restriction in all exterior degrees
is the exterior product of its canonical Kähler pullback on one-forms. -/
theorem kaehlerRestrict_ιMulti (h : E ⊆ F) (v : Fin k → Ω[FaceRing B E⁄K]) :
    kaehlerRestrict B h k (exteriorPower.ιMulti _ k v) =
      exteriorPower.ιMulti _ k (fun i => faceMapOne B h (v i)) := by
  have hsurj : Function.Surjective (map K K (OpenRing B) (FaceRing B E)) :=
    map_surjective_of_surjective K K _ _ Ideal.Quotient.mk_surjective
  choose u hu using fun i => hsurj (v i)
  rw [show v = fun i => map K K (OpenRing B) (FaceRing B E) (u i) from funext fun i => (hu i).symm,
    ← kaehlerPullback_ιMulti, kaehlerRestrict_pullback, kaehlerPullback_ιMulti]
  simp only [faceMapOne_ambient]

theorem stratumExteriorD_restrict (h : E ⊆ F) (v : ⋀[FaceRing B E]^k Ω[FaceRing B E⁄K]) :
    stratumExteriorD B F k (kaehlerRestrict B h k v) =
      kaehlerRestrict B h (k+1) (stratumExteriorD B E k v) := by
  simp only [stratumExteriorD, kaehlerRestrict, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
    LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, restrict_d]

end Nested

end

end BinomialPowerSums.FaceStratumDeRham
