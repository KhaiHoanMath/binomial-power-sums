import BinomialPowerSums.FaceStratumDeRham

/-! # The Kähler basis of a localized coordinate face

The tangent partials are dual to the surviving coordinate differentials.
These differentials span because the quotient map from the ambient cotangent
module is surjective and the differentials of the fixed coordinates vanish.
This identifies the tangential coefficient complex with actual exterior forms
over the quotient ring, including strata on which the polar open is empty.
-/

namespace BinomialPowerSums.FaceStratumDeRham

open RelativeTopDeRham RelativePeriodAlgebra KaehlerDifferential

noncomputable section
open scoped Classical
variable {K : Type*} [Field K] {t c k : ℕ}
variable (B : MvPolynomial (Index t c) K) (E : Set (Fin c × Bool))

/-- The surviving directions, with their original coordinate order. -/
abbrev Directions := {i : Fin (t+c) // Tangent E i}

/-- Tangential partial differentiation as a derivation over the coefficient field. -/
def stratumPartial (i : Directions (t := t) E) :
    Derivation K (FaceRing B E) (FaceRing B E) := by
  let q := (Ideal.Quotient.mkₐ K (faceIdeal B E)).toLinearMap
  let δ := fiberDerivative (polarPolynomial B) (finSumFinEquiv.symm i.1)
  let L : FaceRing B E →ₗ[K] FaceRing B E :=
    { (tangentDerivative B i.2) with
      map_smul' := fun z x => by
        obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
        change tangentDerivative B i.2 (z • q a) = z • q (δ a)
        rw [← q.map_smul, ← q.map_smul]
        exact congrArg q (δ.map_smul z a) }
  exact Derivation.mk' L fun x y => by
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective y
    change Ideal.Quotient.mk _ (δ (a*b)) =
      Ideal.Quotient.mk _ a * Ideal.Quotient.mk _ (δ b) +
      Ideal.Quotient.mk _ b * Ideal.Quotient.mk _ (δ a)
    simp [δ.leibniz, smul_eq_mul]

/-- The class of an ambient coordinate in the face ring. -/
def stratumCoordinate (i : Fin (t+c)) : FaceRing B E :=
  Ideal.Quotient.mk _ (RelativeTopDeRham.coordinate B (finSumFinEquiv.symm i))

/-- The differential of a fixed coordinate is zero on the corresponding stratum. -/
theorem D_fixedCoordinate (j : Fin c) (b : Bool) (he : (j,b) ∈ E) :
    D K (FaceRing B E) (stratumCoordinate B E (finSumFinEquiv (.inr j))) = 0 := by
  have hz : Ideal.Quotient.mk (faceIdeal B E) (faceEquation B (j,b)) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨(j,b),he,rfl⟩)
  simp only [stratumCoordinate, Equiv.symm_apply_apply]
  cases b with
  | false =>
    change Ideal.Quotient.mk _ (RelativeTopDeRham.coordinate B (.inr j)) = 0 at hz
    rw [hz, map_zero]
  | true =>
    have hone : 1 - Ideal.Quotient.mk (faceIdeal B E) (RelativeTopDeRham.coordinate B (.inr j)) = 0 := by
      simpa only [faceEquation, if_true, map_sub, map_one] using hz
    rw [← sub_eq_zero.mp hone, Derivation.map_one_eq_zero]

@[simp] theorem stratumPartial_coordinate (i j : Directions (t := t) E) :
    stratumPartial B E i (stratumCoordinate B E j.1) = if i = j then 1 else 0 := by
  change Ideal.Quotient.mk (faceIdeal B E) (fiberDerivative (polarPolynomial B) (finSumFinEquiv.symm i.1)
    (algebraMap _ _ (MvPolynomial.X (finSumFinEquiv.symm j.1) : MvPolynomial (Index t c) K))) = _
  rw [fiberDerivative_algebraMap]
  by_cases h : i = j
  · subst j
    simp
  · have hij : finSumFinEquiv.symm j.1 ≠ (finSumFinEquiv : Index t c ≃ _).symm i.1 :=
      fun hij => h (Subtype.ext (finSumFinEquiv.symm.injective hij.symm))
    simp [MvPolynomial.pderiv_X_of_ne hij, h]

/-- Universal differentials of the free coordinate functions on the quotient. -/
def coordinateOneForm (i : Directions (t := t) E) : Ω[FaceRing B E⁄K] :=
  D K (FaceRing B E) (stratumCoordinate B E i.1)

private theorem coordinateOneForm_independent :
    LinearIndependent (FaceRing B E) (coordinateOneForm B E) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro g hg i
  have h := congrArg (stratumPartial B E i).liftKaehlerDifferential hg
  simpa [coordinateOneForm, map_sum, map_smul] using h

private theorem coordinateOneForm_span :
    ⊤ ≤ Submodule.span (FaceRing B E) (Set.range (coordinateOneForm B E)) := by
  classical
  let f := KaehlerDifferential.map K K (OpenRing B) (FaceRing B E)
  have hsurj : Function.Surjective f :=
    map_surjective_of_surjective K K _ _ Ideal.Quotient.mk_surjective
  let V := Submodule.span (FaceRing B E) (Set.range (coordinateOneForm B E))
  have hi (i : Index t c) : f (cotangentBasis B i) ∈ V := by
    rw [cotangentBasis_apply]
    change map K K (OpenRing B) (FaceRing B E) (D K (OpenRing B) _) ∈ _
    rw [map_D]
    have heq : D K (FaceRing B E) (algebraMap (OpenRing B) (FaceRing B E)
        (RelativeTopDeRham.coordinate B i)) =
        D K (FaceRing B E) (stratumCoordinate B E (finSumFinEquiv i)) := by
      simp [stratumCoordinate]
    rw [heq]
    by_cases ht : Tangent E (finSumFinEquiv i)
    · exact Submodule.subset_span ⟨⟨_,ht⟩,rfl⟩
    · simp only [Tangent, not_forall, not_not] at ht
      obtain ⟨e,he,hi⟩ := ht
      rw [hi, D_fixedCoordinate B E e.1 e.2 he]
      exact V.zero_mem
  intro x _
  obtain ⟨y,rfl⟩ := hsurj x
  rw [← (cotangentBasis B).sum_repr y, map_sum]
  apply V.sum_mem
  intro i _
  rw [map_smul]
  exact (V.restrictScalars (OpenRing B)).smul_mem _ (hi i)

/-- The ordinary Kähler module of the face quotient has precisely the
surviving coordinate differentials as basis. -/
def stratumCotangentBasis :
    Module.Basis (Directions (t := t) E) (FaceRing B E) Ω[FaceRing B E⁄K] :=
  Module.Basis.mk (coordinateOneForm_independent B E) (coordinateOneForm_span B E)

@[simp] theorem stratumCotangentBasis_apply (i : Directions (t := t) E) :
    stratumCotangentBasis B E i = coordinateOneForm B E i :=
  Module.Basis.mk_apply _ _ _

/-- The coordinates of the universal derivative are the tangent partials. -/
theorem stratumCotangentBasis_coord_D (i : Directions (t := t) E) (a : FaceRing B E) :
    (stratumCotangentBasis B E).coord i (D K (FaceRing B E) a) = stratumPartial B E i a := by
  classical
  have h : (stratumCotangentBasis B E).coord i = (stratumPartial B E i).liftKaehlerDifferential := by
    apply (stratumCotangentBasis B E).ext
    intro j
    rw [Module.Basis.coord_apply, Module.Basis.repr_self, stratumCotangentBasis_apply,
      coordinateOneForm, Derivation.liftKaehlerDifferential_comp_D, stratumPartial_coordinate]
    by_cases he : i = j
    · subst j; simp
    · simp [he]
  rw [h, Derivation.liftKaehlerDifferential_comp_D]

/-- Increasing wedges in the surviving coordinates are exactly the ambient
wedges all of whose entries survive. -/
def tangentWedgeEquiv (k : ℕ) :
    (Fin k ↪o Directions (t := t) E) ≃ TangentWedge (t := t) E k where
  toFun f := ⟨f.trans (OrderEmbedding.subtype _), fun i => (f i).2⟩
  invFun w := ⟨⟨fun i => ⟨w.1 i,w.2 i⟩, fun _ _ h => w.1.injective (congrArg Subtype.val h)⟩,
    fun {_ _} => w.1.le_iff_le⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The tangential coefficients in degree k are coordinates on the actual
k-th exterior power of the Kähler module of the face ring. -/
def stratumKaehlerFormEquiv (k : ℕ) :
    (⋀[FaceRing B E]^k Ω[FaceRing B E⁄K]) ≃ₗ[FaceRing B E] Form B E k :=
  (((stratumCotangentBasis B E).exteriorPower k).reindex
    (Set.powersetCard.ofFinEmbEquiv.symm.trans (tangentWedgeEquiv E k))).equivFun

end

end BinomialPowerSums.FaceStratumDeRham
