import BinomialPowerSums.RelativeTopDeRham
import Mathlib.RingTheory.Smooth.Basic
import Mathlib.RingTheory.Localization.Ideal

/-! # Smoothness of the open coordinate-face strata

A compatible intersection selects at most one endpoint of each interval
variable. Its ambient affine quotient is a polynomial algebra on the remaining
coordinates. The open face is obtained by inverting the restriction of the
same polar polynomial, including its torus-coordinate factors.
-/

namespace BinomialPowerSums.RelativeTopDeRham

noncomputable section
open MvPolynomial
variable {K : Type*} [Field K] {t c : ℕ}

/-- A compatible collection of coordinate faces, given by the chosen
endpoint in each fixed interval direction. -/
def selectedFaces (s : Fin c → Option Bool) : Set (Fin c × Bool) :=
  {e | s e.1 = some e.2}

abbrev FreeIndex (t : ℕ) (s : Fin c → Option Bool) := Fin t ⊕ {j : Fin c // s j = none}

private def includeFree (s : Fin c → Option Bool) : FreeIndex t s → Index t c :=
  Sum.map id Subtype.val

def affineFaceEquation (e : Fin c × Bool) : MvPolynomial (Index t c) K :=
  if e.2 then 1 - X (.inr e.1) else X (.inr e.1)

def affineFaceIdeal (K : Type*) [Field K] (t : ℕ) (s : Fin c → Option Bool) :
    Ideal (MvPolynomial (Index t c) K) :=
  Ideal.span (affineFaceEquation '' selectedFaces s)

/-- Substitute each selected endpoint, retaining precisely the free coordinates. -/
def faceVariables (s : Fin c → Option Bool) : Index t c → MvPolynomial (FreeIndex t s) K
  | .inl i => X (.inl i)
  | .inr j => if h : s j = none then X (.inr ⟨j,h⟩) else if s j = some true then 1 else 0

def restrictPolynomial (s : Fin c → Option Bool) : MvPolynomial (Index t c) K →ₐ[K]
    MvPolynomial (FreeIndex t s) K := aeval (faceVariables s)

private theorem reduce_face_eq_zero (s : Fin c → Option Bool) :
    affineFaceIdeal K t s ≤ RingHom.ker (restrictPolynomial (K:=K) (t:=t) s) := by
  apply Ideal.span_le.mpr
  rintro _ ⟨⟨j,b⟩,hj,rfl⟩
  change s j = some b at hj
  change restrictPolynomial s (affineFaceEquation (j,b)) = 0
  cases b <;> simp [affineFaceEquation, restrictPolynomial, faceVariables, hj]

private def quotientReduction (s : Fin c → Option Bool) :
    (MvPolynomial (Index t c) K ⧸ affineFaceIdeal K t s) →ₐ[K] MvPolynomial (FreeIndex t s) K :=
  Ideal.Quotient.liftₐ _ (restrictPolynomial s) (fun _ h => reduce_face_eq_zero s h)

private def quotientInclusion (s : Fin c → Option Bool) :
    MvPolynomial (FreeIndex t s) K →ₐ[K] (MvPolynomial (Index t c) K ⧸ affineFaceIdeal K t s) :=
  (Ideal.Quotient.mkₐ K _).comp (rename (includeFree s))

private theorem reduction_mk (s : Fin c → Option Bool) (p : MvPolynomial (Index t c) K) :
    quotientReduction s (Ideal.Quotient.mk _ p) = restrictPolynomial s p := rfl

private theorem inclusion_X (s : Fin c → Option Bool) (i : FreeIndex t s) :
    quotientInclusion (K:=K) s (X i) = Ideal.Quotient.mk _ (X (includeFree s i)) := by
  simp [quotientInclusion]

private theorem affine_fixed_zero (s : Fin c → Option Bool) (j : Fin c) (b : Bool)
    (hj : s j = some b) : Ideal.Quotient.mk (affineFaceIdeal K t s)
      (affineFaceEquation (j,b)) = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨(j,b), hj, rfl⟩)

/-- The affine coordinate-face quotient is a polynomial algebra on its free
interval and torus coordinates. -/
def affineFaceEquiv (s : Fin c → Option Bool) :
    (MvPolynomial (Index t c) K ⧸ affineFaceIdeal K t s) ≃ₐ[K] MvPolynomial (FreeIndex t s) K := by
  apply AlgEquiv.ofAlgHom (quotientReduction s) (quotientInclusion s)
  · apply MvPolynomial.algHom_ext
    intro i
    change quotientReduction s (quotientInclusion s (X i)) = X i
    rw [inclusion_X, reduction_mk]
    change aeval _ (X _) = _
    rw [aeval_X]
    cases i with
    | inl i => rfl
    | inr j => simp [includeFree, faceVariables, j.property]
  · apply Ideal.Quotient.algHom_ext
    apply MvPolynomial.algHom_ext
    intro i
    change quotientInclusion s (quotientReduction s (Ideal.Quotient.mk _ (X i))) = _
    rw [reduction_mk]
    change quotientInclusion s (aeval _ (X i)) = _
    rw [aeval_X]
    change quotientInclusion s (faceVariables s i) = Ideal.Quotient.mk _ (X i)
    cases i with
    | inl i => exact inclusion_X s (.inl i)
    | inr j =>
      cases h : s j with
      | none => simp [faceVariables, h, inclusion_X, includeFree]
      | some b =>
        have hzero := affine_fixed_zero (K:=K) (t:=t) s j b h
        cases b with
        | false =>
          change Ideal.Quotient.mk (affineFaceIdeal K t s) (X (.inr j)) = 0 at hzero
          simpa [faceVariables, h] using hzero.symm
        | true =>
          have hone : 1 - (Ideal.Quotient.mk (affineFaceIdeal K t s)) (X (.inr j)) = 0 := by
            simpa [affineFaceEquation] using hzero
          simpa [faceVariables, h] using sub_eq_zero.mp hone

private theorem map_affineFaceIdeal (B : MvPolynomial (Index t c) K) (s : Fin c → Option Bool) :
    (affineFaceIdeal K t s).map (algebraMap _ (OpenRing B)) = faceIdeal B (selectedFaces s) := by
  rw [affineFaceIdeal, Ideal.map_span, Set.image_image, faceIdeal]
  apply congrArg Ideal.span
  apply Set.image_congr
  rintro ⟨j,b⟩ _
  cases b <;> simp [affineFaceEquation, faceEquation, coordinate]

private def openFaceEquivData (B : MvPolynomial (Index t c) K) (s : Fin c → Option Bool) :
    {e : (OpenRing B ⧸ faceIdeal B (selectedFaces s)) ≃ₐ[K]
        Localization.Away (restrictPolynomial s (polarPolynomial B)) //
      ∀ p : MvPolynomial (Index t c) K,
        e (Ideal.Quotient.mk _ (algebraMap _ (OpenRing B) p)) =
          algebraMap _ _ (restrictPolynomial s p)} := by
  rw [← map_affineFaceIdeal]
  let P := MvPolynomial (Index t c) K
  let I := affineFaceIdeal K t s
  let Q := P ⧸ I
  let U := OpenRing B ⧸ I.map (algebraMap P (OpenRing B))
  have : IsLocalization.Away (algebraMap P Q (polarPolynomial B)) U := by
    have h : IsLocalization (Algebra.algebraMapSubmonoid Q (Submonoid.powers (polarPolynomial B))) U :=
      inferInstance
    simpa only [Algebra.algebraMapSubmonoid, Submonoid.map_powers] using h
  have : IsScalarTower K Q U := by
    refine IsScalarTower.of_algebraMap_eq (R:=K) (S:=Q) (A:=U) ?_
    intro z
    change Ideal.Quotient.mk _ (algebraMap K (OpenRing B) z) =
      Ideal.Quotient.mk _ (algebraMap P (OpenRing B) (algebraMap K P z))
    exact congrArg _ (IsScalarTower.algebraMap_apply K P (OpenRing B) z)
  have hmap : (Submonoid.powers (algebraMap P Q (polarPolynomial B))).map
      (affineFaceEquiv s).toMonoidHom = Submonoid.powers (restrictPolynomial s (polarPolynomial B)) := by
    rw [Submonoid.map_powers]
    rfl
  refine ⟨IsLocalization.algEquivOfAlgEquiv U _ (affineFaceEquiv s) hmap,?_⟩
  intro p
  exact IsLocalization.algEquivOfAlgEquiv_eq hmap (Ideal.Quotient.mk _ p)

/-- On the open variety, a coordinate face is the principal open cut out by
the restricted polar polynomial in its free-coordinate affine space. -/
def openFaceEquiv (B : MvPolynomial (Index t c) K) (s : Fin c → Option Bool) :
    (OpenRing B ⧸ faceIdeal B (selectedFaces s)) ≃ₐ[K]
      Localization.Away (restrictPolynomial s (polarPolynomial B)) :=
  (openFaceEquivData B s).1

/-- On an ambient polynomial the face chart evaluates precisely the coordinates
specified by the endpoints of the face. -/
@[simp] theorem openFaceEquiv_polynomial (B : MvPolynomial (Index t c) K) (s : Fin c → Option Bool)
    (p : MvPolynomial (Index t c) K) :
    openFaceEquiv B s (Ideal.Quotient.mk _ (algebraMap _ (OpenRing B) p)) =
      algebraMap _ (Localization.Away (restrictPolynomial s (polarPolynomial B))) (restrictPolynomial s p) :=
  (openFaceEquivData B s).2 p

/-- Every compatible intersection of the open coordinate faces is smooth over
the coefficient field, in particular over the parameter field ℚ(z). -/
theorem smooth_faceStratum (B : MvPolynomial (Index t c) K) (s : Fin c → Option Bool) :
    Algebra.Smooth K (OpenRing B ⧸ faceIdeal B (selectedFaces s)) := by
  let P := MvPolynomial (FreeIndex t s) K
  let f : P := restrictPolynomial s (polarPolynomial B)
  let : Algebra.Smooth K P := {}
  let : Algebra.Smooth P (Localization.Away f) := Algebra.Smooth.of_isLocalization_Away f
  let : Algebra.Smooth K (Localization.Away f) := Algebra.Smooth.comp K P _
  exact Algebra.Smooth.of_equiv (openFaceEquiv B s).symm

end
end BinomialPowerSums.RelativeTopDeRham
