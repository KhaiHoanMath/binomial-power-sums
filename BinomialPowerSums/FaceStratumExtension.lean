import BinomialPowerSums.FaceStratumDeRham
import BinomialPowerSums.RelativeFaceSmooth
import Mathlib.RingTheory.Localization.Ideal

/-! # Extending functions from a face while preserving boundary conditions

Replace the coordinates fixed on a face by their endpoints in a polynomial
numerator. The resulting lift vanishes on any prescribed collection of the
remaining facets on which the original function vanished. The denominator
must be kept in ambient coordinates. Localization preserves finite intersections
of ideals, so one common numerator suffices for all the prescribed facets.
-/

namespace BinomialPowerSums.FaceStratumExtension
open RelativeTopDeRham FaceStratumDeRham MvPolynomial

noncomputable section

variable {K : Type*} [Field K] {t c : ℕ}
variable (B : MvPolynomial (Index t c) K)

private theorem equation_mem {E : Set (Fin c × Bool)} {e : Fin c × Bool} (h : e ∈ E) :
    faceEquation B e ∈ faceIdeal B E :=
  Ideal.subset_span ⟨e,h,rfl⟩

/-- Opposite endpoints cut out the empty scheme on their intersection. -/
theorem subsingleton_face_conflict {E : Set (Fin c × Bool)} {j : Fin c}
    (h₀ : (j,false) ∈ E) (h₁ : (j,true) ∈ E) : Subsingleton (FaceRing B E) := by
  apply Ideal.Quotient.subsingleton_iff.mpr
  apply (Ideal.eq_top_iff_one _).mpr
  have h := (faceIdeal B E).add_mem (equation_mem B h₀) (equation_mem B h₁)
  simpa [faceEquation] using h

private theorem coordinate_zero (j : Fin c) :
    Ideal.Quotient.mk (faceIdeal B {(j,false)}) (RelativeTopDeRham.coordinate B (.inr j)) = 0 := by
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  exact equation_mem B (e := (j,false)) (Set.mem_singleton _)

private theorem coordinate_one (j : Fin c) :
    Ideal.Quotient.mk (faceIdeal B {(j,true)}) (RelativeTopDeRham.coordinate B (.inr j)) = 1 := by
  have h : Ideal.Quotient.mk (faceIdeal B {(j,true)}) (1 - RelativeTopDeRham.coordinate B (.inr j)) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (equation_mem B (e := (j,true)) (Set.mem_singleton _))
  rw [map_sub, map_one, sub_eq_zero] at h
  exact h.symm

/-- One can prescribe tangential forms independently on two opposite facets
of an arbitrary cube. Multiplication by the two linear endpoint functions makes
the interpolation valid in the localized ambient ring. -/
theorem interpolate_opposite (j : Fin c) (k : ℕ)
    (a : Form B {(j,false)} k) (b : Form B {(j,true)} k) :
    ∃ v : CoordinateForm (t+c) k (OpenRing B),
      pullback B {(j,false)} k v = a ∧ pullback B {(j,true)} k v = b := by
  obtain ⟨u,rfl⟩ := pullback_surjective B _ k a
  obtain ⟨v,rfl⟩ := pullback_surjective B _ k b
  let x := RelativeTopDeRham.coordinate B (.inr j)
  refine ⟨fun w => (1-x) * u w + x * v w, ?_, ?_⟩
  · funext w
    change Ideal.Quotient.mk _ ((1-x) * u w.1 + x * v w.1) = Ideal.Quotient.mk _ (u w.1)
    simp [map_add, map_mul, map_sub, x, coordinate_zero B j]
  · funext w
    change Ideal.Quotient.mk _ ((1-x) * u w.1 + x * v w.1) = Ideal.Quotient.mk _ (v w.1)
    simp [map_add, map_mul, map_sub, x, coordinate_one B j]

private abbrev P (K : Type*) [Field K] (t c : ℕ) := MvPolynomial (Index t c) K

private def J (E : Set (Fin c × Bool)) : Ideal (P K t c) :=
  Ideal.span (affineFaceEquation '' E)

private theorem map_J (E : Set (Fin c × Bool)) :
    (J (K:=K) (t:=t) E).map (algebraMap _ (OpenRing B)) = faceIdeal B E := by
  rw [J, Ideal.map_span, Set.image_image, faceIdeal]
  congr 2
  funext ⟨j,b⟩
  cases b <;> simp [affineFaceEquation, faceEquation, RelativeTopDeRham.coordinate]

private def specialize (s : Fin c → Option Bool) : P K t c →ₐ[K] P K t c :=
  (rename (Sum.map id Subtype.val : FreeIndex t s → Index t c)).comp (restrictPolynomial s)

private theorem specialize_mod (s : Fin c → Option Bool) (a : P K t c) :
    specialize s a - a ∈ J (selectedFaces s) := by
  apply Ideal.Quotient.eq.mp
  exact (affineFaceEquiv s).symm_apply_apply (Ideal.Quotient.mk (affineFaceIdeal K t s) a)

private theorem specialize_mem (s : Fin c → Option Bool) (e : Fin c × Bool)
    (he : s e.1 = none) {a : P K t c} (h : a ∈ J (insert e (selectedFaces s))) :
    specialize s a ∈ J {e} := by
  have hin : J (K:=K) (t:=t) (insert e (selectedFaces s)) ≤
      (J {e}).comap (specialize s).toRingHom := by
    apply Ideal.span_le.mpr
    rintro _ ⟨⟨j,b⟩,hj,rfl⟩
    change specialize s (affineFaceEquation (j,b)) ∈ J {e}
    rcases hj with hj|hj
    · rcases e with ⟨d,v⟩
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj hj
      have hh : specialize (K:=K) (t:=t) s (affineFaceEquation (j,b)) = affineFaceEquation (j,b) := by
        cases b <;> simp [specialize, restrictPolynomial, affineFaceEquation, faceVariables, he]
      rw [hh]
      exact Ideal.subset_span ⟨_,Set.mem_singleton _,rfl⟩
    · change s j = some b at hj
      cases b <;> simp [specialize, restrictPolynomial, affineFaceEquation, faceVariables, hj]
  exact hin h

/-- A scalar on a localized face can be lifted without losing simultaneous
vanishing on any collection of transverse facets. The hypotheses say exactly
that its further restrictions to the corresponding intersections are zero. -/
theorem lift_scalar (s : Fin c → Option Bool) (D : Finset (Fin c × Bool))
    (htrans : ∀ e ∈ D, s e.1 = none) (x : OpenRing B)
    (hx : ∀ e ∈ D, x ∈ faceIdeal B (insert e (selectedFaces s))) :
    ∃ y : OpenRing B, y - x ∈ faceIdeal B (selectedFaces s) ∧ ∀ e ∈ D, y ∈ faceIdeal B {e} := by
  let M := Submonoid.powers (polarPolynomial B)
  let L : Fin c × Bool → Ideal (P K t c) := fun e => J (insert e (selectedFaces s))
  have hmap : (D.inf L).map (algebraMap _ (OpenRing B)) =
      D.inf (fun e => faceIdeal B (insert e (selectedFaces s))) := by
    rw [← IsLocalization.mapFrameHom_apply M, map_finset_inf]
    congr 1
    funext e
    exact map_J B _
  have hm : x ∈ (D.inf L).map (algebraMap _ (OpenRing B)) := by
    rw [hmap, Finset.inf_eq_iInf]
    simpa using hx
  obtain ⟨⟨n,m⟩,hn⟩ := (IsLocalization.mem_map_algebraMap_iff M (OpenRing B)).mp hm
  let y := IsLocalization.mk' (OpenRing B) (specialize s n.val) m
  refine ⟨y, ?_, ?_⟩
  · rw [← map_J B, ← Ideal.unit_mul_mem_iff_mem _ (IsLocalization.map_units (OpenRing B) m),
      mul_comm, sub_mul, IsLocalization.mk'_spec, hn, ← map_sub]
    exact Ideal.mem_map_of_mem _ (specialize_mod s n.val)
  · intro e he
    rw [← map_J B, IsLocalization.mk'_mem_iff]
    have he' : n.val ∈ L e := (show D.inf L ≤ L e from Finset.inf_le he) n.property
    exact Ideal.mem_map_of_mem _ (specialize_mem s e (htrans e he) he')

/-- A tangential form on a face extends to an ambient form with all specified
transverse facet vanishings preserved, in every exterior degree. -/
theorem lift_form (s : Fin c → Option Bool) (D : Finset (Fin c × Bool))
    (htrans : ∀ e ∈ D, s e.1 = none) (k : ℕ) (a : Form B (selectedFaces s) k)
    (ha : ∀ e ∈ D, restrict B (Set.subset_insert e (selectedFaces s)) k a = 0) :
    ∃ v : CoordinateForm (t+c) k (OpenRing B),
      pullback B (selectedFaces s) k v = a ∧ ∀ e ∈ D, pullback B {e} k v = 0 := by
  classical
  obtain ⟨u,rfl⟩ := pullback_surjective B (selectedFaces s) k a
  let Tang (E : Set (Fin c × Bool)) (w : Fin k ↪o Fin (t+c)) := ∀ i, Tangent E (w i)
  let facets (w : Fin k ↪o Fin (t+c)) := D.filter fun e => Tang {e} w
  have hcoeff (w : Fin k ↪o Fin (t+c)) (hw : Tang (selectedFaces s) w) :
      ∃ y : OpenRing B, y - u w ∈ faceIdeal B (selectedFaces s) ∧
        ∀ e ∈ facets w, y ∈ faceIdeal B {e} := by
    apply lift_scalar B s (facets w) (fun e he => htrans e (Finset.mem_filter.mp he).1)
    intro e he
    obtain ⟨heD,hwe⟩ := Finset.mem_filter.mp he
    have hw' : Tang (insert e (selectedFaces s)) w := by
      intro i j hj
      rcases hj with rfl|hj
      · exact hwe i _ (Set.mem_singleton _)
      · exact hw i _ hj
    have hy := congrFun (ha e heD) (⟨w,hw'⟩ : TangentWedge (insert e (selectedFaces s)) k)
    exact Ideal.Quotient.eq_zero_iff_mem.mp hy
  choose y hy using hcoeff
  refine ⟨fun w => if h : Tang (selectedFaces s) w then y w h else 0, ?_, ?_⟩
  · funext w
    apply Ideal.Quotient.eq.mpr
    change (if h : Tang (selectedFaces s) w.val then y w.val h else 0) - u w.val ∈ _
    rw [dif_pos w.2]
    exact (hy w.val w.2).1
  · intro e he
    funext w
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    change (if h : Tang (selectedFaces s) w.val then y w.val h else 0) ∈ faceIdeal B {e}
    split_ifs with hw
    · exact (hy w.val hw).2 e (Finset.mem_filter.mpr ⟨he,w.2⟩)
    · exact (faceIdeal B {e}).zero_mem

private def weight (s : Fin c → Option Bool) : OpenRing B :=
  ∏ j, match s j with
    | none => 1
    | some b => 1 - faceEquation B (j,b)

private theorem weight_on_face (s : Fin c → Option Bool) :
    Ideal.Quotient.mk (faceIdeal B (selectedFaces s)) (weight B s) = 1 := by
  unfold weight
  rw [map_prod]
  apply Finset.prod_eq_one
  intro j _
  cases h : s j with
  | none => exact map_one _
  | some b =>
    have hz : Ideal.Quotient.mk (faceIdeal B (selectedFaces s)) (faceEquation B (j,b)) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨_,h,rfl⟩)
    simp [hz]

private theorem weight_on_opposite (s : Fin c → Option Bool) (e : Fin c × Bool)
    (hfixed : s e.1 ≠ none) (hopp : e ∉ selectedFaces s) :
    Ideal.Quotient.mk (faceIdeal B {e}) (weight B s) = 0 := by
  obtain ⟨j,b⟩ := e
  have heq : s j = some (!b) := by
    change s j ≠ some b at hopp
    change s j ≠ none at hfixed
    cases h : s j with
    | none => exact (hfixed h).elim
    | some v => cases b <;> cases v <;> simp_all
  unfold weight
  rw [map_prod]
  apply Finset.prod_eq_zero (Finset.mem_univ j)
  rw [heq]
  have hz : Ideal.Quotient.mk (faceIdeal B {(j,b)}) (faceEquation B (j,b)) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨_,Set.mem_singleton _,rfl⟩)
  cases b <;> simpa [faceEquation] using hz

/-- Boundary conditions on opposite facets can be preserved as well. The
interpolation weight equals one on the given face and zero on every face
conflicting with it. -/
theorem lift_form_disjoint (s : Fin c → Option Bool) (D : Finset (Fin c × Bool))
    (hdis : ∀ e ∈ D, e ∉ selectedFaces s) (k : ℕ) (a : Form B (selectedFaces s) k)
    (ha : ∀ e ∈ D, restrict B (Set.subset_insert e (selectedFaces s)) k a = 0) :
    ∃ v : CoordinateForm (t+c) k (OpenRing B),
      pullback B (selectedFaces s) k v = a ∧ ∀ e ∈ D, pullback B {e} k v = 0 := by
  classical
  let D' := D.filter fun e => s e.1 = none
  obtain ⟨u,hu,hD⟩ := lift_form B s D' (fun _ h => (Finset.mem_filter.mp h).2) k a
    (fun e h => ha e (Finset.mem_filter.mp h).1)
  refine ⟨fun w => weight B s * u w, ?_, ?_⟩
  · rw [← hu]
    funext w
    change Ideal.Quotient.mk _ (weight B s * u w.1) = Ideal.Quotient.mk _ (u w.1)
    rw [map_mul, weight_on_face, one_mul]
  · intro e he
    funext w
    change Ideal.Quotient.mk _ (weight B s * u w.1) = 0
    rw [map_mul]
    by_cases hf : s e.1 = none
    · have h := congrFun (hD e (Finset.mem_filter.mpr ⟨he,hf⟩)) w
      change Ideal.Quotient.mk _ (u w.1) = 0 at h
      rw [h,mul_zero]
    · rw [weight_on_opposite B s e hf (hdis e he), zero_mul]

/-- The same lifting assertion for any stratum indexed by a set of facets,
also including the empty scheme from conflicting endpoint equations. -/
theorem lift_form_set (E : Set (Fin c × Bool)) (D : Finset (Fin c × Bool))
    (hdis : ∀ e ∈ D, e ∉ E) (k : ℕ) (a : Form B E k)
    (ha : ∀ e ∈ D, restrict B (Set.subset_insert e E) k a = 0) :
    ∃ v : CoordinateForm (t+c) k (OpenRing B),
      pullback B E k v = a ∧ ∀ e ∈ D, pullback B {e} k v = 0 := by
  classical
  by_cases h : ∃ j, (j,false) ∈ E ∧ (j,true) ∈ E
  · obtain ⟨j,h₀,h₁⟩ := h
    have := subsingleton_face_conflict B h₀ h₁
    exact ⟨0,Subsingleton.elim _ _,fun _ _ => map_zero _⟩
  let s (j : Fin c) := if (j,true) ∈ E then some true else if (j,false) ∈ E then some false else none
  have hs : selectedFaces s = E := by
    ext ⟨j,b⟩
    have hj : ¬ ((j,false) ∈ E ∧ (j,true) ∈ E) := fun hh => h ⟨j,hh⟩
    change s j = some b ↔ _
    cases b <;> by_cases ht : (j,true) ∈ E <;> by_cases hf : (j,false) ∈ E <;>
      simp [s,ht,hf]
    exact hj ⟨hf,ht⟩
  revert a
  rw [← hs]
  exact lift_form_disjoint B s D (by simpa only [hs] using hdis) k

end
end BinomialPowerSums.FaceStratumExtension
