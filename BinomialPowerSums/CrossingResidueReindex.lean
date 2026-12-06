import BinomialPowerSums.CrossingResidueOrientation
import BinomialPowerSums.CrossingStratumCoframe

/-! # Graded coefficients as Kähler forms on the intersections

Grouping the marked exterior wedges by their ambient boundary
components leaves precisely the ordered cotangent directions on the
intersection. A tangential slot was given the unit equation; the face
algebra for any choice containing such a slot is the zero ring. -/

namespace BinomialPowerSums.CrossingResidue
noncomputable section
open KaehlerDifferential
open scoped ExteriorAlgebra Classical
universe u
variable {K A : Type u} [Field K] [CommRing A] [Algebra K A] {d : ℕ}

private theorem faceIdeal_map (t : Fin d → A) {n : ℕ} (s : Fin n ↪o Fin d) (T : Finset (Fin n)) :
    faceIdeal (fun i => t (s i)) T = faceIdeal t (T.map s.toEmbedding) := by
  unfold faceIdeal
  congr 1
  ext a
  constructor
  · rintro ⟨i,hi,rfl⟩
    exact ⟨s i,Finset.mem_map.mpr ⟨i,hi,rfl⟩,rfl⟩
  · rintro ⟨j,hj,rfl⟩
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hj
    exact ⟨i,hi,rfl⟩

private abbrev rawFace {n : ℕ} (t : Fin d→A) (s : Fin n ↪o Fin d) (T : Finset (Fin n)) :=
  (Ideal.quotientEquivAlgOfEq A (faceIdeal_map t s T)).toLinearEquiv

private def orientedFace {w q : ℕ} (t : Fin d→A) (s : Fin (w+q) ↪o Fin d)
    (T : Finset (Fin (w+q))) (hT : T.card=w) :=
  (rawFace t s T).trans (signEquiv A _ (Equiv.Perm.sign (normalFirst T hT)))

private def markedFace (t : Fin d→A) (w q : ℕ) :
    ((s : Fin (w+q) ↪o Fin d) → (T : Stratum (Finset.univ : Finset (Fin (w+q))) w) →
      A ⧸ faceIdeal (fun j => t (s j)) T.1) ≃ₗ[A]
    ((p : MarkedWedge d w q) → A ⧸ faceIdeal t (markedWedgeEquiv d w q p).1.1) where
  toFun c p := orientedFace t p.1 p.2.1 p.2.2 (c p.1 ⟨p.2.1,Finset.subset_univ _,p.2.2⟩)
  invFun c s T := (orientedFace t s T.1 T.2.2).symm (c ⟨s,⟨T.1,T.2.2⟩⟩)
  left_inv c := by funext s T; exact (orientedFace t s T.1 T.2.2).symm_apply_apply _
  right_inv c := by funext p; exact (orientedFace t p.1 p.2.1 p.2.2).apply_symm_apply _
  map_add' c a := by funext p; exact (orientedFace t p.1 p.2.1 p.2.2).map_add _ _
  map_smul' c a := by funext p; exact (orientedFace t p.1 p.2.1 p.2.2).map_smul _ _

private def regroup (t : Fin d→A) (w q : ℕ) :
    ((s : Fin (w+q) ↪o Fin d) → (T : Stratum (Finset.univ : Finset (Fin (w+q))) w) →
      A ⧸ faceIdeal (fun j => t (s j)) T.1) ≃ₗ[A]
    ((T : {F : Finset (Fin d) // F.card=w}) → (Fin q ↪o Survivor T.1) → FaceRing t T.1) :=
  let F := fun p : ResiduePair d w q => A ⧸ faceIdeal t p.1.1
  (markedFace t w q).trans <| (LinearEquiv.piCongrLeft A F (markedWedgeEquiv d w q)).trans <|
    (LinearEquiv.piCongrLeft A F (faceWedgeEquiv d w q)).symm.trans <|
      LinearEquiv.piCurry A (fun (T : {F : Finset (Fin d) // F.card=w}) (_ : Fin q ↪o Survivor T.1) => FaceRing t T.1)

private def dropZero {R ι : Type*} [CommRing R] (M : ι → Type*) [∀i,AddCommGroup (M i)] [∀i,Module R (M i)]
    (P : ι→Prop) (ht : ∀i, ¬P i → Subsingleton (M i)) :
    ((i:ι) → M i) ≃ₗ[R] ((i : Subtype P) → M i.1) where
  toFun a i := a i.1
  invFun c i := if h : P i then c ⟨i,h⟩ else 0
  left_inv a := by
    funext i
    by_cases h : P i
    · change (if _ : P i then a i else 0)=a i
      exact dif_pos h
    · exact (ht i h).elim _ _
  right_inv a := by funext p; exact dif_pos p.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The codimension-w component sets actually contained in the boundary. -/
abbrev ActiveFace (N : Finset (Fin d)) (w : ℕ) :=
  {T : {F : Finset (Fin d) // F.card=w} // T.1⊆N}

/-- The full graded coefficient family, grouped as exterior Kähler
forms on the scheme-theoretic intersections in an ambient coframe. -/
def groupFaceForms (t : Fin d→A) (N : Finset (Fin d)) (b : Module.Basis (Fin d) A Ω[A⁄K])
    (ht : ∀ i∉N, t i=1) (hb : ∀ i∈N, b i=D K A (t i)) (w q : ℕ) :
    ((s : Fin (w+q) ↪o Fin d) → (T : Stratum (Finset.univ : Finset (Fin (w+q))) w) →
      A ⧸ faceIdeal (fun j => t (s j)) T.1) ≃ₗ[A]
    ((T : ActiveFace N w) → ⋀[FaceRing t T.1.1]^q Ω[FaceRing t T.1.1⁄K]) := by
  let M (T : {F : Finset (Fin d) // F.card=w}) := (Fin q ↪o Survivor T.1) → FaceRing t T.1
  have hz (T : {F : Finset (Fin d) // F.card=w}) (h : ¬T.1⊆N) : Subsingleton (M T) := by
    obtain ⟨i,hi,hn⟩ := Finset.not_subset.mp h
    have hI : faceIdeal t T.1=⊤ := (Ideal.eq_top_iff_one _).mpr (ht i hn ▸ Ideal.subset_span ⟨i,hi,rfl⟩)
    have : Subsingleton (FaceRing t T.1) := Ideal.Quotient.subsingleton_iff.mpr hI
    exact inferInstance
  exact (regroup t w q).trans <| (dropZero M (fun T => T.1⊆N) hz).trans <|
    LinearEquiv.piCongrRight fun T => ((faceExteriorCoframe t T.1.1 b (fun i hi => hb i (T.2 hi)) q).equivFun.restrictScalars A).symm

private theorem markedFace_class (t : Fin d→A) (w q : ℕ)
    (c : (s : Fin (w+q) ↪o Fin d) → Stratum (Finset.univ : Finset (Fin (w+q))) w → A)
    (p : MarkedWedge d w q) :
    markedFace t w q (fun s T => Ideal.Quotient.mk (faceIdeal (fun j => t (s j)) T.1) (c s T)) p =
      Equiv.Perm.sign (normalFirst p.2.1 p.2.2) •
        Ideal.Quotient.mk (faceIdeal t (markedWedgeEquiv d w q p).1.1)
          (c p.1 ⟨p.2.1,Finset.subset_univ _,p.2.2⟩) := by
  change (Equiv.Perm.sign (normalFirst p.2.1 p.2.2)) • ((Ideal.quotientEquivAlgOfEq A (faceIdeal_map t p.1 p.2.1)) (Ideal.Quotient.mk _ _)) = _
  rw [Ideal.quotientEquivAlgOfEq_mk]
  rfl

/-- The residue coordinates of a lifted form, evaluated on an actual
ordered cotangent wedge of its face. The permutation moves the marked
logarithmic factors to the front and supplies the geometric sign. -/
theorem groupFaceForms_class (t : Fin d→A) (N : Finset (Fin d)) (b : Module.Basis (Fin d) A Ω[A⁄K])
    (ht : ∀ i∉N, t i=1) (hb : ∀ i∈N, b i=D K A (t i)) (w q : ℕ)
    (c : (s : Fin (w+q) ↪o Fin d) → Stratum (Finset.univ : Finset (Fin (w+q))) w → A)
    (p : MarkedWedge d w q) (g : FaceWedge d w q) (hg : g.1.1⊆N)
    (hp : markedWedgeEquiv d w q p = faceWedgeEquiv d w q g) :
    (faceExteriorCoframe t g.1.1 b (fun i hi => hb i (hg hi)) q).equivFun
      (groupFaceForms t N b ht hb w q (fun s T => Ideal.Quotient.mk _ (c s T)) ⟨g.1,hg⟩) g.2 =
      Equiv.Perm.sign (normalFirst p.2.1 p.2.2) • Ideal.Quotient.mk (faceIdeal t g.1.1)
        (c p.1 ⟨p.2.1,Finset.subset_univ _,p.2.2⟩) := by
  let V (a : ResiduePair d w q) := A ⧸ faceIdeal t a.1.1
  let e := markedWedgeEquiv d w q
  let f := faceWedgeEquiv d w q
  let m := markedFace t w q (fun s T => Ideal.Quotient.mk _ (c s T))
  let h := (LinearEquiv.piCongrLeft A V e) m
  have point : h (e p)=Equiv.Perm.sign (normalFirst p.2.1 p.2.2) •
      Ideal.Quotient.mk (faceIdeal t (e p).1.1) (c p.1 ⟨p.2.1,Finset.subset_univ _,p.2.2⟩) :=
    (Equiv.piCongrLeft_apply_apply V e m p).trans (markedFace_class t w q c p)
  have h' : e p=f g := hp
  rw [h'] at point
  let B := (faceExteriorCoframe t g.1.1 b (fun i hi => hb i (hg hi)) q).equivFun
  let z (l : Fin q ↪o Survivor g.1.1) : FaceRing t g.1.1 := ((LinearEquiv.piCongrLeft A V f).symm h) ⟨g.1,l⟩
  change B (B.symm z) g.2 = _
  exact (congrFun (B.apply_symm_apply z) g.2).trans ((Equiv.piCongrLeft_symm_apply V f h g).trans point)

end
end BinomialPowerSums.CrossingResidue
