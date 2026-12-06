import BinomialPowerSums.CartierCrossingResidueRepresentatives
import BinomialPowerSums.CrossingFaceDifferentialCoordinates
import BinomialPowerSums.CrossingResidueDeletedFace

/-! # Compatibility of the crossing residue with the relative de Rham differential

The comparison is computed on the same genuine Kähler forms on both
sides. On the p-fold intersection the de Rham differential acquires
the sign of the degree shift by p. -/
namespace BinomialPowerSums.CartierCrossing
noncomputable section
open KaehlerDifferential ProductLogResidue.SplitLaurent RelativeTopDeRham LogBoundary CrossingResidue
open scoped ExteriorAlgebra Classical
universe v
variable {K A S J : Type v} [Field K] [CommRing A] [CommRing S] [Algebra K A] [Algebra K S]
  [Algebra A S] [IsScalarTower K A S] {d : ℕ}
variable (p : A) [IsLocalization.Away p S] (normal : J ↪ Fin d)
variable (b : Module.Basis (Fin d) A Ω[A⁄K]) (r : J→A) (u : J→Sˣ)
variable (hr : ∀ i,algebraMap A S (r i)=(u i:S)) (hdt : ∀j,b (normal j)=D K A (r j))
local notation "B" => logBasis p normal b u
local notation "t" => chartFactor normal r

/-- The chain identity on every marked basis wedge for arbitrary lifts
of the residue coefficients. All derivatives on the right are those of
the scheme-theoretic face. -/
theorem gradedFaceForms_d_on_wedge (hinj : Function.Injective (algebraMap A S)) {w q:ℕ}
    (ht : ∀ s : Fin (w+1+q) ↪o Fin d, transverse (fun j => t (s j)) Finset.univ (w+1))
    (ht' : ∀ s : Fin (w+1+(q+1)) ↪o Fin d, transverse (fun j => t (s j)) Finset.univ (w+1))
    (x : weight (K:=K) (A:=A) u (w+1+q) (w+1))
    (y : weight (K:=K) (A:=A) u (w+1+(q+1)) (w+1)) (hy : y.1=frameExteriorD B (w+1+q) x.1)
    (c : (s : Fin (w+1+q) ↪o Fin d) → SlotFamily (w+1+q) (w+1) → A)
    (hc : ∀s,formCoordinates B (w+1+q) x.1 s=algebraMap A S (insertSum (fun j => t (s j)) Finset.univ (w+1) (c s)))
    (s : Fin (w+1+(q+1)) ↪o Fin d) (T : SlotFamily (w+1+(q+1)) (w+1))
    (hN : T.1.map s.toEmbedding ⊆ components normal) :
    let M := T.1.map s.toEmbedding
    let G : ActiveFace (components normal) (w+1) := ⟨⟨M,(Finset.card_map _).trans T.2.2⟩,hN⟩
    let hM := fun i (hi:i∈M) => factor_normal normal b r hdt i (hN hi)
    let v := survivorWedge s T.1 T.2.2
    let Θ := (faceExteriorCoframe t M b hM (q+1)).equivFun
    Θ (gradedFaceForms p normal b r u hr hdt hinj w (q+1) ht' (Submodule.Quotient.mk y) G) v =
      (-1:ℤ)^(w+1) • Θ (frameExteriorD (orderedFaceCoframe t M b hM) q
        (gradedFaceForms p normal b r u hr hdt hinj w q ht (Submodule.Quotient.mk x) G)) v := by
  let M := T.1.map s.toEmbedding
  let G : ActiveFace (components normal) (w+1) := ⟨⟨M,(Finset.card_map _).trans T.2.2⟩,hN⟩
  let hM := fun i (hi:i∈M) => factor_normal normal b r hdt i (hN hi)
  let v := survivorWedge s T.1 T.2.2
  let z := gradedFaceForms p normal b r u hr hdt hinj w q ht (Submodule.Quotient.mk x) G
  let z' := gradedFaceForms p normal b r u hr hdt hinj w (q+1) ht' (Submodule.Quotient.mk y) G
  let π := Ideal.Quotient.mk (faceIdeal t M)
  let η := orderedFaceCoframe t M b hM
  let Θ := (faceExteriorCoframe t M b hM (q+1)).equivFun
  have hcy (s' : Fin (w+1+(q+1)) ↪o Fin d) : formCoordinates B (w+1+(q+1)) y.1 s' =
      algebraMap A S (insertSum (fun j => t (s' j)) Finset.univ (w+1) (residueCoefficientD b c s')) := by
    rw [hy]
    exact formCoordinates_exteriorD_residue p normal b r u hr hdt c x.1 hc s'
  have hbig : Θ z' v=Equiv.Perm.sign (normalFirst T.1 T.2.2) • π (residueCoefficientD b c s T) :=
    gradedFaceForms_class normal b r p u hr hdt hinj ht' y _ hcy ⟨s,⟨T.1,T.2.2⟩⟩ ⟨G.1,v⟩ hN
      (marked_as_face s T.1 T.2.2)
  have hsmall (ℓ : Fin (q+1)) :
      let k := unmarkedEquiv T.1 T.2.2 ℓ
      let U := omitMarked k.1 T k.2
      (faceExteriorCoframe t M b hM q).equivFun z (ℓ.succAboveOrderEmb.trans v) =
        Equiv.Perm.sign (normalFirst U.1 U.2.2) • π (c (omitDirection s k.1) U) :=
    gradedFaceForms_class normal b r p u hr hdt hinj ht x c hc
      ⟨omitDirection s (unmarkedEquiv T.1 T.2.2 ℓ).1,
        ⟨(omitMarked (unmarkedEquiv T.1 T.2.2 ℓ).1 T (unmarkedEquiv T.1 T.2.2 ℓ).2).1,(omitMarked (unmarkedEquiv T.1 T.2.2 ℓ).1 T (unmarkedEquiv T.1 T.2.2 ℓ).2).2.2⟩⟩
      ⟨G.1,ℓ.succAboveOrderEmb.trans v⟩ hN (marked_omit_as_face s T ℓ)
  change Θ z' v = (-1:ℤ)^(w+1) • Θ (frameExteriorD η q z) v
  have hd := faceExteriorD_coordinates t M b hM z v
  rw [hbig,hd]
  have hπ (ε:ℤˣ) (a:A) : π (ε • a)=ε • π a := by simp [Units.smul_def]
  rw [← hπ,signed_residueCoefficientD b c s T,map_zsmul,map_sum]
  apply congrArg (((-1:ℤ)^(w+1)) • ·)
  apply Finset.sum_congr rfl
  intro ℓ _
  let k := unmarkedEquiv T.1 T.2.2 ℓ
  let U := omitMarked k.1 T k.2
  let a := Equiv.Perm.sign (normalFirst U.1 U.2.2) • c (omitDirection s k.1) U
  rw [map_zsmul]
  apply congrArg (((-1:ℤ)^ℓ.val) • ·)
  rw [hsmall ℓ,← hπ]
  change π (frameDerivative b (s k.1) a) = frameDerivative η ((survivorOrder M).symm (v ℓ)) (algebraMap A (FaceRing t M) a)
  rw [faceDerivative_mk]
  simp only [OrderIso.apply_symm_apply] <;> rfl

end
end BinomialPowerSums.CartierCrossing
