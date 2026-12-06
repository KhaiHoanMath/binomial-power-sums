import BinomialPowerSums.CrossingBasisSymbol

/-! # The coordinates of the geometric residue symbol

The residue of a marked basis symbol is supported on its own
intersection, where its basis coordinate, with the induced orientation,
is one. This calculation supplies the normalization on an adapted chart. -/
namespace BinomialPowerSums.CartierCrossing
noncomputable section
open KaehlerDifferential ProductLogResidue.SplitLaurent RelativeTopDeRham LogBoundary CrossingResidue
open scoped Classical ExteriorAlgebra
universe v
variable {K A S J : Type v} [Field K] [CommRing A] [CommRing S] [Algebra K A] [Algebra K S]
  [Algebra A S] [IsScalarTower K A S] {d : ℕ}

private def singleLift {n h : ℕ} (s : Fin n ↪o Fin d) (T : SlotFamily n h) (a:A) (l : Fin n ↪o Fin d) :
    SlotFamily n h → A := if l=s then Pi.single T a else 0

private theorem insert_single_coeff {n h:ℕ} (f : Fin n→A) (T : SlotFamily n h) (a : A) :
    insertSum f Finset.univ h (Pi.single T a) = monomial f Finset.univ T.1*a := by
  change (∑ U : SlotFamily n h, monomial f Finset.univ U.1*(Pi.single (M:=fun _ : SlotFamily n h => A) T a) U) = _
  rw [Finset.sum_eq_single T]
  · simp
  · intro U _ hu
    simp [Pi.single_eq_of_ne hu]
  · simp

private theorem basisCoordinate {n : ℕ} (F : Module.Basis (Fin d) S Ω[S⁄K]) (s l : Fin n ↪o Fin d) :
    formCoordinates F n (exteriorPower.ιMulti S n (fun i => F (s i))) l = if s=l then 1 else 0 := by
  let C := (F.exteriorPower n).reindex Set.powersetCard.ofFinEmbEquiv.symm
  have h : C s = exteriorPower.ιMulti S n (fun i => F (s i)) := by
    simp only [C,Module.Basis.reindex_apply,Equiv.symm_symm,exteriorPower.basis_apply,
      exteriorPower.ιMulti_family,Equiv.symm_apply_apply,Function.comp_def]
  rw [← h]
  exact C.equivFun_self _ _

variable (p : A) [IsLocalization.Away p S] (normal : J ↪ Fin d)
variable (b : Module.Basis (Fin d) A Ω[A⁄K]) (r : J→A) (u : J→Sˣ)
variable (hr : ∀ i,algebraMap A S (r i)=(u i:S)) (hdt : ∀j,b (normal j)=D K A (r j))
local notation "B" => logBasis p normal b u
local notation "t" => chartFactor normal r

variable {w q:ℕ} (σ : Fin (w+1)→J) (s : Fin (w+1+q) ↪o Fin d) (T : SlotFamily (w+1+q) (w+1))
variable (hσ : ∀i,normal (σ i)=s (normalFirst T.1 T.2.2 (Fin.castAdd q i)))

include hr hdt hσ in
private theorem symbol_coordinates (l : Fin (w+1+q) ↪o Fin d) :
    formCoordinates B (w+1+q) (orderedBasisSymbol b u σ s T) l =
      algebraMap A S (insertSum (fun j => t (l j)) Finset.univ (w+1)
        (singleLift s T (Equiv.Perm.sign (normalFirst T.1 T.2.2) • (1:A)) l)) := by
  rw [orderedBasisSymbol_eq p normal b r u hr hdt σ s T hσ]
  have hc (a : A) : formCoordinates B (w+1+q) (a • exteriorPower.ιMulti S (w+1+q) (fun i => B (s i))) l =
      algebraMap A S a * (if s=l then 1 else 0) := by
    rw [← IsScalarTower.algebraMap_smul S a,map_smul,Pi.smul_apply,basisCoordinate,smul_eq_mul]
  by_cases h : l=s
  · subst l
    rcases Int.units_eq_one_or (Equiv.Perm.sign (normalFirst T.1 T.2.2)) with he | he <;>
      simp [he,Units.smul_def,singleLift,insert_single_coeff,hc]
  · rcases Int.units_eq_one_or (Equiv.Perm.sign (normalFirst T.1 T.2.2)) with he | he <;>
      simp [he,Units.smul_def,singleLift,h,Ne.symm h,hc]

include p hr hdt hσ in
theorem orderedBasisSymbol_mem : orderedBasisSymbol b u σ s T ∈ weight (K:=K) (A:=A) u (w+1+q) (w+1) := by
  rw [weight_eq_coefficient_ideals p normal b r u hr hdt]
  intro l
  refine ⟨_,insert_mem (fun j => t (l j)) _ _ _,?_⟩
  exact (symbol_coordinates p normal b r u hr hdt σ s T hσ l).symm

/-- On every actual quotient-ring face and tangent wedge, the residue of the
normal-first logarithmic symbol is the corresponding Kronecker coordinate.
In particular its coefficient on its own face wedge is exactly one. -/
theorem gradedFaceForms_symbol_coordinate (hinj : Function.Injective (algebraMap A S))
    (ht : ∀ l : Fin (w+1+q) ↪o Fin d,transverse (fun j => t (l j)) Finset.univ (w+1))
    (m : MarkedWedge d (w+1) q) (g : FaceWedge d (w+1) q) (hg : g.1.1⊆components normal)
    (hp : markedWedgeEquiv d (w+1) q m=faceWedgeEquiv d (w+1) q g) :
    let x : weight (K:=K) (A:=A) u (w+1+q) (w+1) := ⟨orderedBasisSymbol b u σ s T,
      orderedBasisSymbol_mem p normal b r u hr hdt σ s T hσ⟩
    (faceExteriorCoframe t g.1.1 b (fun i hi => factor_normal normal b r hdt i (hg hi)) q).equivFun
      (gradedFaceForms p normal b r u hr hdt hinj w q ht (Submodule.Quotient.mk x) ⟨g.1,hg⟩) g.2 =
      if m=⟨s,⟨T.1,T.2.2⟩⟩ then 1 else 0 := by
  dsimp only
  rw [gradedFaceForms_class normal b r p u hr hdt hinj ht _
    (singleLift s T (Equiv.Perm.sign (normalFirst T.1 T.2.2) • (1:A)))
    (symbol_coordinates p normal b r u hr hdt σ s T hσ) m g hg hp]
  rcases m with ⟨l,⟨U,hU⟩⟩
  by_cases h : l=s
  · subst l
    by_cases h' : U=T.1
    · subst U
      rcases Int.units_eq_one_or (Equiv.Perm.sign (normalFirst T.1 T.2.2)) with he | he <;>
        simp [singleLift,he,Units.smul_def]
    · have hneq : (⟨U,Finset.subset_univ _,hU⟩ : SlotFamily (w+1+q) (w+1)) ≠ T :=
        fun he => h' (congrArg Subtype.val he)
      simp [singleLift,Pi.single_eq_of_ne hneq,h']
  · simp [singleLift,h]


end
end BinomialPowerSums.CartierCrossing
