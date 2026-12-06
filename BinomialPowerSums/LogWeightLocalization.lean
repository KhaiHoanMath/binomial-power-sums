import BinomialPowerSums.AffineExteriorLocalization
import BinomialPowerSums.LogBoundaryPullback
import Mathlib.Algebra.Module.LocalizedModule.Submodule

/-! # Localization of all logarithmic pole weights

On localizing the ambient ring, each regular or logarithmic one-form is a
fraction of such a one-form before localization. A wedge has finitely
many slots, so the product of their denominators clears all the slots
without changing the number of logarithmic factors.
-/
namespace BinomialPowerSums.LogBoundary
noncomputable section
open KaehlerDifferential ProductLogResidue.SplitLaurent UniversalExterior
universe u
variable {K A B S T I : Type u} [Field K] [CommRing A] [CommRing B] [CommRing S] [CommRing T]
  [Algebra K S] [Algebra K T] [Algebra S T] [IsScalarTower K S T]
  [Algebra A B] [Algebra A S] [Algebra A T] [Algebra B T] [IsScalarTower A B T] [IsScalarTower A S T]
  [Algebra K A] [Algebra K B] [IsScalarTower K A S] [IsScalarTower K B T]
variable (L : Submonoid A) [IsLocalization L B] [IsLocalization (Algebra.algebraMapSubmonoid S L) T]
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
private abbrev φ := (KaehlerDifferential.map K K S T).restrictScalars A
private abbrev ψ (n : ℕ) := (exteriorPullback K S T n).restrictScalars A
private abbrev pulled (v : I → Sˣ) := fun i ↦ Units.map (algebraMap S T).toMonoidHom (v i)
private instance locOne : IsLocalizedModule L (φ (K := K) (A := A) (S := S) (T := T)) :=
  IsLocalizedModule.restrictScalars L (KaehlerDifferential.map K K S T)
private instance locForm (n : ℕ) : IsLocalizedModule L (ψ (K := K) (A := A) (S := S) (T := T) n) := by
  have := isLocalizedModule_exteriorPullback (K := K) (B := T) (Algebra.algebraMapSubmonoid S L) n
  exact IsLocalizedModule.restrictScalars L (exteriorPullback K S T n)

theorem localized_regularOne :
    (regularOne (A := A) (K := K) (S := S)).localized' B L (φ (T := T)) =
      regularOne (K := K) (A := B) (S := T) := by
  rw [Submodule.localized'_eq_span]
  let N := Submodule.span B ((φ (K := K) (A := A) (S := S) (T := T)) '' (regularOne (A := A) (K := K) (S := S) : Set _))
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨a,ha,rfl⟩
    exact pullback_regularOne (K := K) (A := A) (B := B) (S := S) (T := T) ha
  · apply Submodule.span_le.mpr
    rintro _ ⟨b,rfl⟩
    have hg (a : A) : D K T (algebraMap A T a) ∈ N := by
      apply Submodule.subset_span
      refine ⟨D K S (algebraMap A S a),Submodule.subset_span ⟨a,rfl⟩,?_⟩
      exact (map_D K K S T _).trans (congrArg (D K T) (IsScalarTower.algebraMap_apply A S T a).symm)
    obtain ⟨⟨a,s⟩,he⟩ := IsLocalization.surj L b
    have hc := congrArg (fun z : B ↦ D K T (algebraMap B T z)) he
    change D K T (algebraMap B T (b * algebraMap A B (s : A))) = D K T (algebraMap B T (algebraMap A B a)) at hc
    rw [map_mul, Derivation.leibniz, ← IsScalarTower.algebraMap_apply A B T,
      ← IsScalarTower.algebraMap_apply A B T] at hc
    have ht : algebraMap B T b • D K T (algebraMap A T s) ∈ N := by
      rw [algebraMap_smul]
      exact N.smul_mem b (hg s)
    have h := N.sub_mem (hg a) ht
    rw [← hc, add_sub_cancel_left] at h
    apply (N.smul_mem_iff_of_isUnit (IsLocalization.map_units B s)).mp
    simpa only [IsScalarTower.algebraMap_apply A B T (s : A),algebraMap_smul] using h

theorem localized_logOne (v : I → Sˣ) :
    (logOne (A := A) (K := K) v).localized' B L (φ (T := T)) =
      logOne (K := K) (A := B) (pulled (T := T) v) := by
  have hsup (P Q : Submodule A Ω[S⁄K]) : (P ⊔ Q).localized' B L (φ (T := T)) =
      P.localized' B L (φ (T := T)) ⊔ Q.localized' B L (φ (T := T)) :=
    map_sup (Submodule.localized'FrameHom B L (φ (T := T))) P Q
  rw [logOne, hsup, localized_regularOne, Submodule.localized'_span, logOne]
  congr 2
  ext x
  constructor
  · rintro ⟨_,⟨i,rfl⟩,rfl⟩
    exact ⟨i,(map_dlog (T := T) (v i)).symm⟩
  · rintro ⟨i,rfl⟩
    exact ⟨_,⟨i,rfl⟩,map_dlog (T := T) (v i)⟩

/-- Every logarithmic weight, in every exterior degree, commutes with
localization as a submodule of the actual punctured exterior forms. -/
theorem localized_weight (v : I → Sˣ) (n w : ℕ) :
    (weight (A := A) (K := K) v n w).localized' B L (ψ (T := T) n) =
      weight (A := B) (K := K) (pulled (T := T) v) n w := by
  let N := (weight (A := A) (K := K) v n w).localized' B L (ψ (T := T) n)
  apply le_antisymm
  · rw [Submodule.localized'_eq_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨x,hx,rfl⟩
    exact exteriorPullback_weight v n w hx
  · apply Submodule.span_le.mpr
    rintro _ ⟨a,J,hJ,hl,hr,rfl⟩
    let P (i : Fin n) := if i ∈ J then logOne (K := K) (A := A) v else regularOne (K := K) (A := A) (S := S)
    have ha (i : Fin n) : a i ∈ (P i).localized' B L (φ (T := T)) := by
      by_cases hi : i ∈ J
      · simpa only [P,if_pos hi,localized_logOne] using hl i hi
      · simpa only [P,if_neg hi,localized_regularOne] using hr i hi
    have hw (i : Fin n) := (Submodule.mem_localized' B L (φ (T := T)) (P i) (a i)).mp (ha i)
    choose y hy s hs using hw
    let c (i : Fin n) := algebraMap A B (s i : A)
    have hci (i : Fin n) : algebraMap B T (c i) • a i = KaehlerDifferential.map K K S T (y i) := by
      have h := IsLocalizedModule.mk'_eq_iff.mp (hs i)
      calc
        _ = algebraMap A T (s i : A) • a i := by rw [IsScalarTower.algebraMap_apply A B T]; rfl
        _ = (s i : A) • a i := IsScalarTower.algebraMap_smul T (s i : A) (a i)
        _ = _ := h.symm
    have hN : exteriorPullback K S T n (exteriorPower.ιMulti S n y) ∈ N := by
      rw [show N = _ from Submodule.localized'_eq_span B L (ψ (T := T) n) (weight (A := A) (K := K) v n w)]
      apply Submodule.subset_span
      refine ⟨_,Submodule.subset_span ⟨y,J,hJ,?_,?_,rfl⟩,rfl⟩
      · intro i hi
        simpa only [P,if_pos hi] using hy i
      · intro i hi
        simpa only [P,if_neg hi] using hy i
    have hu : IsUnit (∏ i, c i) := IsUnit.prod_univ_iff.mpr (fun i ↦ IsLocalization.map_units B (s i))
    apply (N.smul_mem_iff_of_isUnit hu).mp
    have hslot : (exteriorPower.ιMulti T n) (fun i ↦ algebraMap B T (c i) • a i) =
        (∏ i, algebraMap B T (c i)) • (exteriorPower.ιMulti T n) a :=
      (exteriorPower.ιMulti T n).toMultilinearMap.map_smul_univ (fun i ↦ algebraMap B T (c i)) a
    rw [← algebraMap_smul T (∏ i, c i),map_prod,← hslot]
    simp only [hci]
    rw [exteriorPullback_wedge] at hN
    exact hN

end
end BinomialPowerSums.LogBoundary
