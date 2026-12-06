import BinomialPowerSums.CartierFrameFromAmbient
import BinomialPowerSums.CrossingResidueCoefficients

/-! # Kähler coframes on arbitrary intersections of coordinate divisors

Let the differentials of a set of equations be part of a basis of Ω(A/K).
On the scheme-theoretic intersection cut out by any subset T of the
equations, the remaining basis differentials form a basis of the genuine
Kähler module of the quotient. The ambient dual derivations for the
surviving directions preserve the whole ideal and descend to the quotient.
Their contractions characterize the surviving covectors on the quotient. -/

namespace BinomialPowerSums.CrossingResidue
noncomputable section
open KaehlerDifferential ProductLogResidue.SplitLaurent
open scoped ExteriorAlgebra Classical
universe u
variable {K A : Type u} [Field K] [CommRing A] [Algebra K A] {d : ℕ}
variable (t : Fin d → A) (T : Finset (Fin d))
abbrev FaceRing := A ⧸ faceIdeal t T
abbrev Survivor := {i : Fin d // i ∉ T}
private abbrev ρ : A →ₐ[K] FaceRing t T := Ideal.Quotient.mkₐ K _
variable (b : Module.Basis (Fin d) A Ω[A⁄K]) (hb : ∀ i ∈ T, b i = D K A (t i))

include hb in
private theorem tangent_stable (i : Survivor T) {x : A} (hx : x ∈ faceIdeal t T) :
    frameDerivative b i.1 x ∈ faceIdeal t T := by
  change x ∈ Submodule.span A (t '' (T : Set (Fin d))) at hx
  induction hx using Submodule.span_induction with
  | mem x h =>
    obtain ⟨j,hj,rfl⟩ := h
    change (b.coord i.1) (D K A (t j)) ∈ _
    have hjne : j ≠ i.1 := fun e => i.2 (e ▸ hj)
    rw [← hb j hj,Module.Basis.coord_apply,Module.Basis.repr_self,Finsupp.single_eq_of_ne' hjne]
    exact Ideal.zero_mem _
  | zero => rw [map_zero]; exact (faceIdeal t T).zero_mem
  | add x y _ _ hx hy => simpa only [map_add] using (faceIdeal t T).add_mem hx hy
  | smul a x hx hδ =>
    change frameDerivative b i.1 (a*x) ∈ _
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul]
    exact (faceIdeal t T).add_mem ((faceIdeal t T).mul_mem_left a hδ) ((faceIdeal t T).mul_mem_right _ hx)

include hb in
private def tangentLinear (i : Survivor T) : FaceRing t T →ₗ[K] FaceRing t T :=
  let I := faceIdeal t T
  let f : A →ₗ[K] FaceRing t T := (ρ t T (K:=K)).toLinearMap.comp (frameDerivative b i.1).toLinearMap
  let h : I.restrictScalars K ≤ f.ker := fun _ hx => Ideal.Quotient.eq_zero_iff_mem.mpr (tangent_stable t T b hb i hx)
  ((I.restrictScalars K).liftQ f h).comp (Submodule.Quotient.restrictScalarsEquiv K I).symm.toLinearMap

include hb in
private theorem tangentLinear_mk (i : Survivor T) (z : A) :
    tangentLinear t T b hb i (ρ t T (K:=K) z) = ρ t T (K:=K) (frameDerivative b i.1 z) := rfl

include hb in
private def tangentDerivation (i : Survivor T) : Derivation K (FaceRing t T) (FaceRing t T) where
  toLinearMap := tangentLinear t T b hb i
  map_one_eq_zero' := by
    change tangentLinear t T b hb i (ρ t T (K:=K) 1) = 0
    rw [tangentLinear_mk,(frameDerivative b i.1).map_one_eq_zero,map_zero]
  leibniz' x y := by
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective y
    change tangentLinear t T b hb i (ρ t T (K:=K) (x*y)) =
      ρ t T (K:=K) x • tangentLinear t T b hb i (ρ t T (K:=K) y) +
      ρ t T (K:=K) y • tangentLinear t T b hb i (ρ t T (K:=K) x)
    rw [tangentLinear_mk t T b hb i (x*y),tangentLinear_mk t T b hb i y,tangentLinear_mk t T b hb i x,
      Derivation.leibniz]
    simp only [smul_eq_mul,map_add,map_mul]

private abbrev cotMap := KaehlerDifferential.map K K A (FaceRing t T)
private def imageCovector (i : Survivor T) : Ω[FaceRing t T⁄K] := cotMap t T (b i.1)

include hb in
private theorem dual_eval (i : Survivor T) (x : Ω[A⁄K]) :
    (tangentDerivation t T b hb i).liftKaehlerDifferential (cotMap t T x) =
      ρ t T (K:=K) (b.coord i.1 x) := by
  let L := ((tangentDerivation t T b hb i).liftKaehlerDifferential.restrictScalars A).comp (cotMap t T)
  let R := (Algebra.linearMap A (FaceRing t T)).comp (b.coord i.1)
  have h : L = R := by
    apply Derivation.liftKaehlerDifferential_unique
    apply Derivation.ext
    intro a
    change (tangentDerivation t T b hb i).liftKaehlerDifferential (KaehlerDifferential.map K K A (FaceRing t T) (D K A a)) = _
    rw [KaehlerDifferential.map_D,Derivation.liftKaehlerDifferential_comp_D]
    rfl
  exact LinearMap.congr_fun h x

include hb in
private theorem image_independent : LinearIndependent (FaceRing t T) (imageCovector t T b) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro c hc i
  have he := congrArg (tangentDerivation t T b hb i).liftKaehlerDifferential hc
  rw [map_sum,map_zero] at he
  simp only [map_smul,imageCovector,dual_eval,Module.Basis.coord_apply,Module.Basis.repr_self] at he
  have eqVal (x y : Survivor T) : (x : Fin d) = y ↔ x=y :=
    ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩
  simpa [Finsupp.single_apply,smul_eq_mul,apply_ite,eqVal] using he

include hb in
private theorem image_span : ⊤ ≤ Submodule.span (FaceRing t T) (Set.range (imageCovector t T b)) := by
  let V := Submodule.span (FaceRing t T) (Set.range (imageCovector t T b))
  have spanEach (i : Fin d) : cotMap t T (b i) ∈ V := by
    by_cases hi : i ∈ T
    · have ht : ρ t T (K:=K) (t i) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨i,hi,rfl⟩)
      change KaehlerDifferential.map K K A (FaceRing t T) (b i) ∈ V
      rw [hb i hi,KaehlerDifferential.map_D]
      change D K _ (ρ t T (K:=K) (t i)) ∈ V
      rw [ht,map_zero]
      exact V.zero_mem
    · exact Submodule.subset_span ⟨⟨i,hi⟩,rfl⟩
  intro x _
  obtain ⟨w,rfl⟩ := KaehlerDifferential.map_surjective_of_surjective K K A (FaceRing t T) Ideal.Quotient.mk_surjective x
  rw [← b.sum_repr w,map_sum]
  apply V.sum_mem
  intro i _
  rw [map_smul]
  exact (V.restrictScalars A).smul_mem _ (spanEach i)

/-- The Kähler basis on any coordinate intersection, indexed by the
surviving ambient directions. -/
def faceCoframe : Module.Basis (Survivor T) (FaceRing t T) Ω[FaceRing t T⁄K] :=
  Module.Basis.mk (image_independent t T b hb) (image_span t T b hb)

@[simp] theorem faceCoframe_apply (i : Survivor T) :
    faceCoframe t T b hb i = KaehlerDifferential.map K K A (FaceRing t T) (b i.1) :=
  Module.Basis.mk_apply (image_independent t T b hb) (image_span t T b hb) i

/-- Exterior basis on the genuine Kähler module of the face quotient in
all degrees, with the survivors in their inherited ambient order. -/
def faceExteriorCoframe (n : ℕ) :
    Module.Basis (Fin n ↪o Survivor T) (FaceRing t T) (⋀[FaceRing t T]^n Ω[FaceRing t T⁄K]) :=
  ((faceCoframe t T b hb).exteriorPower n).reindex Set.powersetCard.ofFinEmbEquiv.symm

/-- The increasing enumeration of the surviving coordinate directions. -/
def survivorOrder : Fin (Fintype.card (Survivor T)) ≃o Survivor T := Fintype.orderIsoFinOfCardEq _ rfl

/-- The ordered coframe is suitable for the ordinary exterior differential
on the quotient chart and preserves the ambient order of the survivors. -/
def orderedFaceCoframe : Module.Basis (Fin (Fintype.card (Survivor T))) (FaceRing t T) Ω[FaceRing t T⁄K] :=
  (faceCoframe t T b hb).reindex (survivorOrder T).toEquiv.symm

/-- If all ambient covectors are exact, the surviving coordinate fields
on the stratum commute. -/
theorem faceFields_commute (z : Fin d → A) (hz : ∀ i, b i = D K A (z i))
    (i j : Fin (Fintype.card (Survivor T))) :
    Function.Commute (frameDerivative (orderedFaceCoframe t T b hb) i)
      (frameDerivative (orderedFaceCoframe t T b hb) j) := by
  refine CartierFrameResidue.exactFrame_commutes _ (fun l => algebraMap A (FaceRing t T) (z (survivorOrder T l).1)) ?_ i j
  intro l
  rw [orderedFaceCoframe,Module.Basis.reindex_apply,faceCoframe_apply,hz,KaehlerDifferential.map_D]
  rfl


/-- The coordinate of a restricted regular covector is the corresponding
ambient coefficient reduced modulo the equations of the stratum. -/
theorem faceCoordinate_pullback (i : Survivor T) (z : Ω[A⁄K]) :
    (faceCoframe t T b hb).coord i (KaehlerDifferential.map K K A (FaceRing t T) z) =
      algebraMap A (FaceRing t T) (b.coord i.1 z) := by
  have h : (faceCoframe t T b hb).coord i = (tangentDerivation t T b hb i).liftKaehlerDifferential := by
    apply (faceCoframe t T b hb).ext
    intro j
    rw [Module.Basis.coord_apply,Module.Basis.repr_self,faceCoframe_apply]
    change _ = (tangentDerivation t T b hb i).liftKaehlerDifferential (cotMap t T (b j.1))
    rw [dual_eval,Module.Basis.coord_apply,Module.Basis.repr_self]
    by_cases e : j=i
    · subst j
      simp
    · have hji : j.1 ≠ i.1 := fun e' => e (Subtype.ext e')
      simp [Finsupp.single_apply,e,hji]
  rw [h]
  exact dual_eval t T b hb i z

/-- In the ordered ordinary Kähler coframe on the quotient, every
surviving coordinate derivation is the descent of the corresponding
ambient vector field on all functions. -/
theorem faceDerivative_mk (i : Fin (Fintype.card (Survivor T))) (a : A) :
    frameDerivative (orderedFaceCoframe t T b hb) i (algebraMap A (FaceRing t T) a) =
      algebraMap A (FaceRing t T) (frameDerivative b (survivorOrder T i).1 a) := by
  change (orderedFaceCoframe t T b hb).coord i (D K (FaceRing t T) (algebraMap A (FaceRing t T) a)) =
    algebraMap A (FaceRing t T) (b.coord (survivorOrder T i).1 (D K A a))
  rw [← KaehlerDifferential.map_D K K A (FaceRing t T),Module.Basis.coord_apply,orderedFaceCoframe,
    Module.Basis.repr_reindex_apply]
  exact faceCoordinate_pullback t T b hb (survivorOrder T i) (D K A a)

end
end BinomialPowerSums.CrossingResidue
