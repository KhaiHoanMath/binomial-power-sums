import BinomialPowerSums.CrossingResidueDifferential
import BinomialPowerSums.UniversalLogGradeComplex
import BinomialPowerSums.IteratedDegreeDelay

/-! # The residue isomorphism of affine complexes

The positive weight quotient vanishes below its weight. In the remaining
degrees Poincaré residue is an isomorphism onto the shifted product of the
ordinary de Rham complexes on the corresponding scheme-theoretic faces. -/

namespace BinomialPowerSums.CartierCrossing
noncomputable section
open CategoryTheory Limits KaehlerDifferential ProductLogResidue.SplitLaurent
open LogBoundary CrossingResidue UniversalExterior
open scoped ExteriorAlgebra Classical
set_option backward.isDefEq.respectTransparency false
universe v
variable {K A S J : Type v} [Field K] [CommRing A] [CommRing S] [Algebra K A] [Algebra K S]
  [Algebra A S] [IsScalarTower K A S] {d : ℕ}

private def overField {V M : Type*} [AddCommGroup V] [Module A V] [Module K V] [IsScalarTower K A V]
    [AddCommGroup M] [Module A M] [Module K M] [IsScalarTower K A M]
    {P Q : Submodule A V} (e : moduleGrade P Q ≃ₗ[A] M) :
    gradedQuotient (P.restrictScalars K) (Q.restrictScalars K) ≃ₗ[K] M where
  toFun := e
  invFun := e.symm
  left_inv := e.left_inv
  right_inv := e.right_inv
  map_add' := e.map_add
  map_smul' k x := by
    obtain ⟨x⟩ := x
    refine Eq.trans ?_ ((e.map_smul (algebraMap K A k) _).trans (IsScalarTower.algebraMap_smul A k _))
    apply congrArg e
    exact congrArg (Submodule.Quotient.mk (p:=Q.comap P.subtype))
      (Subtype.ext (IsScalarTower.algebraMap_smul A k x.1).symm)

private theorem gradeZero_of_le {V : Type*} [AddCommGroup V] [Module K V]
    {P Q : Submodule K V} (h : P ≤ Q) : Subsingleton (gradedQuotient P Q) := by
  have hz (x : gradedQuotient P Q) : x = 0 := by
    obtain ⟨x⟩ := x
    exact (Submodule.Quotient.mk_eq_zero _).mpr (h x.2)
  exact ⟨fun x y => (hz x).trans (hz y).symm⟩

/-- In degree n, at most n factors of a wedge can be logarithmic. -/
theorem universalGradeComplex_zero (u : J → Sˣ) (w n : ℕ) (hn : n < w+1) :
    IsZero ((universalGradeComplex (K:=K) (A:=A) u w).X n) := by
  apply ModuleCat.isZero_iff_subsingleton.mpr
  apply gradeZero_of_le
  change weight (K:=K) (A:=A) u n (w+1) ≤ weight u n w
  apply Submodule.span_mono
  rintro _ ⟨a,L,_,hl,hr,rfl⟩
  have h : L.card ≤ n := by simpa using L.card_le_univ
  exact ⟨a,L,h.trans (Nat.le_of_lt_succ hn),hl,hr,rfl⟩

section Faces
variable (K) (t : Fin d → A) (N : Finset (Fin d)) (p : ℕ)

/-- The product of ordinary differential forms on p-fold intersections. -/
abbrev faceForms (q : ℕ) :=
  (T : ActiveFace N p) → ⋀[FaceRing t T.1.1]^q Ω[FaceRing t T.1.1⁄K]

/-- The ordinary differential taken separately on each face. -/
def faceDifferential (q : ℕ) : faceForms K t N p q →ₗ[K] faceForms K t N p (q+1) :=
  LinearMap.pi fun T => (deRhamDifferential (A:=K) (B:=FaceRing t T.1.1) q).comp (LinearMap.proj T)

/-- The finite family of ordinary de Rham complexes on the p-fold faces. -/
def faceComplex : CochainComplex (ModuleCat.{v} K) ℕ :=
  CochainComplex.of (fun q => ModuleCat.of K (faceForms K t N p q))
    (fun q => ModuleCat.ofHom (faceDifferential K t N p q)) fun q => by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      funext T
      exact deRhamDifferential_comp_self q (x T)

theorem faceComplex_d (q : ℕ) : (faceComplex K t N p).d q (q+1) =
    ModuleCat.ofHom (faceDifferential K t N p q) := by
  simp only [faceComplex,CochainComplex.of_d]

end Faces

section Chart
variable (p : A) [IsLocalization.Away p S] (normal : J ↪ Fin d)
variable (b : Module.Basis (Fin d) A Ω[A⁄K]) (r : J → A) (u : J → Sˣ)
variable (hr : ∀ i, algebraMap A S (r i) = (u i:S)) (hdt : ∀ i, b (normal i) = D K A (r i))
variable (hc : ∀ i j, Function.Commute (frameDerivative b i) (frameDerivative b j))
variable (hinj : Function.Injective (algebraMap A S))
local notation "t" => chartFactor normal r
local notation "N" => components normal

/-- The actual residue isomorphism, over the ground field, in degree w+1+q. -/
def residueAt (w q : ℕ)
    (ht : ∀ s : Fin (w+1+q) ↪o Fin d, transverse (fun j => t (s j)) Finset.univ (w+1)) :
    weightGraded (K:=K) (A:=A) u (w+1+q) w ≃ₗ[K] faceForms K t N (w+1) q :=
  overField (gradedFaceForms p normal b r u hr hdt hinj w q ht)

include hc in
/-- On an adapted crossing, the residue is an isomorphism of the full
successive quotient complex with the signed shift of the face complexes. -/
def residueComplexIso (w : ℕ)
    (ht : ∀ q (s : Fin (w+1+q) ↪o Fin d), transverse (fun j => t (s j)) Finset.univ (w+1)) :
    universalGradeComplex (K:=K) (A:=A) u w ≅ iteratedDelay (faceComplex K t N (w+1)) (w+1) := by
  refine isoIteratedDelay _ _ _ (universalGradeComplex_zero u w)
    (fun q => (residueAt p normal b r u hr hdt hinj w q (ht q)).toModuleIso) ?_
  intro q
  erw [faceComplex_d,universalGradeComplex_d (K:=K) (A:=A) u w (w+1+q)]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  funext T
  exact (gradedFaceForms_d p normal b r u hr hdt hc hinj w q (ht q) (ht (q+1)) x T).symm

end Chart

end
end BinomialPowerSums.CartierCrossing
