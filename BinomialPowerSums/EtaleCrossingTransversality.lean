import BinomialPowerSums.CrossingResidueCoefficients
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.TensorProduct.Quotient
import Mathlib.RingTheory.Smooth.Flat
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Localization.Away.Basic

/-! # Transverse coordinate divisors on étale charts

After any flat base change of a polynomial algebra, a coordinate omitted
from a coordinate ideal acts injectively on the quotient. The result also
applies to exterior basis wedges containing tangential directions, whose
coefficient factor is one. Flatness suffices in every characteristic.
-/
namespace BinomialPowerSums.CrossingResidue
open MvPolynomial
open scoped TensorProduct
noncomputable section
variable {k σ J A : Type*} [CommRing k] [CommRing A]
variable [Algebra (MvPolynomial σ k) A] [Module.Flat (MvPolynomial σ k) A]

/-- The support criterion for monomial ideals cancels a variable not among
their generators, before any base change. -/
private theorem variable_mod_span (S : Set σ) (j : σ) (hj : j ∉ S) :
    IsSMulRegular (MvPolynomial σ k ⧸ (Ideal.span (X '' S) : Ideal (MvPolynomial σ k))) (X j : MvPolynomial σ k) := by
  classical
  let I : Ideal (MvPolynomial σ k) := Ideal.span (X '' S)
  apply IsSMulRegular.of_right_eq_zero_of_smul
  intro v hv
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective v
  change Ideal.Quotient.mk I (X j*p)=0 at hv
  change Ideal.Quotient.mk I p=0
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  change p ∈ Ideal.span (X '' S)
  rw [mem_ideal_span_X_image]
  have h := mem_ideal_span_X_image.mp (Ideal.Quotient.eq_zero_iff_mem.mp hv)
  intro m hm
  have hmp : Finsupp.single j 1 + m ∈ (X j * p).support := by
    rw [support_X_mul]
    exact Finset.mem_map.mpr ⟨m,hm,rfl⟩
  obtain ⟨i,hi,hne⟩ := h _ hmp
  refine ⟨i,hi,?_⟩
  have hij : j ≠ i := fun e => hj (e ▸ hi)
  simpa only [Finsupp.add_apply,Finsupp.single_eq_of_ne hij.symm,zero_add] using hne

/-- Flat base change preserves the cancellation law modulo an ideal. -/
theorem cancel_mod_flat_baseChange {R : Type*} [CommRing R] [Algebra R A] [Module.Flat R A]
    (I : Ideal R) (x : R) (hx : IsSMulRegular (R ⧸ I) x) (a : A)
    (ha : algebraMap R A x*a ∈ I.map (algebraMap R A)) : a ∈ I.map (algebraMap R A) := by
  let e := Algebra.TensorProduct.quotIdealMapEquivTensorQuot A I
  have ht : IsSMulRegular (A ⊗[R] (R ⧸ I)) (algebraMap R A x) :=
    hx.of_flat_of_isBaseChange (TensorProduct.isBaseChange R (R ⧸ I) A)
  let π := Ideal.Quotient.mk (I.map (algebraMap R A))
  have h0 : algebraMap R A x • π a = 0 := by
    change π (algebraMap R A x*a)=0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ha
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change π a=0
  apply e.injective
  rw [map_zero]
  apply ht.right_eq_zero_of_smul
  calc
    _ = e (algebraMap R A x • π a) := (e.toLinearEquiv.map_smul _ _).symm
    _ = _ := by rw [h0,map_zero]

variable [Fintype J] [DecidableEq J]

/-- Omitted normal factors cancel modulo every coordinate stratum in any
basis wedge. Factors indexed by tangential directions are one. -/
theorem transverse_flat_coordinates (s : J ↪ σ) (normal : Set σ)
    (t : J → A) (ht : ∀ j, s j ∈ normal → t j=algebraMap (MvPolynomial σ k) A (X (s j)))
    (ht' : ∀ j, s j ∉ normal → t j=1) (N : Finset J) (w : ℕ) :
    transverse t N w := by
  classical
  intro T j hj a ha
  by_cases hnorm : s j ∈ normal
  · by_cases hT : ∀ i∈T.val, s i∈normal
    · let V : Set σ := s '' (T.val : Set J)
      let I : Ideal (MvPolynomial σ k) := Ideal.span (X '' V)
      have hI : I.map (algebraMap (MvPolynomial σ k) A) = faceIdeal t T.val := by
        rw [show I=Ideal.span (X '' V) from rfl,Ideal.map_span,faceIdeal]
        congr 1
        ext z
        constructor
        · rintro ⟨_,⟨_,⟨i,hi,rfl⟩,rfl⟩,rfl⟩
          exact ⟨i,hi,ht i (hT i hi)⟩
        · rintro ⟨i,hi,rfl⟩
          exact ⟨X (s i),⟨s i,⟨i,hi,rfl⟩,rfl⟩,(ht i (hT i hi)).symm⟩
      have hn : s j ∉ V := by
        rintro ⟨i,hi,he⟩
        exact (Finset.mem_sdiff.mp hj).2 (s.injective he ▸ hi)
      rw [← hI] at ha ⊢
      rw [ht j hnorm] at ha
      exact cancel_mod_flat_baseChange I (X (s j)) (variable_mod_span V _ hn) a ha
    · push Not at hT
      obtain ⟨i,hi,hbad⟩ := hT
      have he : (1 : A) ∈ faceIdeal t T.val := ht' i hbad ▸ Ideal.subset_span ⟨i,hi,rfl⟩
      rw [(Ideal.eq_top_iff_one _).mpr he]
      trivial
  · simpa [ht' j hnorm] using ha

omit [Fintype J] [DecidableEq J] in
/-- Localization at a product of coordinate factors embeds a flat chart.
Repetitions and the empty product are allowed. -/
theorem injective_coordinate_localization (s : Finset J) (i : J → σ) (B : Type*) [CommRing B]
    [Algebra A B] [IsLocalization.Away (∏ j∈s,algebraMap (MvPolynomial σ k) A (X (i j))) B] :
    Function.Injective (algebraMap A B) := by
  let z : A := ∏ j∈s,algebraMap (MvPolynomial σ k) A (X (i j))
  have hz : IsRegular z := by
    apply IsRegular.prod
    intro j _
    have hr : IsSMulRegular A (algebraMap (MvPolynomial σ k) A (X (i j))) :=
      (isLeftRegular_iff.mp (isRegular_X (R:=k) (n:=i j)).left).of_flat
    exact (Commute.isRegular_iff (fun b => Commute.all _ b)).mpr (isLeftRegular_iff.mpr hr)
  apply (IsLocalization.injective_iff_isRegular (S:=B) (M:=Submonoid.powers z)).mpr
  rintro ⟨v,⟨n,rfl⟩⟩
  exact hz.pow n

end
end BinomialPowerSums.CrossingResidue
