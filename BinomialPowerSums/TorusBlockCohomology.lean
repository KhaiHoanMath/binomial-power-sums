import BinomialPowerSums.FaceGaussManin
import BinomialPowerSums.OpenStratumReduction

/-! # The exact degree of a period block without interval coordinates

Every positive face column is zero. Consequently only the top absolute
cohomology of the ambient affine block is needed in the Serre criterion.
This retains the Katz--Oda connection and the exact cohomological degree.
-/

namespace BinomialPowerSums.FaceStratumCech
open RelativeTopDeRham FaceStratumDeRham PeriodSubquotient
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {K : Type} [Field K] [Differential K] {t c : ℕ}

private theorem no_faces {p : ℕ} (s : Tuple 0 p) : faces s=∅ := by
  ext e
  exact Fin.elim0 e.1

private theorem no_positive_tuple {p : ℕ} (hp : 0 < p) (s : Tuple 0 p) : False :=
  Fin.elim0 (s ⟨0,hp⟩)

/-- Only top absolute cohomology is needed when there are no interval
coordinates and hence no positive face columns. -/
theorem openTop_mem_of_no_faces (B : MvPolynomial (Index t c) K)
    (hc : c=0) (n : ℕ) (hd : t+c=n+1)
    {P : DifferentialProperty.{0,0} K} (hP : SerreClosed P)
    (h : P (stratumHConnection B ∅ n)) : P (openConnection B) := by
  subst c
  have hface : P (faceHConnection B n 0) := by
    apply faceHConnection_mem_of_columns B P hP n
    intro i j hij
    cases j with
    | zero =>
      apply hP.of_horizontal_surjective (columnZeroConnection B i) (verticalConnection B i 0)
        (Submodule.mkQ _) (fun _ => rfl) (Submodule.mkQ_surjective _)
      apply columnZero_mem B i hP
      intro s
      exact (no_positive_tuple (by omega) s).elim
    | succ q =>
      cases i with
      | zero =>
        have he : q=n := by omega
        subst q
        apply columnH_mem B 0 n hP
        intro s
        rw [no_faces s]
        exact h
      | succ i =>
        apply columnH_mem B (i+1) q hP
        intro s
        exact (no_positive_tuple (by omega) s).elim
  let e := openTopFaceEquiv B n hd
  have he := openTopFaceEquiv_horizontal B n hd
  apply hP.equiv _ _ e.symm _ hface
  intro y
  obtain ⟨x,rfl⟩ := e.surjective y
  change e.symm ((faceHConnection B n 0).deriv (e x)) =
    (openConnection B).deriv (e.symm (e x))
  have hxe : e ((openConnection B).deriv x)=(faceHConnection B n 0).deriv (e x) := he x
  rw [← hxe,e.symm_apply_apply,e.symm_apply_apply]

private theorem inverse_horizontal {V W : Type} [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] (D : Connection K V) (E : Connection K W)
    (e : V ≃ₗ[K] W) (he : D.Horizontal E e.toLinearMap) :
    E.Horizontal D e.symm.toLinearMap := by
  intro y
  obtain ⟨x,rfl⟩ := e.surjective y
  change e.symm (E.deriv (e x))=D.deriv (e.symm (e x))
  rw [← show e (D.deriv x)=E.deriv (e x) from he x,
    e.symm_apply_apply,e.symm_apply_apply]

/-- The criterion through absolute sheaf hypercohomology, in the same degree. -/
theorem openTop_mem_of_no_faces_hyper (B : MvPolynomial (Index t c) K)
    (hc : c=0) (n : ℕ) (hd : t+c=n+1)
    {P : DifferentialProperty.{0,0} K} (hP : SerreClosed P)
    (h : P (stratumHyperConnection B ∅ (n+1))) : P (openConnection B) := by
  apply openTop_mem_of_no_faces B hc n hd hP
  exact hP.equiv _ _ (stratumPositiveHyperEquiv B ∅ n).symm
    (inverse_horizontal _ _ _ (stratumPositiveHyperEquiv_horizontal B ∅ n)) h

end
end BinomialPowerSums.FaceStratumCech

namespace BinomialPowerSums.TorusBlockCohomology
open AlgebraicGeometry CategoryTheory RelativeTopDeRham FaceStratumDeRham
open FaceStratumCech PeriodSubquotient ParameterCotangent UniversalExterior RelativePeriodAlgebra
noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- The empty face has exactly the original open coordinate algebra. -/
def emptyFaceEquiv {K : Type} [Field K] {t c : ℕ}
    (B : MvPolynomial (Index t c) K) : OpenRing B ≃ₐ[K] FaceRing B ∅ :=
  AlgEquiv.ofBijective (Ideal.Quotient.mkₐ K (faceIdeal B ∅)) ⟨by
    intro x y h
    have hm : x-y ∈ faceIdeal B ∅ := Ideal.Quotient.eq.mp h
    rwa [faceIdeal,Set.image_empty,Ideal.span_empty,Submodule.mem_bot,sub_eq_zero] at hm,
    Ideal.Quotient.mkₐ_surjective K _⟩

local notation "K" => RatFunc ℚ
attribute [local instance] HasDerivedCategory.standard rationalParameter smooth_faceStructure

/-- The scalar top quotient of a block without interval coordinates is
controlled by the actual intrinsic Gauss--Manin group in its top degree. -/
theorem top_mem (B : MvPolynomial (Index t c) K)
    (hc : c=0) (n : ℕ) (hd : t+c=n+1)
    {P : DifferentialProperty.{0,0} K} (hP : SerreClosed P)
    (h : P (gaussManinConnection
      (Spec.map (CommRingCat.ofHom (algebraMap K (FaceRing B ∅)))) ((n+1:ℕ):ℤ))) :
    P (openConnection B) := by
  apply openTop_mem_of_no_faces_hyper B hc n hd hP
  exact hP.equiv _ _ (faceStructureHyperIso B ∅ (n+1:ℕ)).toLinearEquiv
    (faceStructureHyperIso_horizontal B ∅ (n+1)) h

end
end BinomialPowerSums.TorusBlockCohomology
