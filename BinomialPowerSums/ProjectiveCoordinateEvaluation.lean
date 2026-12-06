import BinomialPowerSums.ProjectivePolynomialSpace

/-! # Projective coordinates over rings on two unit charts -/
namespace BinomialPowerSums.ProjectivePolynomialChart
open MvPolynomial AlgebraicGeometry CategoryTheory HomogeneousLocalization
noncomputable section
attribute [local instance] MvPolynomial.gradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k R σ : Type} [CommRing k] [CommRing R]

/-- Evaluate a homogeneous fraction at coordinates where its denominator is invertible. -/
def fractionEval (e : MvPolynomial σ k →+* R) (f : MvPolynomial σ k) (v : R)
    (hv : e f * v = 1) : Away (Grading σ k) f →+* R :=
  (Localization.awayLift e f (isUnit_iff_exists_inv.mpr ⟨v,hv⟩)).comp (algebraMap _ _)

private theorem fractionEval_mk (e : MvPolynomial σ k →+* R) (f : MvPolynomial σ k) (v : R)
    (hv : e f*v=1) {d : ℕ} (hf : f ∈ Grading σ k d) (n : ℕ) (p : MvPolynomial σ k)
    (hp : p∈Grading σ k (n • d)) :
    fractionEval e f v hv (Away.mk _ hf n p hp) = e p * v^n :=
  Localization.awayLift_mk e f p v hv n

private theorem unit_mul {a b u v : R} (ha : a*u=1) (hb : b*v=1) :
    (a*b)*(u*v)=1 := by linear_combination b*v*ha + hb

private theorem fractionEval_mul (e : MvPolynomial σ k →+* R) (f g : MvPolynomial σ k)
    (u v : R) (hu : e f*u=1) (hv : e g*v=1) {d j : ℕ}
    (hf : f ∈ Grading σ k d) (hg : g ∈ Grading σ k j)
    {z : MvPolynomial σ k} (hz : z=f*g) :
    (fractionEval e z (u*v) (by rw [hz,map_mul]; exact unit_mul hu hv)).comp
      (awayMap (Grading σ k) hg hz) = fractionEval e f u hu := by
  ext a
  obtain ⟨n,p,hp,rfl⟩ := Away.mk_surjective _ hf a
  rw [RingHom.comp_apply,awayMap_mk,fractionEval_mk,fractionEval_mk,map_mul,map_pow,mul_pow]
  have he : e g ^ n * v ^ n = 1 := by rw [← mul_pow,hv,one_pow]
  calc
    _ = e p * u ^ n * (e g ^ n * v ^ n) := by ring
    _ = _ := by rw [he,mul_one]

variable [Algebra k R] (c : σ → R)
private abbrev evalCoordinates : MvPolynomial σ k →+* R := eval₂Hom (algebraMap k R) c

def atPivot (i : σ) (u : R) (hi : c i*u=1) : Spec (.of R) ⟶ projectiveSpace σ k :=
  Spec.map (CommRingCat.ofHom (fractionEval (evalCoordinates c) (X i) u (by simpa using hi))) ≫
    Proj.awayι _ _ (isHomogeneous_X k i) one_pos

/-- A homogeneous tuple with two invertible entries yields the same scheme
morphism from either standard affine chart. -/
theorem atPivot_eq (i j : σ) (u v : R) (hi : c i*u=1) (hj : c j*v=1) :
    atPivot (k:=k) c i u hi = atPivot (k:=k) c j v hj := by
  let e := evalCoordinates (k:=k) c
  let z := (X i * X j : MvPolynomial σ k)
  have ei : e (X i)*u=1 := by simpa [e] using hi
  have ej : e (X j)*v=1 := by simpa [e] using hj
  have hz : e z*(u*v)=1 := by simpa [z,map_mul] using unit_mul ei ej
  have hz' : e z*(v*u)=1 := mul_comm u v ▸ hz
  have e₁ := fractionEval_mul e (X i) (X j) u v ei ej (isHomogeneous_X k i)
    (isHomogeneous_X k j) (show z=X i*X j from rfl)
  have e₂ := fractionEval_mul e (X j) (X i) v u ej ei (isHomogeneous_X k j)
    (isHomogeneous_X k i) (show z=X j*X i from mul_comm ..)
  unfold atPivot
  rw [← e₁, ← e₂]
  simp only [CommRingCat.ofHom_comp, Spec.map_comp,Category.assoc,Proj.SpecMap_awayMap_awayι]
  congr 2
  exact mul_comm _ _

/-- Evaluation in a pivot chart divides each remaining coordinate by that pivot. -/
theorem atPivot_normalized (i : σ) (u : R) (hi : c i*u=1) :
    atPivot (k:=k) c i u hi =
      Spec.map (CommRingCat.ofHom (eval₂Hom (algebraMap k R) (fun j : {j : σ // j≠i} => c j*u))) ≫
        chartInclusion σ k i := by
  let e := evalCoordinates (k:=k) c
  let g := fractionEval e (X i) u (show e (X i)*u=1 by simpa [e] using hi)
  let h := eval₂Hom (algebraMap k R) (fun j : {j : σ // j≠i} => c j*u)
  have eq' : g.comp (chartEquiv k i).symm.toRingHom = h := by
    apply MvPolynomial.ringHom_ext
    · intro r
      let a := Away.mk (Grading σ k) (isHomogeneous_X k i) 0 (C r) (by simp)
      have ha : (chartEquiv k i) a = C r := by simp [a,chartEquiv_mk]
      change g ((chartEquiv k i).symm (C r)) = h (C r)
      have he : (chartEquiv k i).symm (C r) = a := (chartEquiv k i).injective (by simp only [RingEquiv.apply_symm_apply,ha])
      rw [he]
      simp [a,g,h,fractionEval_mk,e]
    · intro j
      let a := Away.mk (Grading σ k) (isHomogeneous_X k i) 1 (X j.val) (by simpa using isHomogeneous_X k j.val)
      have ha : (chartEquiv k i) a = X j := by simp [a,chartEquiv_mk,j.property]
      change g ((chartEquiv k i).symm (X j)) = h (X j)
      have he : (chartEquiv k i).symm (X j) = a := (chartEquiv k i).injective (by simp only [RingEquiv.apply_symm_apply,ha])
      rw [he]
      simp [a,g,h,fractionEval_mk,e]
  have eq'' : g=h.comp (chartEquiv k i).toRingHom := by
    ext a
    change g a = h ((chartEquiv k i) a)
    have e₀ := DFunLike.congr_fun eq' ((chartEquiv k i) a)
    change g ((chartEquiv k i).symm ((chartEquiv k i) a)) = h ((chartEquiv k i) a) at e₀
    rwa [(chartEquiv k i).symm_apply_apply] at e₀
  unfold atPivot chartInclusion
  rw [← Category.assoc,← Spec.map_comp]
  congr 2
  exact CommRingCat.hom_ext eq''

end
end BinomialPowerSums.ProjectivePolynomialChart
