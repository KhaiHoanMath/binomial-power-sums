import BinomialPowerSums.KatzCartanLie
import BinomialPowerSums.KatzCartanSlots
import BinomialPowerSums.GeometricDegreeOne
import BinomialPowerSums.LogBoundaryCartan

/-! # Cartan homotopy on every relative Kähler exterior power

For a lifted restricted derivation P in characteristic p, the difference
P − Pᵖ is a vertical vector field. Its ordinary contraction is a chain
homotopy for the difference of the Lie action and its pth power, including
degree zero. The proof uses no smoothness, dimension or frame hypotheses.
-/

namespace BinomialPowerSums
open KaehlerLie KaehlerDifferential UniversalExterior ProductLogResidue.SplitLaurent
open LogBoundary (contraction contraction_wedge)
open scoped KaehlerDifferential ExteriorAlgebra Differential
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

namespace KaehlerLie

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] (V : Derivation K A A)
    {n : ℕ}

/-- The degree-preserving commutator of the de Rham differential and interior
multiplication. In degree zero the first term vanishes. -/
def verticalCartan : (q : ℕ) → (⋀[A]^q Ω[A⁄K]) →+ (⋀[A]^q Ω[A⁄K])
  | 0 => (contraction V 0).toAddMonoidHom.comp
      (deRhamDifferential (A := K) 0).toAddMonoidHom
  | q+1 => (deRhamDifferential (A := K) q).toAddMonoidHom.comp
      (contraction V q).toAddMonoidHom +
      (contraction V (q+1)).toAddMonoidHom.comp
        (deRhamDifferential (A := K) (q+1)).toAddMonoidHom

theorem contraction_exact (v : Fin (n+1) → A) :
    contraction V n (exactWedge K v) =
      ∑ i, (-1 : ℤ)^i.val • (V (v i) • exactWedge K (i.removeNth v)) := by
  rw [exactWedge,contraction_wedge]
  apply Finset.sum_congr rfl
  intro i _
  rw [Derivation.liftKaehlerDifferential_comp_D]
  rfl

private theorem exact_cons (a : A) (v : Fin n → A) :
    exactWedge K (Fin.cons a v) =
      exteriorPower.ιMulti A (n+1) (Matrix.vecCons (D K A a) (D K A ∘ v)) :=
  congrArg (exteriorPower.ιMulti A (n+1)) (Fin.comp_cons _ _ _)

private theorem d_contraction (a : A) (v : Fin (n+1) → A) :
    deRhamDifferential (A := K) n (contraction V n (a • exactWedge K v)) =
      ∑ i, (-1 : ℤ)^i.val •
        (a • exactWedge K (Fin.cons (V (v i)) (i.removeNth v)) +
         V (v i) • exactWedge K (Fin.cons a (i.removeNth v))) := by
  rw [map_smul,contraction_exact,Finset.smul_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [smul_comm a ((-1:ℤ)^i.val),smul_smul,map_zsmul,d_exactWedge,exact_cons,exact_cons,
    exact_cons,Derivation.leibniz,AlternatingMap.map_vecCons_add,
    AlternatingMap.map_vecCons_smul,AlternatingMap.map_vecCons_smul]

private theorem contraction_d (a : A) (v : Fin (n+1) → A) :
    contraction V (n+1) (deRhamDifferential (A := K) (n+1) (a • exactWedge K v)) =
      V a • exactWedge K v -
        ∑ i, (-1 : ℤ)^i.val • (V (v i) • exactWedge K (Fin.cons a (i.removeNth v))) := by
  rw [d_exactWedge,contraction_exact,Fin.sum_univ_succ]
  simp only [Fin.cons_zero,Fin.val_zero,pow_zero,one_smul,Fin.removeNth_zero,Fin.tail_cons,
    Fin.cons_succ,Fin.val_succ,pow_succ,mul_neg_one,neg_smul,sub_eq_add_neg,Finset.sum_neg_distrib]
  congr 2
  apply Finset.sum_congr rfl
  intro i _
  change _ • (_ • exactWedge K (Fin.cons a v ∘ i.succ.succAbove)) = _
  rw [Fin.cons_comp_succ_succAbove]

private theorem permute (a : A) (v : Fin (n+1) → A) (i : Fin (n+1)) (b : A) :
    (-1 : ℤ)^i.val • (a • exactWedge K (Fin.cons b (i.removeNth v))) =
      a • exactWedge K (Function.update v i b) := by
  have h := (exteriorPower.ιMulti A (n+1)).map_insertNth i (D K A b) (D K A ∘ i.removeNth v)
  have he : D K A ∘ i.removeNth v = i.removeNth (D K A ∘ v) := rfl
  rw [he,Fin.insertNth_removeNth,← Function.comp_update] at h
  rw [smul_comm,exact_cons,he]
  exact congrArg (a • ·) h.symm

/-- Intrinsic Cartan formula on generators, with no cotangent frame. -/
theorem cartan_generator (a : A) (v : Fin n → A) :
    verticalCartan V n (a • exactWedge K v) =
      V a • exactWedge K v + ∑ i, a • exactWedge K (Function.update v i (V (v i))) := by
  cases n with
  | zero =>
    change contraction V 0 (deRhamDifferential (A := K) 0 (a • exactWedge K v)) = _
    rw [d_exactWedge,contraction_exact,Fin.sum_univ_succ]
    simp
  | succ n =>
    change deRhamDifferential (A := K) n (contraction V n (a • exactWedge K v)) +
      contraction V (n+1) (deRhamDifferential (A := K) (n+1) (a • exactWedge K v)) = _
    rw [d_contraction,contraction_d]
    simp only [smul_add,Finset.sum_add_distrib,permute]
    abel

theorem exactWedge_update_sub (v : Fin n → A) (i : Fin n) (a b : A) :
    exactWedge K (Function.update v i (a-b)) =
      exactWedge K (Function.update v i a) - exactWedge K (Function.update v i b) := by
  change exteriorPower.ιMulti A n (D K A ∘ Function.update v i (a-b)) = _
  rw [Function.comp_update,map_sub,AlternatingMap.map_update_sub,← Function.comp_update,
    ← Function.comp_update]
  rfl

end KaehlerLie

namespace GeometricObstruction.Ramified.Arithmetic.Restricted

variable {p : ℕ} {K A : Type} [Field K] [Differential K] [CommRing A] [Algebra K A]

/-- A local chain homotopy for the Euler curvature in every degree. -/
theorem cartan_eq (h : Restricted K p) (L : Lift K A) (n : ℕ) :
    curvature (L.liePower n) p = verticalCartan (h.vertical L) n := by
  apply ext_on_exact_generators
  intro a v
  change curvature (L.liePower n) p (a • exactWedge K v) =
    verticalCartan (h.vertical L) n (a • exactWedge K v)
  have ht (x : A) (y : ⋀[A]^n Ω[A⁄K]) :
      L.liePower n (x • y) = L.functions.deriv x • y + x • L.liePower n y :=
    L.liePower_smul n x y
  have hw := prime_slots L.functions.deriv (L.liePower n) (fun u : Fin n → A => exactWedge K u)
    L.liePower_exactWedge h.prime (h.kills _) v
  have he (x : A) : h.vertical L x = L.P x - L.functions.deriv^[p] x := rfl
  rw [curvature_apply,prime_action L.functions.deriv (L.liePower n) (· • ·) ht h.prime
    (h.kills _),hw,L.liePower_generator,cartan_generator]
  rw [he,sub_smul (L.P a) (L.functions.deriv^[p] a) (exactWedge K v)]
  simp only [he,exactWedge_update_sub,smul_sub,Finset.smul_sum,Finset.sum_sub_distrib]
  abel

theorem cartan_zero (h : Restricted K p) (L : Lift K A) (x : ⋀[A]^0 Ω[A⁄K]) :
    curvature (L.liePower 0) p x =
      contraction (h.vertical L) 0 (deRhamDifferential (A := K) 0 x) := by
  rw [h.cartan_eq]
  rfl

theorem cartan_succ (h : Restricted K p) (L : Lift K A) (n : ℕ) (x : ⋀[A]^(n+1) Ω[A⁄K]) :
    curvature (L.liePower (n+1)) p x =
      deRhamDifferential (A := K) n (contraction (h.vertical L) n x) +
      contraction (h.vertical L) (n+1) (deRhamDifferential (A := K) (n+1) x) := by
  rw [h.cartan_eq]
  rfl

/-- Curvature vanishes on positive-degree affine de Rham cohomology. -/
theorem cartan_closed (h : Restricted K p) (L : Lift K A) (n : ℕ) (x : ⋀[A]^(n+1) Ω[A⁄K])
    (hx : deRhamDifferential (A := K) (n+1) x = 0) :
    curvature (L.liePower (n+1)) p x =
      deRhamDifferential (A := K) n (contraction (h.vertical L) n x) := by
  rw [h.cartan_succ,hx,map_zero,add_zero]

end GeometricObstruction.Ramified.Arithmetic.Restricted

end
end BinomialPowerSums
