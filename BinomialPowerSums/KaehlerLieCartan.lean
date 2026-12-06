import BinomialPowerSums.KaehlerLieDerivative
import Mathlib.Tactic.Module
import Mathlib.Tactic.LinearCombination

/-! # The relative Cartan identity on charts of a smooth curve

The defect between parameter lifts along a chart map is a vertical vector
field. On a curve its contraction gives a chain homotopy between the Lie
derivatives on relative one-forms. The only rank condition used is that
the source cotangent module be cyclic.
-/
namespace BinomialPowerSums.KaehlerLie
open KaehlerDifferential PeriodSubquotient TwoChartCartan
open scoped KaehlerDifferential Differential
noncomputable section
variable {K A B : Type*} [Field K] [Differential K] [CommRing A] [Algebra K A]
  [CommRing B] [Algebra K B]
variable (f : A →ₐ[K] B) (P : Lift K A) (Q : Lift K B)

/-- The discrepancy between chart lifts is a vertical derivation along f. -/
def defect (P : Lift K A) (Q : Lift K B) : letI := f.toAlgebra; Derivation K A B := by
  let := f.toAlgebra
  let := IsScalarTower.of_algebraMap_eq' (R:=K) (S:=A) (A:=B) f.comp_algebraMap.symm
  refine Derivation.mk'
    { toFun := fun a => f (P.P a)-Q.P (f a)
      map_add' := ?_
      map_smul' := ?_ } ?_
  · intro a b; simp; abel
  · intro c a
    simp only [Algebra.smul_def,Derivation.leibniz,P.onBase,Q.onBase,map_mul,AlgHom.commutes,map_add,Algebra.algebraMap_self_apply,RingHom.id_apply]
    ring
  · intro a b
    change f (P.P (a*b))-Q.P (f (a*b)) = f a*(f (P.P b)-Q.P (f b))+f b*(f (P.P a)-Q.P (f a))
    simp only [map_mul,Derivation.leibniz,smul_eq_mul,map_add]
    ring

/-- Contraction of one-forms with the vertical discrepancy. -/
def homotopy : Ω[A⁄K] →ₗ[K] B := contract f (defect f P Q)

theorem homotopy_D (a : A) : homotopy f P Q (D K A a)=f (P.P a)-Q.P (f a) := by
  let := f.toAlgebra
  let := IsScalarTower.of_algebraMap_eq' (R:=K) (S:=A) (A:=B) f.comp_algebraMap.symm
  exact (defect f P Q).liftKaehlerDifferential_comp_D a

theorem homotopy_smul (a : A) (w : Ω[A⁄K]) :
    homotopy f P Q (a • w) = f a * homotopy f P Q w := by
  let := f.toAlgebra
  let := IsScalarTower.of_algebraMap_eq' (R:=K) (S:=A) (A:=B) f.comp_algebraMap.symm
  exact (defect f P Q).liftKaehlerDifferential.map_smul a w

omit [Differential K] in
theorem pull_smul (a : A) (w : Ω[A⁄K]) : pull f (a • w) = f a • pull f w := by
  let := f.toAlgebra
  let := IsScalarTower.of_algebraMap_eq' (R:=K) (S:=A) (A:=B) f.comp_algebraMap.symm
  exact (map K K A B).map_smul a w

/-- A contraction and the pullback of a one-form satisfy the rank-one
alternating identity even if the generator has nontrivial annihilator. -/
private theorem rankOne_identity (u : Ω[A⁄K]) (hu : Submodule.span A {u} = ⊤)
    (v w : Ω[A⁄K]) :
    homotopy f P Q v • pull f w = homotopy f P Q w • pull f v := by
  have hd (z : Ω[A⁄K]) : ∃ a : A, a • u = z :=
    Submodule.mem_span_singleton.mp (hu ▸ (Submodule.mem_top : z ∈ (⊤ : Submodule A Ω[A⁄K])))
  obtain ⟨a,rfl⟩ := hd v
  obtain ⟨b,rfl⟩ := hd w
  rw [homotopy_smul,homotopy_smul,pull_smul,pull_smul,smul_smul,smul_smul]
  congr 1
  ring

/-- On a curve the contraction is a homotopy between the two genuine chart
Lie derivatives, including at zeros of any particular affine coordinate. -/
theorem cartan (u : Ω[A⁄K]) (hu : Submodule.span A {u}=⊤) (w : Ω[A⁄K]) :
    pull f (P.forms.deriv w)-Q.forms.deriv (pull f w) = D K B (homotopy f P Q w) := by
  have hw : w ∈ Submodule.span A (Set.range (D K A)) := (span_range_derivation K A) ▸ Submodule.mem_top
  refine Submodule.span_induction (p:=fun v _ => pull f (P.forms.deriv v)-Q.forms.deriv (pull f v) =
      D K B (homotopy f P Q v)) ?_ (by simp) ?_ ?_ hw
  · rintro _ ⟨a,rfl⟩
    change pull f (P.lie (D K A a))-Q.lie (pull f (D K A a))=_
    rw [Lift.lie_D,pull_D,pull_D,Lift.lie_D,homotopy_D,map_sub]
  · intro a b _ _ ha hb
    simp only [map_add]
    linear_combination (norm := abel) ha + hb
  · intro a v _ hv
    have h := rankOne_identity f P Q u hu (D K A a) v
    rw [homotopy_D,pull_D] at h
    change pull f (P.lie (a • v))-Q.lie (pull f (a • v))=_
    rw [Lift.lie_smul,pull_smul, Lift.lie_smul,map_add,pull_smul,pull_smul,
      homotopy_smul,Derivation.leibniz]
    change pull f (P.lie v) - Q.lie (pull f v) = D K B (homotopy f P Q v) at hv
    calc
      _ = f a • (pull f (P.lie v)-Q.lie (pull f v)) + (f (P.P a)-Q.P (f a)) • pull f v := by
        rw [smul_sub,sub_smul]; abel
      _ = _ := by rw [hv,h]

/-- When the function lifts commute, their Lie derivatives commute on every
one-form, in any relative dimension. -/
theorem pull_lie (h : ∀ a : A, f (P.P a) = Q.P (f a)) (w : Ω[A⁄K]) :
    pull f (P.forms.deriv w)=Q.forms.deriv (pull f w) := by
  have hw : w ∈ Submodule.span A (Set.range (D K A)) := (span_range_derivation K A) ▸ Submodule.mem_top
  refine Submodule.span_induction (p:=fun v _ => pull f (P.forms.deriv v)=Q.forms.deriv (pull f v)) ?_
    (by simp) ?_ ?_ hw
  · rintro _ ⟨a,rfl⟩
    change pull f (P.lie (D K A a))=Q.lie (pull f (D K A a))
    rw [Lift.lie_D,pull_D,pull_D,Lift.lie_D,h]
  · intro a b _ _ ha hb; simp only [map_add,ha,hb]
  · intro a v _ hv
    change pull f (P.lie (a • v))=Q.lie (pull f (a • v))
    rw [Lift.lie_smul,pull_smul,Lift.lie_smul,map_add,pull_smul,pull_smul,h]
    change pull f (P.lie v) = Q.lie (pull f v) at hv
    rw [hv]

/-- Actual parameter lifts and the rank-one cotangent identity supply all
Cartan data required by the Čech–de Rham construction. -/
def cechLifts (l r : A →ₐ[K] B) (L R : Lift K A) (O : Lift K B)
    (hl : ∀ a, l (L.P a)=O.P (l a)) (u : Ω[A⁄K]) (hu : Submodule.span A {u}=⊤) :
    TwoChartCartan.Lifts l r where
  leftFun := L.functions
  rightFun := R.functions
  leftForm := L.forms
  rightForm := R.forms
  overlapFun := O.functions
  overlapForm := O.forms
  contraction := homotopy r R O
  leftD := L.differential_horizontal
  rightD := R.differential_horizontal
  overlapD := O.differential_horizontal
  leftRestrictFun := hl
  rightRestrictFun a := by
    change r (R.P a) = O.P (r a) + homotopy r R O (D K A a)
    rw [homotopy_D]; abel
  leftRestrictForm := pull_lie l L O hl
  rightRestrictForm w := by
    have h := cartan r R O u hu w
    exact (sub_eq_iff_eq_add.mp h).trans (add_comm ..)

end
end BinomialPowerSums.KaehlerLie
