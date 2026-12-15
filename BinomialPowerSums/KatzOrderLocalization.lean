import BinomialPowerSums.KatzOrderForms
import BinomialPowerSums.AffineExteriorLocalization
import Mathlib.Algebra.Module.LocalizedModule.Away

/-!
# Integral descent of principal localizations

At a principal restriction between charts, the integral forms on the
target are obtained by localizing those on the source. To descend the
extension assertion it suffices to clear denominators for the finitely
many target coordinates and for their exterior wedges. The assertion
about the kernel holds with no enlargement of the order.
-/

namespace BinomialPowerSums.KatzOrder

open GeometricObstruction.Ramified.Arithmetic PeriodSubquotient RelativePeriodAlgebra
open Filter
open scoped Differential Classical
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] rationalParameter
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 720000
set_option synthInstance.maxHeartbeats 10000
local notation "K" => RatFunc ℚ

variable {A B : Type} [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
  {s : Finset K} {t : Finset A} {u : Finset B}

open UniversalExterior KaehlerDifferential ProductLogResidue.SplitLaurent Function
open scoped ExteriorAlgebra
variable {n : ℕ}

variable (r : A →ₐ[K] B) (x : A)

def Principal : Prop :=
  let := r.toRingHom.toAlgebra
  IsLocalization.Away x B

def Extends (s : Finset K) (t : Finset A) (u : Finset B) (n : ℕ) : Prop :=
  ∀ w ∈ forms s u n, ∃ (m : ℕ) (z : ⋀[A]^n Ω[A⁄K]),
    z ∈ forms s t n ∧ pullForm r n z = (r x)^m • w

theorem pull_smul (a : A) (w : ⋀[A]^n Ω[A⁄K]) :
    pullForm r n (a • w) = r a • pullForm r n w := by
  let := r.toRingHom.toAlgebra
  let : IsScalarTower K A B := IsScalarTower.of_algebraMap_eq (fun a => (r.commutes a).symm)
  change exteriorPullback K A B n (a • w) =
    algebraMap A B a • exteriorPullback K A B n w
  rw [map_smul,IsScalarTower.algebraMap_smul]

theorem kill (h : Principal r x) (w : ⋀[A]^n Ω[A⁄K]) (hw : pullForm r n w = 0) :
    ∃ m : ℕ, x ^ m • w = 0 := by
  let := r.toRingHom.toAlgebra
  let : IsScalarTower K A B := IsScalarTower.of_algebraMap_eq (fun a => (r.commutes a).symm)
  let : IsLocalization.Away x B := h
  let : IsLocalizedModule.Away x (exteriorPullback K A B n) :=
    isLocalizedModule_exteriorPullback _ n
  have he : exteriorPullback K A B n w = exteriorPullback K A B n 0 := by
    rw [map_zero]
    exact hw
  obtain ⟨m,hm⟩ := IsLocalizedModule.Away.exists_of_eq x he
  exact ⟨m,hm.trans (smul_zero _)⟩

theorem rational (h : Principal r x) (w : ⋀[B]^n Ω[B⁄K]) :
    ∃ (m : ℕ) (z : ⋀[A]^n Ω[A⁄K]), pullForm r n z = (r x)^m • w := by
  let := r.toRingHom.toAlgebra
  let : IsScalarTower K A B := IsScalarTower.of_algebraMap_eq (fun a => (r.commutes a).symm)
  let : IsLocalization.Away x B := h
  let : IsLocalizedModule.Away x (exteriorPullback K A B n) :=
    isLocalizedModule_exteriorPullback _ n
  obtain ⟨m,z,hz⟩ := IsLocalizedModule.Away.surj (exteriorPullback K A B n) x w
  refine ⟨m,z,?_⟩
  change exteriorPullback K A B n z = (algebraMap A B x)^m • w
  rw [← map_pow,IsScalarTower.algebraMap_smul,hz]

/-- One enlargement clears all the functions on an integral target. -/
theorem extend_functions (h : Principal r x) (ht : Algebra.adjoin K (t : Set A) = ⊤)
    (u : Finset B) :
    ∀ᶠ s : Finset K in atTop, ∀ y ∈ chart s u,
      ∃ (m : ℕ) (a : A), a ∈ chart s t ∧ r a = (r x)^m * y := by
  have he (y : B) : ∀ᶠ s : Finset K in atTop,
      ∃ (m : ℕ) (a : A), a ∈ chart s t ∧ r a = (r x)^m * y := by
    let := r.toRingHom.toAlgebra
    let : IsLocalization.Away x B := h
    obtain ⟨m,a,ha⟩ := IsLocalization.Away.surj x y
    filter_upwards [defined ht a] with _ ha'
    exact ⟨m,a,ha',ha.symm.trans (mul_comm ..)⟩
  filter_upwards [defined ht x,(eventually_all_finset u).mpr (fun y _ => he y)] with s hx hu
  intro y hy
  induction hy using Algebra.adjoin_induction with
  | mem y hy => exact hu y hy
  | algebraMap a =>
    refine ⟨0,algebraMap K A a.val,scalar a.prop,?_⟩
    rw [r.commutes,pow_zero,one_mul]
    rfl
  | add y z _ _ hy hz =>
    obtain ⟨m,a,ha,ha'⟩ := hy
    obtain ⟨k,b,hb,hb'⟩ := hz
    refine ⟨m+k,x^k*a + x^m*b,
      add_mem (mul_mem (pow_mem hx k) ha) (mul_mem (pow_mem hx m) hb),?_⟩
    rw [map_add,map_mul,map_mul,map_pow,map_pow,ha',hb',pow_add]
    ring
  | mul y z _ _ hy hz =>
    obtain ⟨m,a,ha,ha'⟩ := hy
    obtain ⟨k,b,hb,hb'⟩ := hz
    refine ⟨m+k,a*b,mul_mem ha hb,?_⟩
    rw [map_mul,ha',hb',pow_add]
    ring

theorem extends_forms (h : Principal r x) (ht : Algebra.adjoin K (t : Set A) = ⊤)
    (u : Finset B) (n : ℕ) :
    ∀ᶠ s : Finset K in atTop, Extends r x s t u n := by
  have he (v : Fin n → u) : ∀ᶠ s : Finset K in atTop,
      ∃ (m : ℕ) (z : ⋀[A]^n Ω[A⁄K]),
        z ∈ forms s t n ∧ pullForm r n z = (r x)^m • exactWedge K (Subtype.val ∘ v) := by
    obtain ⟨m,z,hz⟩ := rational r x h (exactWedge K (Subtype.val ∘ v))
    filter_upwards [defined_form ht z] with _ hz'
    exact ⟨m,z,hz',hz⟩
  filter_upwards [defined ht x,extend_functions r x h ht u,eventually_all.mpr he] with s hx hf hw
  intro w hw'
  refine forms_induction (C := fun y => ∃ (m : ℕ) (z : ⋀[A]^n Ω[A⁄K]),
    z ∈ forms s t n ∧ pullForm r n z = (r x)^m • y) hw' ?_ ?_ ?_
  · intro a ha v
    obtain ⟨m,z,hz,hz'⟩ := hw v
    obtain ⟨k,b,hb,hb'⟩ := hf a ha
    refine ⟨k+m,b • z,coeff hb hz,?_⟩
    rw [pull_smul,hb',hz',pow_add,smul_smul,smul_smul]
    ring_nf
  · exact ⟨0,0,zero_mem _,by rw [map_zero,smul_zero]⟩
  · rintro u v ⟨m,z,hz,hz'⟩ ⟨k,y,hy,hy'⟩
    refine ⟨m+k,x^k • z + x^m • y,
      add_mem (coeff (pow_mem hx k) hz) (coeff (pow_mem hx m) hy),?_⟩
    rw [map_add,pull_smul,pull_smul,map_pow,map_pow,hz',hy',smul_smul,smul_smul,pow_add,
      smul_add,mul_comm ((r x)^k)]

end
end BinomialPowerSums.KatzOrder
