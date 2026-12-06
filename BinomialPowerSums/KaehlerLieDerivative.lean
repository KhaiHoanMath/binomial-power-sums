import BinomialPowerSums.TwoChartCartanConnection

/-! # Lie differentiation of relative Kähler forms

The first jet of a one-form records its value and its Lie derivative.
The parameter lift acts on these two components through the triangular
module structure below. This obtains the Lie derivative from the universal
property of Ω¹; no choice of a differential basis is involved.
-/
namespace BinomialPowerSums.KaehlerLie
open KaehlerDifferential PeriodSubquotient
open scoped KaehlerDifferential Differential
noncomputable section
variable {K A B : Type*} [Field K] [Differential K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B]

/-- A lift of the parameter derivation to an affine algebra. -/
structure Lift (K A : Type*) [Field K] [Differential K] [CommRing A] [Algebra K A] where
  P : Derivation ℤ A A
  onBase (c : K) : P (algebraMap K A c) = algebraMap K A c′

namespace Lift
variable (L : Lift K A)

def functions : Connection K A where
  deriv := L.P.toLinearMap.toAddMonoidHom
  leibniz c a := by
    change L.P (c • a)=_
    rw [Algebra.smul_def,Derivation.leibniz,L.onBase]
    simp [Algebra.smul_def,smul_eq_mul,mul_comm,add_comm]

/-- The first derivative of a module element under L. -/
private def Jet (_L : Lift K A) := Ω[A⁄K] × Ω[A⁄K]
private instance jetAdd : AddCommGroup (Jet L) := inferInstanceAs (AddCommGroup (Ω[A⁄K] × Ω[A⁄K]))

private instance jetModule : Module A (Jet L) where
  smul a z := (a • z.1,a • z.2+L.P a • z.1)
  one_smul z := by
    obtain ⟨v,w⟩ := z
    change (1 • v,1 • w+L.P 1 • v)=(v,w)
    simp
  mul_smul a b z := by
    apply Prod.ext
    · change (a*b) • z.1=a • b • z.1; rw [mul_smul]
    · change (a*b) • z.2+L.P (a*b) • z.1 =
          a • (b • z.2+L.P b • z.1)+L.P a • (b • z.1)
      rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul]
      module
  smul_zero a := by
    change (a • (0 : Ω[A⁄K]),a • (0 : Ω[A⁄K])+L.P a • (0 : Ω[A⁄K]))=(0,0)
    simp
  smul_add a u v := by
    apply Prod.ext
    · change a • (u.1+v.1) = a • u.1+a • v.1; rw [smul_add]
    · change a • (u.2+v.2)+L.P a • (u.1+v.1) = (a • u.2+L.P a • u.1)+(a • v.2+L.P a • v.1)
      rw [smul_add,smul_add]; abel
  add_smul a b v := by
    apply Prod.ext
    · change (a+b) • v.1 = a • v.1+b • v.1; rw [add_smul]
    · change (a+b) • v.2+L.P (a+b) • v.1 = (a • v.2+L.P a • v.1)+(b • v.2+L.P b • v.1)
      rw [add_smul,map_add,add_smul]; abel
  zero_smul v := by
    change ((0 : A) • v.1,(0 : A) • v.2+L.P 0 • v.1)=(0,0)
    simp

private instance jetBase : Module K (Jet L) := Module.compHom (Jet L) (algebraMap K A)
private instance jetTower : IsScalarTower K A (Jet L) :=
  { smul_assoc := fun c a z => by
      change (c • a) • z = (algebraMap K A c) • a • z
      rw [Algebra.smul_def,mul_smul] }

private def jetD : Derivation K A (Jet L) := Derivation.mk'
  { toFun := fun a => (D K A a,D K A (L.P a))
    map_add' := fun a b => Prod.ext (map_add _ _ _) (by
      change D K A (L.P (a+b)) = D K A (L.P a)+D K A (L.P b)
      rw [map_add,map_add])
    map_smul' := fun c a => by
      apply Prod.ext
      · change D K A (c • a) = algebraMap K A c • D K A a
        rw [Algebra.smul_def,Derivation.leibniz,Derivation.map_algebraMap,smul_zero,add_zero]
      · change D K A (L.P (c • a)) =
          algebraMap K A c • D K A (L.P a) + L.P (algebraMap K A c) • D K A a
        rw [Algebra.smul_def,Derivation.leibniz,L.onBase]
        change D K A (algebraMap K A c*L.P a+a*algebraMap K A c′) = _
        rw [map_add,Derivation.leibniz,Derivation.leibniz,Derivation.map_algebraMap,
          Derivation.map_algebraMap,smul_zero,smul_zero,zero_add,add_zero] }
  (fun a b => by
    apply Prod.ext
    · exact (D K A).leibniz a b
    · change D K A (L.P (a*b)) =
        (a • D K A (L.P b)+L.P a • D K A b) + (b • D K A (L.P a)+L.P b • D K A a)
      simp only [Derivation.leibniz,smul_eq_mul,map_add]
      abel)

private theorem jet_first (w : Ω[A⁄K]) : ((jetD L).liftKaehlerDifferential w).1 = w := by
  let u : Jet L →ₗ[A] Ω[A⁄K] :=
    { toFun := Prod.fst
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have h : u.comp (jetD L).liftKaehlerDifferential = LinearMap.id := by
    apply Derivation.liftKaehlerDifferential_unique
    ext a
    change ((jetD L).liftKaehlerDifferential (D K A a)).1 = _
    rw [Derivation.liftKaehlerDifferential_comp_D]
    rfl
  exact LinearMap.congr_fun h w

def lie : Ω[A⁄K] →+ Ω[A⁄K] :=
  AddMonoidHom.snd _ _ |>.comp (jetD L).liftKaehlerDifferential.toAddMonoidHom

theorem lie_D (a : A) : lie L (D K A a)=D K A (L.P a) := by
  change ((jetD L).liftKaehlerDifferential (D K A a)).2=_
  rw [Derivation.liftKaehlerDifferential_comp_D]
  rfl

theorem lie_smul (a : A) (w : Ω[A⁄K]) : lie L (a • w) = a • lie L w + L.P a • w := by
  change ((jetD L).liftKaehlerDifferential (a • w)).2=_
  rw [map_smul]
  change _ + L.P a • ((jetD L).liftKaehlerDifferential w).1=_
  rw [jet_first]
  rfl

/-- The intrinsic Lie connection on relative one-forms associated to the chart lift. -/
def forms : Connection K Ω[A⁄K] where
  deriv := lie L
  leibniz c w := by
    rw [← IsScalarTower.algebraMap_smul A c w,lie_smul,L.onBase,
      IsScalarTower.algebraMap_smul,IsScalarTower.algebraMap_smul,add_comm]

theorem differential_horizontal : L.functions.Horizontal L.forms (D K A).toLinearMap :=
  fun a => (lie_D L a).symm

end Lift
end
end BinomialPowerSums.KaehlerLie
