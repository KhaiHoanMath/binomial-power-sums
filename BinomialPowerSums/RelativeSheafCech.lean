import BinomialPowerSums.RelativeWedgeCech
import BinomialPowerSums.AffineBasicOpenForms
import BinomialPowerSums.AffineCechDeRham
import BinomialPowerSums.AffineSheafConnection

/-! # Čech–de Rham totalization for the sheaf of relative forms

The Čech differential uses actual restrictions in the sheaf of relative
forms. Its vertical differential is the exterior derivative on each open.
The signed total complex includes the column of global relative forms as
its augmentation.
-/

namespace BinomialPowerSums.RelativeSheafCech

open AffineRegular AffineCech RelativeTopDeRham RelativeFormFaces
open AlgebraicGeometry TopologicalSpace CategoryTheory Opposite
open scoped Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {K ι : Type*} [Field K] {t c : ℕ}
variable (B : MvPolynomial (Index t c) K) (f : ι → OpenRing B)

private abbrev axisIndex (j : Fin c) : Fin (t+c) := (finSumFinEquiv : Index t c ≃ _) (.inr j)
private abbrev axisCoordinate (j : Fin c) := coordinate B (.inr j)
private abbrev delta (i : Fin (t+c)) :=
  RelativePeriodAlgebra.fiberDerivative (polarPolynomial B) (finSumFinEquiv.symm i)

/-- Relative sheaf sections in exterior degree q on intersections of tuple length p. -/
abbrev Row (p q : ℕ) := (s : Fin p → ι) →
  sectionModule K (axisIndex (t := t)) (axisCoordinate B) q (chart f s)

/-- Include relative section arrays in the ordinary Čech–de Rham row. -/
def forget (p q : ℕ) : Row B f p q →+ Forms f (t+c) p q where
  toFun a w s := (a s).1 w
  map_zero' := rfl
  map_add' _ _ := rfl

theorem forget_injective (p q : ℕ) : Function.Injective (forget B f p q) :=
  fun _ _ h => funext fun s => Subtype.ext <| funext fun w => congrFun (congrFun h w) s

/-- The alternating Čech differential of the relative form sheaf. -/
def h (p q : ℕ) : Row B f p q →+ Row B f (p+1) q where
  toFun a s := ∑ i : Fin (p+1), (-1 : ℤ)^i.val •
    moduleRestriction (axisIndex (t := t)) (axisCoordinate B) q (homOfLE (chart_le_delete f s i)) (a (i.removeNth s))
  map_zero' := by funext s; simp
  map_add' a b := by funext s; simp [smul_add,Finset.sum_add_distrib]

theorem forget_h (p q : ℕ) (a : Row B f p q) :
    forget B f (p+1) q (h B f p q a) = horizontal f p q (forget B f p q a) := by
  funext w s
  rw [show horizontal f p q (forget B f p q a) w s = sectionD f _ s from rfl, sectionD_zsmul]
  change ((∑ i : Fin (p+1), (-1 : ℤ)^i.val • _) : sectionModule K _ _ q _).1 w = _
  rw [Submodule.coe_sum, Finset.sum_apply]
  rfl

/-- Exterior differentiation of sections of the relative form sheaf. -/
def v (p q : ℕ) : Row B f p q →+ Row B f p (q+1) where
  toFun a s := moduleD (delta B) (axisIndex (t := t)) (axisCoordinate B)
    (frame_tangent_coordinate B finSumFinEquiv) q (chart f s) (a s)
  map_zero' := by funext s; exact map_zero _
  map_add' _ _ := by funext s; exact map_add _ _ _

theorem forget_v (p q : ℕ) (a : Row B f p q) :
    forget B f p (q+1) (v B f p q a) = vertical f (delta B) p q (forget B f p q a) := rfl

theorem h_squared [Fintype ι] (p q : ℕ) (a : Row B f p q) :
    h B f (p+1) q (h B f p q a) = 0 := by
  apply forget_injective B f
  rw [forget_h,forget_h,horizontal_sq,map_zero]

theorem v_squared (p q : ℕ) (a : Row B f p q) :
    v B f p (q+1) (v B f p q a) = 0 := by
  apply forget_injective B f
  rw [forget_v,forget_v,vertical_sq f (delta B)
    (fun i j => RelativePeriodAlgebra.fiber_fiber_commute _ _ _),map_zero]

theorem h_v (p q : ℕ) (a : Row B f p q) :
    v B f (p+1) q (h B f p q a) = h B f p (q+1) (v B f p q a) := by
  apply forget_injective B f
  rw [forget_v,forget_h,forget_h,forget_v,horizontal_vertical]

def signedV (p q : ℕ) : Row B f p q →+ Row B f p (q+1) := ((-1 : ℤ)^p) • v B f p q

/-- On a distinguished intersection, local membership in the facet ideals
is equivalent to the coordinate divisibility criterion in its section ring. -/
theorem chart_mem_iff {p q : ℕ} (s : Fin p → ι)
    (w : CoordinateForm (t+c) q (Sections (chart f s))) :
    w ∈ sectionModule K (axisIndex (t := t)) (axisCoordinate B) q (chart f s) ↔
      w ∈ relativeWedgeModule B (Sections (chart f s)) q :=
  mem_sectionModule_basicOpen_iff (K := K) (denominator f s) _ _ w

/-- Every relative sheaf Čech cocycle on a finite standard cover is a relative
coboundary, in every exterior degree. -/
theorem row_exact [Fintype ι] (cover : (⨆ i, PrimeSpectrum.basicOpen (f i)) = ⊤)
    (p q : ℕ) (a : Row B f (p+1) q) (ha : h B f (p+1) q a = 0) :
    ∃ b : Row B f p q, h B f p q b = a := by
  let a' : WedgeCochain B f q (p+1) := fun s => ⟨(a s).1,(chart_mem_iff B f s _).mp (a s).2⟩
  have hc (w : Fin q ↪o Fin (t+c)) : sectionD f (fun s => (a' s).1 w) = 0 := by
    change horizontal f (p+1) q (forget B f (p+1) q a) w = 0
    rw [← forget_h,ha,map_zero]
    rfl
  obtain ⟨b,hb⟩ := relative_section_cocycle_is_boundary B f cover a' hc
  refine ⟨fun s => ⟨(b s).1,(chart_mem_iff B f s _).mpr (b s).2⟩, ?_⟩
  apply forget_injective B f
  rw [forget_h]
  exact funext hb

set_option maxHeartbeats 1000000 in
/-- The comparison cone between global relative forms and their Čech–de Rham
total on a finite standard cover is exact, using the actual sheaf restrictions
and exterior differential throughout. -/
theorem augmented_total_exact [Fintype ι] (cover : (⨆ i, PrimeSpectrum.basicOpen (f i)) = ⊤)
    (n q : ℕ) (x : CechTotal.Diagonal (Row B f) (n+1) q)
    (hx : CechTotal.d (Row B f) (h B f) (signedV B f) (n+1) q x = 0) :
    ∃ b, CechTotal.d (Row B f) (h B f) (signedV B f) n q b = x := by
  apply CechTotal.cocycle_is_boundary (Row B f) _ _ (h_squared B f) _ _ _ (row_exact B f cover) n q x hx
  · intro p q a
    simp only [signedV,AddMonoidHom.zsmul_apply,map_zsmul,v_squared,smul_zero]
  · intro p q a
    change (-1 : ℤ)^(p+1) • v B f (p+1) q (h B f p q a) +
      h B f p (q+1) (((-1 : ℤ)^p) • v B f p q a) = 0
    rw [map_zsmul,h_v,pow_succ,mul_neg_one,neg_smul,neg_add_cancel]
  · intro q a b eq
    apply forget_injective B f
    funext w
    apply augmentation_injective f cover
    have e := congrArg (forget B f 1 q) eq
    rw [forget_h,forget_h] at e
    exact congrFun e w

section Parameter

variable [Differential K]

/-- The coefficient parameter connection on the relative forms on all
intersections of a fixed Čech degree. -/
def rowConnection (p q : ℕ) : PeriodSubquotient.Connection K (Row B f p q) where
  deriv :=
    { toFun := fun a s => (chartSectionConnection B finSumFinEquiv q (chart f s)).deriv (a s)
      map_zero' := funext fun s => map_zero (chartSectionConnection B finSumFinEquiv q (chart f s)).deriv
      map_add' := fun a b => funext fun s => map_add _ (a s) (b s) }
  leibniz := fun z a => funext fun s => (chartSectionConnection B finSumFinEquiv q (chart f s)).leibniz z (a s)

private theorem forget_connection (p q : ℕ) (a : Row B f p q) :
    forget B f p q ((rowConnection B f p q).deriv a) =
      parameter f (RelativePeriodAlgebra.parameterDerivative (polarPolynomial B)) p q (forget B f p q a) := rfl

theorem rowConnection_h (p q : ℕ) (a : Row B f p q) :
    (rowConnection B f (p+1) q).deriv (h B f p q a) = h B f p q ((rowConnection B f p q).deriv a) := by
  apply forget_injective B f
  rw [forget_connection,forget_h,forget_h,forget_connection,parameter_horizontal]

theorem rowConnection_v (p q : ℕ) (a : Row B f p q) :
    (rowConnection B f p (q+1)).deriv (v B f p q a) = v B f p q ((rowConnection B f p q).deriv a) := by
  apply forget_injective B f
  rw [forget_connection,forget_v,forget_v,forget_connection,parameter_vertical]
  intro i
  exact RelativePeriodAlgebra.parameter_fiber_commute _ _

/-- Parameter differentiation on the diagonals of the augmented total. -/
def totalParameter : (n q : ℕ) →
    CechTotal.Diagonal (Row B f) n q →+ CechTotal.Diagonal (Row B f) n q
  | 0, q => (rowConnection B f 0 q).deriv
  | n+1, q => ((rowConnection B f (n+1) q).deriv.comp (AddMonoidHom.fst ..)).prod
      ((totalParameter n (q+1)).comp (AddMonoidHom.snd ..))

private theorem totalParameter_top (n q : ℕ) (a : Row B f n q) :
    totalParameter B f n q (CechTotal.top (Row B f) n q a) =
      CechTotal.top (Row B f) n q ((rowConnection B f n q).deriv a) := by
  cases n with
  | zero => rfl
  | succ n =>
    change (_,totalParameter B f n (q+1) 0) = (_,0)
    rw [map_zero]
    rfl

/-- The augmented Čech–de Rham total differential commutes with the parameter
connection, in all degrees. -/
theorem totalParameter_d (n q : ℕ) (x : CechTotal.Diagonal (Row B f) n q) :
    totalParameter B f (n+1) q (CechTotal.d (Row B f) (h B f) (signedV B f) n q x) =
      CechTotal.d (Row B f) (h B f) (signedV B f) n q (totalParameter B f n q x) := by
  have hs (p q : ℕ) (a : Row B f p q) :
      (rowConnection B f p (q+1)).deriv (signedV B f p q a) =
        signedV B f p q ((rowConnection B f p q).deriv a) := by
    simp only [signedV,AddMonoidHom.zsmul_apply,map_zsmul,rowConnection_v]
  induction n generalizing q with
  | zero => exact Prod.ext (rowConnection_h B f 0 q x) (hs 0 q x)
  | succ n ih =>
    obtain ⟨a,x⟩ := x
    apply Prod.ext (rowConnection_h B f (n+1) q a)
    change totalParameter B f (n+1) (q+1)
      (CechTotal.top _ (n+1) (q+1) (signedV B f (n+1) q a) + CechTotal.d _ _ _ n (q+1) x) = _
    rw [map_add,totalParameter_top,hs,ih]
    rfl

end Parameter

end

end BinomialPowerSums.RelativeSheafCech
