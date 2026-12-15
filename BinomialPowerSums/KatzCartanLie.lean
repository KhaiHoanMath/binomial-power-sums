import BinomialPowerSums.KaehlerLieDerivative
import BinomialPowerSums.DeRhamChangeOfBaseField

/-! # Lie differentiation in all exterior degrees

A connection on a module induces a connection on each exterior power.
The pair consisting of a wedge and the sum of its slot derivatives is
alternating and multilinear for the triangular scalar action on first jets.
This construction works for modules with relations, in every characteristic.
Applied to relative Kähler forms it commutes with the de Rham differential.
-/

namespace BinomialPowerSums.KaehlerLie
open KaehlerDifferential UniversalExterior ProductLogResidue.SplitLaurent
open scoped KaehlerDifferential ExteriorAlgebra Differential
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace ExteriorConnection
variable {A M N : Type*} [CommRing A] [AddCommGroup M] [Module A M]
    [AddCommGroup N] [Module A N] (P : Derivation ℤ A A)
    (T : M →+ M) (hT : ∀ a : A, ∀ x, T (a • x) = a • T x + P a • x)

private def Jet (_P : Derivation ℤ A A) (N : Type*) := N × N

private instance jetAdd : AddCommGroup (Jet P N) :=
  inferInstanceAs (AddCommGroup (N × N))

private instance jetModule : Module A (Jet P N) where
  smul a z := (a • z.1, a • z.2 + P a • z.1)
  one_smul z := by
    obtain ⟨v,w⟩ := z
    change (1 • v,1 • w + P 1 • v) = (v,w)
    simp
  mul_smul a b z := by
    apply Prod.ext
    · change (a*b) • z.1 = a • b • z.1
      rw [mul_smul]
    · change (a*b) • z.2 + P (a*b) • z.1 =
          a • (b • z.2 + P b • z.1) + P a • (b • z.1)
      rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul]
      module
  smul_zero a := by
    change (a • (0 : N),a • (0 : N) + P a • (0 : N)) = (0,0)
    simp
  smul_add a u v := by
    apply Prod.ext
    · change a • (u.1+v.1) = a • u.1+a • v.1
      rw [smul_add]
    · change a • (u.2+v.2) + P a • (u.1+v.1) = (a • u.2+P a • u.1)+(a • v.2+P a • v.1)
      rw [smul_add,smul_add]
      abel
  add_smul a b v := by
    apply Prod.ext
    · change (a+b) • v.1 = a • v.1+b • v.1
      rw [add_smul]
    · change (a+b) • v.2 + P (a+b) • v.1 = (a • v.2+P a • v.1)+(b • v.2+P b • v.1)
      rw [add_smul,map_add,add_smul]
      abel
  zero_smul v := by
    change ((0 : A) • v.1,(0 : A) • v.2+P 0 • v.1) = (0,0)
    simp

open Function Finset

variable {ι : Type*} [Fintype ι] [d : DecidableEq ι] (W : M [⋀^ι]→ₗ[A] N)

private def slots (v : ι → M) : N := ∑ j, W (update v j (T (v j)))

private theorem slots_add (v : ι → M) (i : ι) (x y : M) :
    slots T W (update v i (x+y)) =
      slots T W (update v i x) + slots T W (update v i y) := by
  unfold slots
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  by_cases h : i = j
  · subst j
    simp only [update_self,update_idem,map_add,W.map_update_add]
  · simp only [update_of_ne (Ne.symm h),update_comm h,W.map_update_add]

include hT in
private theorem slots_smul (v : ι → M) (i : ι) (a : A) (x : M) :
    slots T W (update v i (a • x)) =
      a • slots T W (update v i x) + P a • W (update v i x) := by
  unfold slots
  rw [smul_sum,← sum_erase_add _ _ (mem_univ i),← sum_erase_add _ _ (mem_univ i),add_assoc]
  congr 1
  · apply sum_congr rfl
    intro j hj
    have h : i ≠ j := (ne_of_mem_erase hj).symm
    simp only [update_of_ne h.symm,update_comm h,W.map_update_smul]
  · simp only [update_self,update_idem,hT,W.map_update_add,W.map_update_smul]

private theorem slots_alt (v : ι → M) (i j : ι) (he : v i = v j) (h : i ≠ j) :
    slots T W v = 0 := by
  unfold slots
  rw [← sum_erase_add _ _ (mem_univ i),
    sum_eq_single_of_mem j (mem_erase.mpr ⟨h.symm,mem_univ j⟩)]
  · have hs : update v i (T (v i)) ∘ Equiv.swap i j = update v j (T (v j)) := by
      funext k
      by_cases hi : k = i
      · subst k
        simp [update_of_ne h,update_of_ne h.symm,he]
      by_cases hj : k = j
      · subst k
        simp [he]
      rw [comp_apply,Equiv.swap_apply_of_ne_of_ne hi hj,update_of_ne hi,update_of_ne hj]
    rw [← hs,W.map_swap_add _ h]
  · intro k hk hkj
    apply W.map_eq_zero_of_eq _ _ h
    rw [update_of_ne (ne_of_mem_erase hk).symm,update_of_ne hkj.symm,he]

private def jetWedge : M [⋀^ι]→ₗ[A] Jet P N where
  toFun v := (W v, slots T W v)
  map_update_add' := by
    intro d' v i x y
    cases Subsingleton.elim d' d
    exact Prod.ext (W.map_update_add v i x y) (slots_add T W v i x y)
  map_update_smul' := by
    intro d' v i a x
    cases Subsingleton.elim d' d
    exact Prod.ext (W.map_update_smul v i a x) (slots_smul P T hT W v i a x)
  map_eq_zero_of_eq' v i j he h :=
    Prod.ext (W.map_eq_zero_of_eq v he h) (slots_alt T W v i j he h)

variable (n : ℕ)

private def jetMap : (⋀[A]^n M) →ₗ[A] Jet P (⋀[A]^n M) :=
  exteriorPower.alternatingMapLinearEquiv (jetWedge P T hT (exteriorPower.ιMulti A n))

private theorem jetMap_first (x : ⋀[A]^n M) : (jetMap P T hT n x).1 = x := by
  let π : Jet P (⋀[A]^n M) →ₗ[A] (⋀[A]^n M) :=
    { toFun := Prod.fst, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have h : π.comp (jetMap P T hT n) = LinearMap.id := by
    apply exteriorPower.linearMap_ext
    apply AlternatingMap.ext
    intro v
    change (jetMap P T hT n (exteriorPower.ιMulti A n v)).1 = _
    rw [jetMap,exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
    rfl
  exact LinearMap.congr_fun h x

/-- The induced additive operator on an exterior power. -/
def induced : (⋀[A]^n M) →+ (⋀[A]^n M) :=
  (AddMonoidHom.snd _ _).comp (jetMap P T hT n).toAddMonoidHom

theorem induced_smul (a : A) (x : ⋀[A]^n M) :
    induced P T hT n (a • x) = P a • x + a • induced P T hT n x := by
  change (jetMap P T hT n (a • x)).2 = _
  rw [map_smul,add_comm]
  change _ + P a • (jetMap P T hT n x).1 = _
  rw [jetMap_first]
  rfl

theorem induced_wedge (v : Fin n → M) :
    induced P T hT n (exteriorPower.ιMulti A n v) =
      ∑ i, exteriorPower.ιMulti A n (update v i (T (v i))) := by
  change (jetMap P T hT n (exteriorPower.ιMulti A n v)).2 = _
  rw [jetMap,exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  rfl

end ExteriorConnection

namespace Lift
universe u
variable {K A : Type u} [Field K] [Differential K] [CommRing A] [Algebra K A] (L : Lift K A)

/-- Lie derivative of a lift on the actual relative Kähler exterior powers. -/
def liePower (n : ℕ) : (⋀[A]^n Ω[A⁄K]) →+ (⋀[A]^n Ω[A⁄K]) :=
  ExteriorConnection.induced L.P L.lie L.lie_smul n

theorem liePower_smul (n : ℕ) (a : A) (x : ⋀[A]^n Ω[A⁄K]) :
    L.liePower n (a • x) = L.P a • x + a • L.liePower n x :=
  ExteriorConnection.induced_smul L.P L.lie L.lie_smul n a x

theorem liePower_exactWedge {n : ℕ} (v : Fin n → A) :
    L.liePower n (exactWedge K v) =
      ∑ i, exactWedge K (Function.update v i (L.P (v i))) := by
  change ExteriorConnection.induced L.P L.lie L.lie_smul n
    (exteriorPower.ιMulti A n (D K A ∘ v)) = _
  rw [ExteriorConnection.induced_wedge]
  apply Finset.sum_congr rfl
  intro i _
  rw [Function.comp_apply,L.lie_D,← Function.comp_update]
  rfl

theorem liePower_generator {n : ℕ} (a : A) (v : Fin n → A) :
    L.liePower n (a • exactWedge K v) =
      L.P a • exactWedge K v + ∑ i, a • exactWedge K (Function.update v i (L.P (v i))) := by
  rw [L.liePower_smul,L.liePower_exactWedge,Finset.smul_sum]

/-- The induced Lie derivative is a chain map of additive groups. -/
theorem liePower_d (n : ℕ) (x : ⋀[A]^n Ω[A⁄K]) :
    L.liePower (n+1) (deRhamDifferential (A := K) n x) =
      deRhamDifferential (A := K) n (L.liePower n x) := by
  let d := (deRhamDifferential (A := K) (B := A) n).toAddMonoidHom
  suffices (L.liePower (n+1)).comp d = d.comp (L.liePower n) from
    DFunLike.congr_fun this x
  apply ext_on_exact_generators
  intro a v
  change L.liePower (n+1) (deRhamDifferential (A := K) n (a • exactWedge K v)) =
    deRhamDifferential (A := K) n (L.liePower n (a • exactWedge K v))
  rw [d_exactWedge,L.liePower_exactWedge,Fin.sum_univ_succ,L.liePower_generator,
    map_add,map_sum]
  simp only [Fin.cons_zero,Fin.cons_succ,Fin.update_cons_zero,d_exactWedge,Fin.cons_update]

/-- Compatibility with a restriction on which the two lifts coincide. -/
theorem liePower_natural {B : Type u} [CommRing B] [Algebra K B]
    (L' : Lift K B) (f : A →ₐ[K] B) (hf : ∀ a, f (L.P a) = L'.P (f a))
    (n : ℕ) (x : ⋀[A]^n Ω[A⁄K]) :
    pullForm f n (L.liePower n x) = L'.liePower n (pullForm f n x) := by
  let g := (pullForm f n).toAddMonoidHom
  suffices g.comp (L.liePower n) = (L'.liePower n).comp g from DFunLike.congr_fun this x
  apply ext_on_exact_generators
  intro a v
  change pullForm f n (L.liePower n (a • exactWedge K v)) =
    L'.liePower n (pullForm f n (a • exactWedge K v))
  rw [L.liePower_generator,map_add,map_sum,pull_exactWedge,pull_exactWedge,L'.liePower_generator]
  simp only [pull_exactWedge,Function.comp_update,hf,Function.comp_apply]

/-- Connection on the full exterior power, including degree zero. -/
def powerConnection (n : ℕ) : PeriodSubquotient.Connection K (⋀[A]^n Ω[A⁄K]) where
  deriv := L.liePower n
  leibniz c x := by
    rw [← IsScalarTower.algebraMap_smul A c x,L.liePower_smul,L.onBase,
      IsScalarTower.algebraMap_smul,IsScalarTower.algebraMap_smul]

end Lift
end
end BinomialPowerSums.KaehlerLie
