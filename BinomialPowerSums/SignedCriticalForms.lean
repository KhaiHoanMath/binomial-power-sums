import BinomialPowerSums.SeedClassical
import Mathlib.LinearAlgebra.QuadraticForm.AlgClosed

/-!
# Equivalence of the complex pairings

For alternating forms, enlarge the kernel of their difference by a
rank-one change of coordinates. Given a row x on which they differ,
write C(x,−) = B(x+w,−). A linear functional taking value 1 on x and
nonzero on x+w gives an invertible map sending x to x+w. Choose it
to vanish on all rows already matched. The symmetric case follows by
polarization from the classification of complex quadratic forms.
-/

namespace BinomialPowerSums.SeedGalois.ClassicalForms

open LinearMap Module
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {B C : LinearMap.BilinForm ℂ V}

omit [FiniteDimensional ℂ V] in
private theorem common {A : LinearMap.BilinForm ℂ V} {x y : V} (hx : A x ≠ 0) (hy : A y ≠ 0) :
    ∃ z, A x z ≠ 0 ∧ A y z ≠ 0 := by
  obtain ⟨u,hu⟩ := DFunLike.ne_iff.mp hx
  obtain ⟨v,hv⟩ := DFunLike.ne_iff.mp hy
  change A x u ≠ 0 at hu
  change A y v ≠ 0 at hv
  by_cases h : A x v = 0
  · by_cases k : A y u = 0
    · exact ⟨u+v,by rw [map_add,h,add_zero]; exact hu,by rw [map_add,k,zero_add]; exact hv⟩
    exact ⟨u,hu,k⟩
  exact ⟨v,h,hv⟩

private theorem rank_one_change (p : V →ₗ[ℂ] ℂ) (w : V) (h : 1+p w ≠ 0) :
    ∃ e : V ≃ₗ[ℂ] V, ∀ v, e v = v + p v • w := by
  let f := (LinearMap.id : V →ₗ[ℂ] V) + p.smulRight w
  have hi : Function.Injective f := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    change x + p x • w = 0 at hx
    have ht := congrArg p hx
    rw [map_add,map_smul,smul_eq_mul,map_zero] at ht
    have h0 : p x = 0 := (mul_eq_zero.mp (show (1+p w)*p x = 0 by
      linear_combination ht)).resolve_left h
    simpa only [h0,zero_smul,add_zero] using hx
  exact ⟨f.linearEquivOfInjective hi rfl,fun _ => rfl⟩

private theorem improve (hn : B.Nondegenerate) (ht : C.Nondegenerate)
    (hb : B.IsAlt) (hc : C.IsAlt) (h : C ≠ B) :
    ∃ e : V ≃ₗ[ℂ] V,
      ker (C-B) < ker (C - LinearMap.BilinForm.congr e.symm B) := by
  let A := C-B
  obtain ⟨x,hx⟩ := DFunLike.ne_iff.mp (sub_ne_zero.mpr h)
  change A x ≠ 0 at hx
  let w := (B.toDual hn).symm (A x)
  have hw (v) : B w v = C x v - B x v := LinearMap.BilinForm.apply_toDual_symm_apply _ _
  have he (v) : B (x+w) v = C x v := by
    rw [map_add,LinearMap.add_apply,hw]
    abel
  have hy : A (x+w) ≠ 0 := by
    intro hz
    have hy' : x+w = x := by
      apply (C.toDual ht).injective
      apply LinearMap.ext
      intro v
      have := DFunLike.congr_fun hz v
      change C (x+w) v - B (x+w) v = 0 at this
      exact (sub_eq_zero.mp this).trans (he v)
    exact hx (hy' ▸ hz)
  obtain ⟨z,hxz,hyz⟩ := common hx hy
  let p : V →ₗ[ℂ] ℂ := (A x z)⁻¹ • A.flip z
  have hp (v) : p v = (A x z)⁻¹ * A v z := rfl
  have hp1 : p x = 1 := (hp x).trans (inv_mul_cancel₀ hxz)
  have hpw : 1+p w ≠ 0 := by
    rw [← hp1,← map_add,hp]
    exact mul_ne_zero (inv_ne_zero hxz) hyz
  obtain ⟨e,he'⟩ := rank_one_change p w hpw
  have hker (u) : u ∈ ker (C - LinearMap.BilinForm.congr e.symm B) ↔ ∀ v, C u v = B (e u) (e v) := by
    rw [mem_ker,LinearMap.sub_apply,sub_eq_zero]
    exact LinearMap.ext_iff
  refine ⟨e,?_,?_⟩
  · intro u hu
    have h0 : A u = 0 := hu
    have hpu : p u = 0 := by rw [hp,h0,LinearMap.zero_apply,mul_zero]
    have huw : B u w = 0 := by
      rw [← hb.neg_eq,hw,← hc.neg_eq u x,← hb.neg_eq u x,neg_sub_neg]
      have heq : C u x - B u x = 0 := DFunLike.congr_fun h0 x
      linear_combination heq
    apply (hker u).mpr
    intro v
    rw [he',hpu,zero_smul,add_zero,he',map_add,map_smul,huw,smul_zero,add_zero]
    exact sub_eq_zero.mp (DFunLike.congr_fun h0 v)
  · intro hle
    apply hx
    apply hle
    apply (hker x).mpr
    intro v
    rw [he',hp1,one_smul,he',map_add,map_smul,he]
    have h0 : B (x+w) w = 0 := by
      rw [map_add,LinearMap.add_apply,hb w,add_zero,← hb.neg_eq,hw,hc x,hb x,sub_self,neg_zero]
    rw [h0,smul_zero,add_zero]

theorem alternating (hn : B.Nondegenerate) (ht : C.Nondegenerate)
    (hb : B.IsAlt) (hc : C.IsAlt) :
    ∃ e : V ≃ₗ[ℂ] V, ∀ x y, B (e x) (e y) = C x y := by
  let S := Set.range fun e : V ≃ₗ[ℂ] V => ker (C - LinearMap.BilinForm.congr e.symm B)
  obtain ⟨_,⟨e,rfl⟩,hmax⟩ :=
    (IsNoetherian.wf (R:=ℂ) (M:=V) inferInstance).has_min S (Set.range_nonempty _)
  by_cases h : C = LinearMap.BilinForm.congr e.symm B
  · exact ⟨e,by intro x y; rw [h]; rfl⟩
  obtain ⟨f,hf⟩ := improve (hn.congr e.symm) ht (fun x => hb (e x)) hc h
  exact (hmax _ ⟨f.trans e,rfl⟩ hf).elim

theorem symmetric (hn : B.Nondegenerate) (ht : C.Nondegenerate)
    (hb : B.IsSymm) (hc : C.IsSymm) :
    ∃ e : V ≃ₗ[ℂ] V, ∀ x y, B (e x) (e y) = C x y := by
  have h₁ : (QuadraticMap.associated C.toQuadraticMap).SeparatingLeft := by
    rw [QuadraticMap.associated_left_inverse _ hc.eq]
    exact ht.1
  have h₂ : (QuadraticMap.associated B.toQuadraticMap).SeparatingLeft := by
    rw [QuadraticMap.associated_left_inverse _ hb.eq]
    exact hn.1
  obtain ⟨e⟩ := QuadraticForm.equivalent_of_isAlgClosed C.toQuadraticMap B.toQuadraticMap h₁ h₂
  refine ⟨e.toLinearEquiv,fun x y => ?_⟩
  have he (v) : B (e.toLinearEquiv v) (e.toLinearEquiv v) = C v v := e.map_app v
  have he' := he (x+y)
  simp only [map_add,LinearMap.add_apply,hb.eq (e.toLinearEquiv y) (e.toLinearEquiv x),hc.eq y x] at he'
  linear_combination he'/2 - he x/2 - he y/2

end
end BinomialPowerSums.SeedGalois.ClassicalForms
