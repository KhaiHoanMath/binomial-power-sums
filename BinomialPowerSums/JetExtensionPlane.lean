import BinomialPowerSums.SeedJordanSL
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Normal subgroups of the complex symplectic plane

The proof uses only conjugation of transvections and generation. If a normal
subgroup moves a line, the two corresponding shear families coincide modulo
the subgroup. Comparing the axes `v`, `u` and `2v + u` then supplies the whole
one-parameter group. We also record the centralizer calculation for the
subdirect product argument.
-/

namespace BinomialPowerSums.JetExtension

open SymplecticVectorOrbit SymplecticTransvectionClosure SymplecticTransvectionGeneration
open SeedJordanSL
noncomputable section
set_option maxHeartbeats 600000

variable {W : Type*} [AddCommGroup W] [Module ℂ W]
  (B : LinearMap.BilinForm ℂ W) (ha : B.IsAlt)

theorem shear_mul (v : W) (a b : ℂ) :
    transvection B ha v a * transvection B ha v b = transvection B ha v (a + b) := by
  apply LinearEquiv.ext
  intro x
  change transvection B ha v a (transvection B ha v b x) = _
  rw [transvection_apply,transvection_apply,transvection_apply,map_add,map_smul,ha v,
    smul_zero,add_zero,add_mul,add_smul]
  abel

theorem shear_scale (v : W) (a c : ℂ) :
    transvection B ha (c • v) a = transvection B ha v (a*c*c) := by
  apply LinearEquiv.ext
  intro x
  simp only [transvection_apply,map_smul,LinearMap.smul_apply,smul_eq_mul,smul_smul]
  congr 1
  congr 1
  ring

theorem shear_zero (v : W) : transvection B ha v 0 = 1 := by
  apply LinearEquiv.ext
  intro x
  change transvection B ha v 0 x = x
  rw [transvection_apply, zero_mul, zero_smul, add_zero]

theorem shear_conjugate (hn : B.Nondegenerate) (v w : W) (a b : ℂ)
    (hv : v ≠ 0) (hw : w ≠ 0) (ha' : a ≠ 0) (hb : b ≠ 0) :
    ∃ g : W ≃ₗ[ℂ] W, (∀ x y, B (g x) (g y) = B x y) ∧
      g * transvection B ha v a * g⁻¹ = transvection B ha w b := by
  obtain ⟨c,hc⟩ := IsAlgClosed.exists_pow_nat_eq (b/a) (by decide : 0 < 2)
  have hc' : c ≠ 0 := fun h => (div_ne_zero hb ha') (by rw [← hc,h]; norm_num)
  obtain ⟨g,hg,he⟩ := exists_isometry_sending B ha hn v (c • w) hv (smul_ne_zero hc' hw)
  refine ⟨g,hg,?_⟩
  rw [conjugate_transvection B ha g hg,he,shear_scale, mul_assoc,← pow_two,hc,
    mul_div_cancel₀ _ ha']

abbrev Plane := V ≃ₗ[ℂ] V
abbrev shear := transvection area SeedJordanSL.alternating

theorem expansion (x y z : V) : area x z • y = area y z • x + area x y • z := by
  funext i
  fin_cases i <;> simp only [area_apply,Pi.smul_apply,Pi.add_apply,smul_eq_mul,
    Fin.zero_eta,Fin.reduceFinMk] <;> ring

def Scalar (g : Plane) : Prop := ∃ c : ℂ, ∀ x, g x = c • x

theorem scalar_iff (g : Plane) : Scalar g ↔ ∀ x, area x (g x) = 0 := by
  constructor
  · rintro ⟨c,hc⟩ x
    rw [hc,map_smul,SeedJordanSL.alternating x,smul_zero]
  · intro h
    let e : V := ![1,0]
    let f : V := ![0,1]
    have hv := h e
    have hw := h f
    have huv := h (e+f)
    rw [map_add g] at huv
    simp [e,f,area_apply] at hv hw huv
    have he : g e = (g e 0) • e := by
      funext i
      fin_cases i <;> simp [e,hv]
    have hf : g f = (g e 0) • f := by
      funext i
      fin_cases i <;> simp [e,f,hw,hv] at *
      linear_combination huv
    refine ⟨g e 0, fun x => ?_⟩
    have hdecomp : x = x 0 • e + x 1 • f := by
      funext i
      fin_cases i <;> simp [e,f]
    conv_lhs => rw [hdecomp]
    rw [map_add,map_smul,map_smul,he,hf,smul_comm (x 0),smul_comm (x 1),← smul_add,
      ← hdecomp]
    simp [e]

theorem Scalar.commute {g : Plane} (h : Scalar g) (f : Plane) : Commute g f := by
  obtain ⟨c,hc⟩ := h
  apply LinearEquiv.ext
  intro x
  change g (f x) = f (g x)
  rw [hc,hc,map_smul]

theorem Scalar.mul_self {g : Plane} (h : Scalar g)
    (hg : ∀ x y, area (g x) (g y) = area x y) : g * g = 1 := by
  obtain ⟨c,hc⟩ := h
  have he := hg ![1,0] ![0,1]
  rw [hc,hc,map_smul,map_smul,LinearMap.smul_apply] at he
  simp [area_apply] at he
  apply LinearEquiv.ext
  intro x
  change g (g x) = x
  rw [hc,hc,smul_smul,he,one_smul]

theorem commute_of_nonscalar {g a b : Plane} (hg : ¬ Scalar g)
    (ha : Commute a g) (hb : Commute b g) : Commute a b := by
  rw [scalar_iff] at hg
  push Not at hg
  obtain ⟨x,hx⟩ := hg
  have he (f : Plane) (hf : Commute f g) (y : V) :
      f (g y) = g (f y) := DFunLike.congr_fun hf.eq y
  have hspan (y : V) : ∃ c d : ℂ, y = c • x + d • g x := by
    refine ⟨(area x (g x))⁻¹ * area y (g x), (area x (g x))⁻¹ * area x y, ?_⟩
    rw [mul_smul,mul_smul,← smul_add,← expansion,inv_smul_smul₀ hx]
  obtain ⟨c,d,hc⟩ := hspan (a x)
  obtain ⟨e,f,he'⟩ := hspan (b x)
  have heq : a (b x) = b (a x) := by
    rw [hc,he',map_add,map_smul,map_smul,he a ha, hc, map_add b,map_smul b,map_smul b,
      he b hb, he']
    simp only [map_add,map_smul,smul_add,smul_smul]
    simp only [mul_comm c e,mul_comm d e,mul_comm c f,mul_comm d f]
    abel
  apply LinearEquiv.ext
  intro y
  change a (b y) = b (a y)
  obtain ⟨s,t,hy⟩ := hspan y
  rw [hy,map_add,map_smul,map_smul,he b hb,map_add a,map_smul a,map_smul a,
    he a ha,heq,map_add a,map_smul a,map_smul a,he a ha,map_add b,map_smul b,map_smul b,
    he b hb]


theorem normal_plane (K : Subgroup Plane)
    (hn : ∀ g : Plane, (∀ x y, area (g x) (g y) = area x y) →
      ∀ k ∈ K, g * k * g⁻¹ ∈ K)
    (hp : ∀ k ∈ K, ∀ x y, area (k x) (k y) = area x y)
    (k : Plane) (hk : k ∈ K) (hs : ¬ Scalar k)
    (g : Plane) (hg : ∀ x y, area (g x) (g y) = area x y) : g ∈ K := by
  rw [scalar_iff] at hs
  push Not at hs
  obtain ⟨v,hv⟩ := hs
  let u := k v
  have hu : area u v ≠ 0 := by
    rw [← SeedJordanSL.alternating.neg_eq v u]
    exact neg_ne_zero.mpr hv
  let R (v w : V) := ∀ t : ℂ, shear v t * (shear w t)⁻¹ ∈ K
  have hsym {v w : V} (h : R v w) : R w v := fun t => by
    simpa only [mul_inv_rev,inv_inv] using K.inv_mem (h t)
  have htrans {v w z : V} (h : R v w) (h' : R w z) : R v z := fun t => by
    simpa only [mul_assoc, inv_mul_cancel_left] using K.mul_mem (h t) (h' t)
  have hstep {v w : V} (h : R v w) (hne : area w v ≠ 0) (c : ℂ) :
      R (v + c • w) w := by
    intro t
    let e := shear w (c / area w v)
    have he := transvection_preserves area SeedJordanSL.alternating w (c / area w v)
    have h' := hn e he _ (h t)
    have hv' : e v = v + c • w := by
      change transvection _ _ _ _ _ = _
      rw [transvection_apply,div_mul_cancel₀ _ hne]
    have hw : e w = w := by
      change transvection _ _ _ _ _ = _
      rw [transvection_apply,SeedJordanSL.alternating w,mul_zero,zero_smul,add_zero]
    rw [show e * (shear v t * (shear w t)⁻¹) * e⁻¹ =
      (e * shear v t * e⁻¹) * (e * shear w t * e⁻¹)⁻¹ by group,
      conjugate_transvection area SeedJordanSL.alternating e he,
      conjugate_transvection area SeedJordanSL.alternating e he,hv',hw] at h'
    exact h'
  have huv : R u v := by
    intro t
    have h := K.mul_mem hk (hn (shear v t)
      (transvection_preserves area SeedJordanSL.alternating _ _) _ (K.inv_mem hk))
    rw [← mul_assoc,← mul_assoc,conjugate_transvection area SeedJordanSL.alternating k
      (hp k hk)] at h
    exact h
  have hd : R ((2:ℂ) • v) v := by
    have h₁ := hstep huv hv 2
    have h₂ := hstep (hsym huv) hu ((2:ℂ)⁻¹)
    have h₃ : R ((2:ℂ) • (v + (2:ℂ)⁻¹ • u)) ((2:ℂ) • u) := by
      intro t
      simp only [shear,shear_scale]
      exact h₂ _
    rw [smul_add,smul_inv_smul₀ (by norm_num : (2:ℂ) ≠ 0),add_comm] at h₃
    have h₄ : R ((2:ℂ) • u) ((2:ℂ) • v) := by
      intro t
      simp only [shear,shear_scale]
      exact huv _
    exact htrans (hsym (htrans h₃ h₄)) h₁
  have hall (t : ℂ) : shear v t ∈ K := by
    have h := hd (t/3)
    have hinv : (shear v (t/3))⁻¹ = shear v (-(t/3)) := by
      apply inv_eq_of_mul_eq_one_right
      rw [shear,shear_mul,add_neg_cancel,shear_zero]
    rw [hinv,shear,shear_scale,shear_mul,show t/3*2*2 + -(t/3) = t by ring] at h
    exact h
  refine isometry_mem area SeedJordanSL.alternating nondegenerate K (fun w t => ?_) g hg
  by_cases hw : w = 0
  · subst w
    exact zero_axis _ _ _ t
  by_cases ht : t = 0
  · rw [ht,shear_zero]; exact K.one_mem
  have hv' : v ≠ 0 := by
    intro e
    exact hv (by rw [e];simp)
  obtain ⟨e,he,heq⟩ := shear_conjugate area SeedJordanSL.alternating nondegenerate
    v w 1 t hv' hw one_ne_zero ht
  rw [← heq]
  exact hn e he _ (hall _)

end
end BinomialPowerSums.JetExtension
