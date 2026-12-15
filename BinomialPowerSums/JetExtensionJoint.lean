import BinomialPowerSums.JetExtensionPlane

/-!
# Separation of symplectic actions in different dimensions

A group surjecting onto a complex symplectic group of dimension greater
than two and onto the determinant-one plane group surjects onto their
product. The proof is abstract group theory, without connectedness or
algebraicity hypotheses. In the higher-dimensional factor any two axes
have a common orthogonal axis. In the plane the centralizer of a
nonscalar element is abelian.
-/

namespace BinomialPowerSums.JetExtension

open SymplecticVectorOrbit SymplecticTransvectionClosure SymplecticTransvectionGeneration
open SeedJordanSL
noncomputable section
set_option maxHeartbeats 800000

variable {W G : Type*} [AddCommGroup W] [Module ℂ W] [Group G]
  (B : LinearMap.BilinForm ℂ W) (ha : B.IsAlt) (hn : B.Nondegenerate)
  (p : G →* (W ≃ₗ[ℂ] W)) (q : G →* Plane)
  (hp : ∀ g : G, ∀ x y, B (p g x) (p g y) = B x y)
  (hq : ∀ g : G, ∀ x y, area (q g x) (q g y) = area x y)
  (hP : ∀ e : W ≃ₗ[ℂ] W, (∀ x y, B (e x) (e y) = B x y) → ∃ g : G, p g = e)
  (hQ : ∀ e : Plane, (∀ x y, area (e x) (e y) = area x y) → ∃ g : G, q g = e)
  (hc : ∀ k : G, p k = 1 → Scalar (q k))

include hc in
private theorem commute_lifts (x y : G) (h : p x = p y) (f : Plane)
    (he : Commute (q x) f) : Commute (q y) f := by
  have h' := (hc (y * x⁻¹) (by rw [map_mul,map_inv,h,mul_inv_cancel])).commute f
  simpa only [map_mul,map_inv,mul_assoc,inv_mul_cancel,mul_one] using h'.mul_left he

include hc hq in
private theorem commute_sq (x y : G) (h : Commute (p x) (p y)) :
    Commute (q x) (q (y*y)) := by
  let k := x*y*x⁻¹*y⁻¹
  have he : p k = 1 := by
    simp only [k,map_mul,map_inv,h.eq]
    group
  have hh := hc k he
  have hk := hh.mul_self (hq k)
  have h' : q x * q y = q k * q y * q x := by
    simp only [k,map_mul,map_inv]
    group
  change q x * q (y*y) = q (y*y) * q x
  rw [map_mul,← mul_assoc,h',mul_assoc _ (q x),h',
    mul_assoc (q k) (q y) (q k * q y * q x), ← mul_assoc (q y),
    ← mul_assoc (q y) (q k) (q y), ← (hh.commute (q y)).eq]
  calc
    _ = q k * q k * (q y * q y * q x) := by group
    _ = _ := by rw [hk,one_mul]

include hc hq hP in
private theorem commute_shears (v w : W) (a b : ℂ) (x y : G)
    (hx : p x = transvection B ha v a) (hy : p y = transvection B ha w b)
    (hvw : B v w = 0) : Commute (q x) (q y) := by
  obtain ⟨z,hz⟩ := hP _ (transvection_preserves B ha w (b/2))
  have h : Commute (p x) (p z) := by
    change p x * p z = p z * p x
    rw [hx,hz]
    apply mul_right_cancel (b := (p z)⁻¹)
    rw [hz, mul_inv_cancel_right,conjugate_transvection _ _
      _ (transvection_preserves B ha w _),transvection_apply,← ha.neg_eq v w,hvw]
    simp
  have he : p (z*z) = p y := by rw [map_mul,hz,hy,shear_mul,add_halves]
  exact (commute_lifts p q hc _ _ he _ (commute_sq p q hq hc x z h).symm).symm

variable [FiniteDimensional ℂ W]

include hn hp hc in
private theorem commute_all (f : Plane)
    (h : ∀ v : W, ∀ t : ℂ, ∃ g : G, p g = transvection B ha v t ∧ Commute (q g) f)
    (x : G) : Commute (q x) f := by
  let S := (Subgroup.centralizer ({f} : Set Plane)).comap q
  have hs : ∀ v : W, Axis B ha (S.map p) v := by
    intro v t
    obtain ⟨g,hg,he⟩ := h v t
    exact ⟨g,fun y hy => by
      rw [Set.mem_singleton_iff.mp hy]
      exact he.symm.eq,hg⟩
  obtain ⟨g,hg,he⟩ := isometry_mem B ha hn (S.map p) hs (p x) (hp x)
  exact commute_lifts p q hc _ _ he _ (show Commute f (q g) from
    hg f (Set.mem_singleton _)).symm

omit [FiniteDimensional ℂ W] in
private theorem common_axis (hd : 2 < Module.finrank ℂ W) (v w : W) :
    ∃ u : W, u ≠ 0 ∧ B v u = 0 ∧ B w u = 0 := by
  let L := (B v).prod (B w)
  have h : LinearMap.ker L ≠ ⊥ := by
    rw [Ne, LinearMap.ker_eq_bot]
    intro hi
    apply hd.not_ge
    simpa using LinearMap.finrank_le_finrank_of_injective hi
  obtain ⟨u,hu,hu'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  have he : (B v u, B w u) = (0,0) := LinearMap.mem_ker.mp hu
  exact ⟨u,hu', (Prod.mk.inj he).1,(Prod.mk.inj he).2⟩

include hQ in
private theorem noncommute : ¬ ∀ x y : G, Commute (q x) (q y) := by
  intro h
  obtain ⟨x,hx⟩ := hQ _ (transvection_preserves area SeedJordanSL.alternating ![1,0] 1)
  obtain ⟨y,hy⟩ := hQ _ (transvection_preserves area SeedJordanSL.alternating ![0,1] 1)
  have he := (h x y).eq
  rw [hx,hy] at he
  have hf := congrArg (fun g : Plane => g ![1,0] 0) he
  norm_num [LinearEquiv.mul_apply,transvection_apply,area_apply] at hf

include hp hn hP hQ hc in
private theorem nonscalar_axis {v : W} (hv : v ≠ 0) :
    ∃ g : G, ∃ a : ℂ, p g = transvection B ha v a ∧ ¬ Scalar (q g) := by
  by_contra! h
  apply noncommute q hQ
  intro x y
  refine commute_all B ha hn p q hp hc (q y) (fun w t => ?_) x
  by_cases hw : w = 0
  · refine ⟨1,?_,?_⟩
    · rw [map_one,hw]
      apply LinearEquiv.ext
      intro u
      change u = transvection _ _ _ _ _
      rw [transvection_apply,smul_zero,add_zero]
    · rw [map_one]; exact Commute.one_left _
  obtain ⟨e,he,he'⟩ := exists_isometry_sending B ha hn v w hv hw
  obtain ⟨z,hz⟩ := hP e he
  obtain ⟨g,hg⟩ := hP _ (transvection_preserves B ha v t)
  obtain ⟨c,hc'⟩ := h g t hg
  refine ⟨z * g * z⁻¹,?_,Scalar.commute ⟨c,?_⟩ _⟩
  · rw [map_mul,map_mul,map_inv,hz,hg,conjugate_transvection B ha e he,he']
  · intro u
    rw [map_mul,map_mul,map_inv]
    change q z (q g ((q z).symm u)) = _
    rw [hc',map_smul,LinearEquiv.apply_symm_apply]

include hp hq ha hn hP hQ in
/-- All determinant-one plane actions lift while fixing the higher-dimensional
symplectic factor. -/
theorem plane_kernel_full (hd : 2 < Module.finrank ℂ W)
    (e : Plane) (he : ∀ x y, area (e x) (e y) = area x y) :
    ∃ g : G, p g = 1 ∧ q g = e := by
  have hns : ∃ k : G, p k = 1 ∧ ¬ Scalar (q k) := by
    by_contra! hc
    apply noncommute q hQ
    intro x y
    refine commute_all B ha hn p q hp hc _ (fun v a => ?_) x
    obtain ⟨u,hu⟩ := hP _ (transvection_preserves B ha v a)
    refine ⟨u,hu,Commute.symm (commute_all B ha hn p q hp hc _ (fun w b => ?_) y)⟩
    obtain ⟨s,hs⟩ := hP _ (transvection_preserves B ha w b)
    obtain ⟨l,hl,hlv,hlw⟩ := common_axis B hd v w
    obtain ⟨r,c,hr,hc'⟩ := nonscalar_axis B ha hn p q hp hP hQ hc hl
    exact ⟨s,hs,commute_of_nonscalar hc'
      (commute_shears B ha p q hq hP hc w l b c s r hs hr hlw)
      (commute_shears B ha p q hq hP hc v l a c u r hu hr hlv)⟩
  obtain ⟨k,hk,hks⟩ := hns
  change e ∈ p.ker.map q
  refine normal_plane (p.ker.map q) ?_ ?_ (q k) ⟨k,hk,rfl⟩ hks e he
  · rintro g hg _ ⟨t,ht,rfl⟩
    obtain ⟨x,rfl⟩ := hQ g hg
    exact ⟨x * t * x⁻¹, (show p (x*t*x⁻¹) = 1 by rw [map_mul,map_mul,map_inv,show p t = 1 from ht,mul_one,mul_inv_cancel]), by rw [map_mul,map_mul,map_inv]⟩
  · rintro _ ⟨t,_,rfl⟩
    exact hq t

include hp hq ha hn hP hQ in
/-- Every pair of isometries occurs, even for an abstract subdirect product. -/
theorem joint_symplectic_plane (hd : 2 < Module.finrank ℂ W)
    (e : W ≃ₗ[ℂ] W) (he : ∀ x y, B (e x) (e y) = B x y)
    (f : Plane) (hf : ∀ x y, area (f x) (f y) = area x y) :
    ∃ g : G, p g = e ∧ q g = f := by
  obtain ⟨x,hx⟩ := hP e he
  obtain ⟨y,hy⟩ := hQ f hf
  obtain ⟨z,hz,hz'⟩ := plane_kernel_full B ha hn p q hp hq hP hQ hd _ (hq (x⁻¹ * y))
  refine ⟨x*z,by rw [map_mul,hx,hz,mul_one],?_⟩
  rw [map_mul,hz',map_mul,map_inv,mul_inv_cancel_left,hy]

end
end BinomialPowerSums.JetExtension
