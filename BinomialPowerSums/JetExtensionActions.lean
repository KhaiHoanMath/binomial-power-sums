import BinomialPowerSums.JetExtensionJoint
import BinomialPowerSums.SeedGaloisCubics
import BinomialPowerSums.QuarticFifthRelativeAffineGroup

/-!
# Independent symmetries of the augmented fifth system

For a group acting on both solution fields, surjectivity on each implies
surjectivity on the augmented fifth system even after fixing the full
rank-two field. Such support conditions are preserved by intersection
of normal subgroups, using commutators of symplectic isometries.
-/

namespace BinomialPowerSums.JetExtension

open SymplecticVectorOrbit SymplecticTransvectionClosure SymplecticTransvectionGeneration
open SeedJordanSL SeedGalois FifthConifoldCoordinates FifthTransvectionOrbit
open FifthComplex (K)
open scoped Differential RatFunc
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] FifthComplex.parameter
attribute [local instance] Frame.baseAlgebra Frame.inclusionAlgebra Frame.baseTower
  Frame.differential Frame.differentialAlgebra Frame.constantAlgebra Frame.constantTower
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

local notation "F" => FifthCompanionGalois.Automorphism

def fifthLinear : F →* (Vector ≃ₗ[ℂ] Vector) :=
  actionHom.comp FifthCompanionGalois.restrictionHom

theorem fifthLinear_preserves (g : F) (x y : Vector) :
    symplecticForm (fifthLinear g x) (fifthLinear g y) = symplecticForm x y :=
  image_preserves _ ⟨FifthCompanionGalois.restriction g,rfl⟩ x y

theorem fifthLinear_full (e : Vector ≃ₗ[ℂ] Vector)
    (he : ∀ x y, symplecticForm (e x) (e y) = symplecticForm x y) :
    ∃ g : F, fifthLinear g = e := by
  obtain ⟨σ,hσ⟩ := FifthSolutionField.symplecticRepresentation_bijective.2 ⟨e,he⟩
  obtain ⟨g,⟨hg,_⟩,_⟩ := FifthCompanionGalois.exists_unique_coordinates σ 0
  refine ⟨g,?_⟩
  change actionHom (FifthCompanionGalois.restriction g) = e
  rw [hg]
  exact congrArg Subtype.val hσ

variable {G : Type*} [Group G] (p : G →* F) (hp : Function.Surjective p)

def Supports (N : Subgroup G) := ∀ σ : F, ∃ g ∈ N, p g = σ

include hp in
theorem supports_of_linear (N : Subgroup G) [N.Normal]
    (hs : ∀ e : Vector ≃ₗ[ℂ] Vector,
      (∀ x y, symplecticForm (e x) (e y) = symplecticForm x y) →
      ∃ g ∈ N, fifthLinear (p g) = e) : Supports p N := by
  have ht : N.map p = ⊤ := by
    apply FifthCompanionGalois.subgroup_eq_top_of_full_restriction
    · rintro g _ ⟨k,hk,rfl⟩
      obtain ⟨s,rfl⟩ := hp g
      exact ⟨s*k*s⁻¹,Subgroup.Normal.conj_mem (inferInstance : N.Normal) k hk s,
        by rw [map_mul,map_mul,map_inv]⟩
    · intro σ
      obtain ⟨g,hg,he⟩ := hs (actionHom σ) (image_preserves _ ⟨σ,rfl⟩)
      exact ⟨p g,⟨g,hg,rfl⟩,actionHom_injective he⟩
  intro σ
  change σ ∈ N.map p
  rw [ht]
  trivial

include hp in
theorem supports_commutators (N M D : Subgroup G) [D.Normal]
    (hN : Supports p N) (hM : Supports p M)
    (hc : ∀ a ∈ N, ∀ b ∈ M, a*b*a⁻¹*b⁻¹ ∈ D) : Supports p D := by
  apply supports_of_linear p hp
  let L := fifthLinear.comp p
  let J := D.map L
  let B := symplecticForm
  have ha : B.IsAlt := FifthSymplectic.Solutions.complexGram_alternating
  have hn : B.Nondegenerate := FifthSymplectic.Solutions.complexGram_nondegenerate
  have hall (v : Vector) : Axis B ha J v := by
    intro t
    by_cases hv : v = 0
    · subst v
      exact zero_axis _ _ _ t
    obtain ⟨e,he,he'⟩ := exists_isometry_sending B ha hn v ((2:ℂ) • v) hv
      (smul_ne_zero (by norm_num) hv)
    obtain ⟨g,hg⟩ := fifthLinear_full e he
    obtain ⟨a,haN,ha'⟩ := hN g
    obtain ⟨h,hh⟩ := fifthLinear_full _ (transvection_preserves B ha v (t/3))
    obtain ⟨b,hbM,hb'⟩ := hM h
    refine ⟨a*b*a⁻¹*b⁻¹,hc a haN b hbM,?_⟩
    · have haL : L a = e := by change fifthLinear (p a) = _; rw [ha',hg]
      have hbL : L b = transvection B ha v (t/3) := by
        change fifthLinear (p b) = _; rw [hb',hh]
      have hi : (transvection B ha v (t/3))⁻¹ = transvection B ha v (-(t/3)) := by
        apply inv_eq_of_mul_eq_one_right
        rw [shear_mul,add_neg_cancel,shear_zero]
      rw [map_mul,map_mul,map_mul,map_inv,map_inv,haL,hbL,hi,conjugate_transvection B ha e he,
        he',shear_scale,shear_mul,show t/3*2*2 + -(t/3) = t by ring]
  exact fun e he => isometry_mem B ha hn J hall e he

include hp in
theorem supports_inf (N M : Subgroup G) [N.Normal] [M.Normal]
    (hN : Supports p N) (hM : Supports p M) : Supports p (N ⊓ M) := by
  apply supports_commutators p hp N M _ hN hM
  intro a haN b hbM
  constructor
  · rw [mul_assoc,mul_assoc,← mul_assoc b]
    exact N.mul_mem haN (Subgroup.Normal.conj_mem (inferInstance : N.Normal)
      _ (N.inv_mem haN) b)
  · exact M.mul_mem (Subgroup.Normal.conj_mem (inferInstance : M.Normal)
      _ hbM a) (M.inv_mem hbM)

variable {E : Type} [Field E] [Algebra K E] [Algebra ℂ E]
  [IsScalarTower ℂ K E] [Differential E] [DifferentialAlgebra K E] (B : Frame 2 E)

def planeLinear : automorphisms B.Extension →* Plane :=
  action.comp B.closed.representation

theorem planeLinear_injective : Function.Injective (planeLinear B) := by
  intro σ τ h
  apply B.closed.faithful B.closed_generates
  apply Units.ext
  apply Matrix.ext_of_mulVec_single
  intro j
  exact DFunLike.congr_fun h _

theorem planeLinear_full (hB : FullSL B) (e : Plane)
    (he : ∀ x y, area (e x) (e y) = area x y) :
    ∃ g : automorphisms B.Extension, planeLinear B g = e := by
  let A := LinearMap.toMatrix' e.toLinearMap
  have ha (x : V) : A.mulVec x = e x := by
    change (Matrix.toLin' A) x = _
    rw [show A = LinearMap.toMatrix' e.toLinearMap from rfl, Matrix.toLin'_toMatrix']
    rfl
  have hd : A.det = 1 := by
    have h := he ![1,0] ![0,1]
    rw [← ha,← ha] at h
    simpa [area_apply,Matrix.det_fin_two, Matrix.mulVec,dotProduct, Fin.sum_univ_two,
      mul_comm] using h
  obtain ⟨g,hg⟩ := (hB A).mpr hd
  refine ⟨g,?_⟩
  apply LinearEquiv.ext
  intro x
  change (B.closed.actionMatrix g).mulVec x = e x
  rw [hg,ha]

include hp in
theorem supports_plane (hB : FullSL B)
    (q : G →* automorphisms B.Extension) (hq : Function.Surjective q) :
    Supports p q.ker := by
  apply supports_of_linear p hp
  intro e he
  let P := fifthLinear.comp p
  let Q := (planeLinear B).comp q
  have hP (f : Vector ≃ₗ[ℂ] Vector)
      (hf : ∀ x y, symplecticForm (f x) (f y) = symplecticForm x y) : ∃ g, P g = f := by
    obtain ⟨a,ha⟩ := fifthLinear_full f hf
    obtain ⟨g,rfl⟩ := hp a
    exact ⟨g,ha⟩
  have hQ (f : Plane) (hf : ∀ x y, area (f x) (f y) = area x y) : ∃ g, Q g = f := by
    obtain ⟨a,ha⟩ := planeLinear_full B hB f hf
    obtain ⟨g,rfl⟩ := hq a
    exact ⟨g,ha⟩
  have hq' (g : G) : ∀ x y, area (Q g x) (Q g y) = area x y :=
    preserves ((hB _).mp ⟨q g,rfl⟩)
  obtain ⟨g,hg,hg'⟩ := joint_symplectic_plane symplecticForm
    FifthSymplectic.Solutions.complexGram_alternating
    FifthSymplectic.Solutions.complexGram_nondegenerate P Q
    (fun g => fifthLinear_preserves (p g)) hq' hP hQ (by simp [FifthConifoldCoordinates.Vector]) e he 1 (fun _ _ => rfl)
  refine ⟨g,?_,hg⟩
  apply (planeLinear_injective B)
  rw [map_one]
  exact hg'

end
end BinomialPowerSums.JetExtension
