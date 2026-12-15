import BinomialPowerSums.SeedClassical
import BinomialPowerSums.CompanionJetsGroup

/-!
# Normal generation by a single rank-one variation

For the simultaneous group in §12, the local element has to generate
one whole factor under conjugation. In the orthogonal case the normal
can be sent to any anisotropic line. In the symplectic case rescaling
a transvection vector changes the parameter by a square. Over the
complex numbers this recovers every parameter without taking closure.
-/

namespace BinomialPowerSums.SeedGalois

open Module SymplecticVectorOrbit OrthogonalClosure
noncomputable section
set_option maxHeartbeats 650000

variable {V : Type} [AddCommGroup V] [Module ℂ V]
    {B : LinearMap.BilinForm ℂ V} {G H : Subgroup (V ≃ₗ[ℂ] V)}

def RankOneElement (g : V ≃ₗ[ℂ] V) : Prop :=
  g ≠ 1 ∧ ∃ v : V, v ≠ 0 ∧ ∀ x, ∃ c : ℂ, g x - x = c • v

private def StableIn (G H : Subgroup (V ≃ₗ[ℂ] V)) : Prop :=
  ∀ s ∈ G, ∀ g ∈ H, s * g * s⁻¹ ∈ H

private theorem normal_axis (hG : FullIsometryGroup G B) (hc : StableIn G H)
    {v : V} (hv : Axis B H v) (s : V ≃ₗ[ℂ] V) (hs : s ∈ G) : Axis B H (s v) := by
  have he : mirror B (s v) = s * mirror B v * s⁻¹ := by
    refine LinearEquiv.ext fun x => ?_
    obtain ⟨y,rfl⟩ := s.surjective x
    change _ = s (mirror B v (s.symm (s y)))
    rw [s.symm_apply_apply,mirror_apply,mirror_apply,(hG _).mp hs,(hG _).mp hs,
      map_sub,map_smul]
  unfold Axis
  rw [he]
  exact hc s hs _ hv

private theorem move_axis (hG : FullIsometryGroup G B) (hc : StableIn G H)
    (hs : B.IsSymm) {x y : V} (hx : Axis B H x) (he : B x x = B y y)
    (hn : B (x-y) (x-y) ≠ 0) : Axis B H y := by
  have hq : 2 * B (x-y) x = B (x-y) (x-y) := by
    simp only [map_sub,LinearMap.sub_apply,hs.eq y x,he]
    ring
  have hm : mirror B (x-y) x = y := by
    rw [mirror_apply,hq,div_self hn,one_smul,sub_sub_cancel]
  exact hm ▸ normal_axis hG hc hx _ ((hG _).mpr (isometry B hs (x-y)))

private theorem all_mirrors (hG : FullIsometryGroup G B) (hc : StableIn G H)
    (hs : B.IsSymm) {x : V} (hx : Axis B H x) (hn : B x x ≠ 0) (v : V) : Axis B H v := by
  by_cases hz : B v v = 0
  · exact OrthogonalClosure.null B H hz
  obtain ⟨c,hc2⟩ := IsAlgClosed.exists_pow_nat_eq (B x x / B v v) (by decide : 0 < 2)
  have hne : c ≠ 0 := by
    intro h
    exact div_ne_zero hn hz (by simpa [h] using hc2.symm)
  let y := c • v
  have he : B x x = B y y := by
    simp only [y,map_smul,LinearMap.smul_apply,smul_eq_mul,← mul_assoc,← sq,hc2,div_mul_cancel₀ _ hz]
  have hy : Axis B H y := by
    by_cases hd : B (x-y) (x-y) = 0
    · have hp : B (x- -y) (x- -y) ≠ 0 := by
        intro h
        apply hn
        simp only [map_sub,map_neg,LinearMap.sub_apply,LinearMap.neg_apply] at hd h
        linear_combination h/4 + hd/4 + he/2
      have hm := move_axis hG hc hs hx (y:=-y) (by simpa using he) hp
      simpa only [neg_one_smul,neg_neg] using OrthogonalClosure.scale B H hm (-1)
    exact move_axis hG hc hs hx he hd
  simpa only [y,inv_smul_smul₀ hne] using OrthogonalClosure.scale B H hy c⁻¹

private theorem all_transvections (hG : FullIsometryGroup G B) (hc : StableIn G H)
    (ha : B.IsAlt) (hn : B.Nondegenerate) {x : V} (hx : x ≠ 0)
    {t : ℂ} (ht : t ≠ 0) (h : transvection B ha x t ∈ H)
    (v : V) (a : ℂ) : transvection B ha v a ∈ H := by
  by_cases hz : a = 0 ∨ v = 0
  · have he : transvection B ha v a = 1 := by
      apply LinearEquiv.ext
      intro z
      rcases hz with h' | h' <;> simp [h',transvection_apply]
    rw [he]
    exact H.one_mem
  obtain ⟨c,hc2⟩ := IsAlgClosed.exists_pow_nat_eq (a/t) (by decide : 0 < 2)
  have hne : c ≠ 0 := by
    intro hs
    exact div_ne_zero (not_or.mp hz).1 ht (by simpa [hs] using hc2.symm)
  obtain ⟨s,hs,hx'⟩ := exists_isometry_sending B ha hn x (c • v) hx
    (smul_ne_zero hne (not_or.mp hz).2)
  have he : transvection B ha v a = s * transvection B ha x t * s⁻¹ := by
    apply LinearEquiv.ext
    intro z
    obtain ⟨y,rfl⟩ := s.surjective z
    change _ = s (transvection B ha x t (s.symm (s y)))
    have hq : B x y = c * B v (s y) := by
      rw [← hs x y,hx',map_smul,LinearMap.smul_apply,smul_eq_mul]
    rw [s.symm_apply_apply,transvection_apply,transvection_apply,map_add,map_smul,hx',hq,smul_smul]
    congr 2
    linear_combination -(B v (s y))*((eq_div_iff ht).mp hc2)
  rw [he]
  exact hc s ((hG _).mpr hs) _ h

variable [FiniteDimensional ℂ V]

private theorem full_of_normal (hG : FullIsometryGroup G B) (hc : StableIn G H)
    (hle : H ≤ G) (hn : B.Nondegenerate) (hs : B.IsSymm ∨ B.IsAlt)
    {g : V ≃ₗ[ℂ] V} (hg : g ∈ H) (hr : RankOneElement g) : G ≤ H := by
  have hp : Preserved B H := fun e he => (hG _).mp (hle he)
  intro e he
  rcases hs with hs|ha
  · obtain ⟨x,hx,_,hf,_⟩ := SeedJordanVariation.symmetric B hs hn g (hp g hg) hr.1 hr.2
    have heq : g = mirror B x := LinearEquiv.ext fun v => (hf v).trans (mirror_apply B x v).symm
    have hax : Axis B H x := by unfold Axis; rwa [← heq]
    exact generated B H hs hn hp (all_mirrors hG hc hs hax hx) e ((hG e).mp he)
  · obtain ⟨x,hx,t,ht,hf⟩ := SeedJordanVariation.alternating B ha hn g (hp g hg) hr.1 hr.2
    have heq : g = transvection B ha x t := LinearEquiv.ext hf
    have hax : transvection B ha x t ∈ H := heq ▸ hg
    exact SymplecticTransvectionGeneration.isometry_mem B ha hn H
      (all_transvections hG hc ha hn hx ht hax) e ((hG e).mp he)

/-- In either classical group every nonidentity rank-one variation
normally generates the group, even as an abstract group. -/
theorem FullIsometryGroup.normal_generation (hG : FullIsometryGroup G B)
    (hn : B.Nondegenerate) (hs : B.IsSymm ∨ B.IsAlt) (g : G) (hr : RankOneElement g.val) :
    Subgroup.normalClosure ({g} : Set G) = ⊤ := by
  let N := Subgroup.normalClosure ({g} : Set G)
  let H := N.map G.subtype
  have hc : StableIn G H := by
    rintro s hS _ ⟨a,ha,rfl⟩
    let b : G := ⟨s,hS⟩
    exact ⟨b*a*b⁻¹,Subgroup.Normal.conj_mem (inferInstance : N.Normal) a ha b,rfl⟩
  have hle : H ≤ G := by
    rintro _ ⟨a,_,rfl⟩
    exact a.prop
  have hg : g.val ∈ H := ⟨g,Subgroup.subset_normalClosure (Set.mem_singleton g),rfl⟩
  apply top_le_iff.mp
  intro a _
  obtain ⟨b,hb,he⟩ := full_of_normal hG hc hle hn hs hg hr a.prop
  exact (show b = a from Subtype.ext he) ▸ hb

end
end BinomialPowerSums.SeedGalois

namespace BinomialPowerSums.SeedGalois

open CompanionJets FifthComplex
open scoped Differential RatFunc

attribute [local instance] parameter

/-- Product criterion with only a nonzero rank-one motion required
on the largest affected label. No normal-generation assumption remains. -/
theorem classical_product {ι : Type} [Finite ι] (f : ι → Bool × ℕ)
    (hf : Function.Injective f) (hr : ∀ i, 3 ≤ (f i).2)
    {n : ι → ℕ} {E : ι → Type} [∀ i, Field (E i)]
    [∀ i, Algebra K (E i)] [∀ i, Algebra ℂ (E i)] [∀ i, Differential (E i)]
    [∀ i, IsScalarTower ℂ K (E i)] [∀ i, DifferentialAlgebra K (E i)]
    (C : ∀ i, Frame (n i) (E i)) (hC : ∀ i, ClassicalImage (f i).2 (C i))
    (H : Subgroup (∀ i, (C i).image))
    (hsur : ∀ i, ∀ x : (C i).image, ∃ u ∈ H, u i = x)
    (hloop : ∀ i, ∃ g ∈ H, (∀ j, leadingValue (f j) < leadingValue (f i) → g j = 1) ∧
      RankOneElement (g i).val) : H = ⊤ := by
  apply binomial_product H f hf hr hsur
  intro i
  obtain ⟨g,hg,hs,hm⟩ := hloop i
  obtain ⟨B,hB,hfull⟩ := hC i
  refine ⟨g,hg,hs,hfull.normal_generation hB.perfect ?_ (g i) hm⟩
  rcases Nat.even_or_odd (f i).2 with h|h
  · exact Or.inl (hB.symmetric h)
  · exact Or.inr (hB.alternating h)

end BinomialPowerSums.SeedGalois
