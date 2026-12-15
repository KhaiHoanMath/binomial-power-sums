import BinomialPowerSums.FifthCompanionFullGalois

/-!
# Normal affine subgroups with full homogeneous image

For an abelian translation group in which every element has a square
root, a conjugation-stable affine subgroup with full linear projection
is already the whole group whenever the linear action contains inversion.
The proof takes a commutator with a lift of minus identity.

For the actual augmented fifth-power differential Galois group this
removes the need for a separate relative translation-surjectivity input:
full relative homogeneous action and normality imply the full affine image.
-/

namespace BinomialPowerSums.AffineNormal

variable {V G : Type*} [CommGroup V] [Group G] (φ : G →* MulAut V)

/-- Conjugation on an abelian translation subgroup depends only on the linear part. -/
theorem conjugate_inl (g : SemidirectProduct V G φ) (v : V) :
    g * SemidirectProduct.inl v * g⁻¹ = SemidirectProduct.inl (φ g.right v) := by
  apply SemidirectProduct.ext
  · simp [mul_assoc,mul_comm]
  · simp

/-- A conjugation-stable subgroup with full linear projection is the whole
semidirect product if the linear group contains inversion and translations
have square roots. -/
theorem eq_top_of_full_projection
    (H : Subgroup (SemidirectProduct V G φ))
    (hconj : ∀ g h : SemidirectProduct V G φ, h ∈ H → g*h*g⁻¹ ∈ H)
    (hfull : ∀ q : G, ∃ g ∈ H, g.right = q)
    (qneg : G) (hneg : ∀ v : V, φ qneg v = v⁻¹)
    (hsquare : ∀ v : V, ∃ w : V, w*w = v) : H = ⊤ := by
  obtain ⟨h,hh,he⟩ := hfull qneg
  have htrans (v : V) : SemidirectProduct.inl v ∈ H := by
    obtain ⟨w,hw⟩ := hsquare v
    have hc : h*SemidirectProduct.inl w*h⁻¹*(SemidirectProduct.inl w)⁻¹ ∈ H := by
      simpa only [mul_assoc] using
        H.mul_mem hh (hconj (SemidirectProduct.inl w) h⁻¹ (H.inv_mem hh))
    rw [conjugate_inl φ,he,hneg,← map_inv,← map_mul] at hc
    have hi := H.inv_mem hc
    simpa only [← map_inv,mul_inv_rev,inv_inv,hw] using hi
  apply top_unique
  intro g _
  obtain ⟨h,hh,he⟩ := hfull g.right
  have hsplit : g*h⁻¹ = SemidirectProduct.inl ((g*h⁻¹).left) := by
    apply SemidirectProduct.ext
    · rfl
    · simp [he]
  have hc := H.mul_mem (hsplit.symm ▸ htrans ((g*h⁻¹).left)) hh
  simpa only [mul_assoc,inv_mul_cancel,mul_one] using hc

end BinomialPowerSums.AffineNormal

namespace BinomialPowerSums.FifthCompanionGalois

open FifthConifoldCoordinates FifthCompanionTranslations
noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- Minus identity is an isometry of the certified alternating form. -/
private def negativeSymplectic : FifthSolutionField.symplecticGroup := by
  refine ⟨LinearEquiv.neg ℂ, ?_⟩
  intro x y
  change symplecticForm (-x) (-y) = symplecticForm x y
  simp

/-- In the actual augmented fifth-power group, a conjugation-stable
subgroup with full homogeneous restriction is the entire affine group.
All eight translation parameters are recovered by commutators with a
lift of minus identity. -/
theorem subgroup_eq_top_of_full_restriction
    (H : Subgroup Automorphism)
    (hconj : ∀ σ τ : Automorphism, τ ∈ H → σ*τ*σ⁻¹ ∈ H)
    (hfull : ∀ σ : FifthSolutionField.Automorphism,
      ∃ τ ∈ H, restriction τ = σ) : H = ⊤ := by
  let e := differentialGaloisEquiv
  let J : Subgroup AffineSymplecticGroup := H.map e.toMonoidHom
  have hjconj (g h : AffineSymplecticGroup) (hh : h ∈ J) : g*h*g⁻¹ ∈ J := by
    obtain ⟨τ,hτ,rfl⟩ := hh
    obtain ⟨σ,rfl⟩ := e.surjective g
    refine ⟨σ*τ*σ⁻¹,hconj σ τ hτ,?_⟩
    rw [map_mul,map_mul,map_inv]
    rfl
  have hjfull (q : FifthSolutionField.symplecticGroup) :
      ∃ g ∈ J, g.right = q := by
    obtain ⟨τ,hτ,heτ⟩ := hfull (FifthSolutionField.differentialGaloisEquiv.symm q)
    refine ⟨e τ,⟨τ,hτ,rfl⟩,?_⟩
    change FifthSolutionField.differentialGaloisEquiv (restriction τ) = q
    rw [heτ,FifthSolutionField.differentialGaloisEquiv.apply_symm_apply]
  have hneg (d : Multiplicative TranslationVector) :
      symplecticTranslationAction negativeSymplectic d = d⁻¹ := by
    rfl
  have hsquare (d : Multiplicative TranslationVector) :
      ∃ w : Multiplicative TranslationVector, w*w = d := by
    refine ⟨Multiplicative.ofAdd ((1/2 : ℂ) • d.toAdd),?_⟩
    change (1/2 : ℂ) • d.toAdd + (1/2 : ℂ) • d.toAdd = d.toAdd
    rw [← add_smul]
    norm_num
  have hjtop : J = ⊤ := AffineNormal.eq_top_of_full_projection
    symplecticTranslationAction J hjconj hjfull negativeSymplectic hneg hsquare
  apply top_unique
  intro σ _
  have hm : e σ ∈ J := by rw [hjtop]; exact Subgroup.mem_top _
  obtain ⟨τ,hτ,he⟩ := hm
  have heq : τ = σ := e.injective he
  simpa only [heq,SetLike.mem_coe] using hτ

end
end BinomialPowerSums.FifthCompanionGalois
