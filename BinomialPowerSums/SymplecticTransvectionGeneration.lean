import BinomialPowerSums.SymplecticTransvectionClosure

/-!
# Symplectic transvections generate every finite-dimensional isometry

The proof fixes the vectors of a basis successively. A correction uses
at most two transvections whose axes are orthogonal to the subspace
already fixed. This proves generation directly by linear algebra,
without a classification theorem for algebraic groups.
-/

namespace BinomialPowerSums.SymplecticTransvectionGeneration

open SymplecticVectorOrbit SymplecticTransvectionClosure
noncomputable section
variable {C V : Type*} [Field C] [AddCommGroup V] [Module C V] [FiniteDimensional C V]
  (B : LinearMap.BilinForm C V) (ha : B.IsAlt) (hn : B.Nondegenerate)
  (G : Subgroup (V ≃ₗ[C] V)) (hall : ∀ v : V, Axis B ha G v)

include ha hn in
private theorem common_in_orthogonal (S : Submodule C V) (x y : V)
    (hx : x ∉ S) (hy : y ∉ S) :
    ∃ z ∈ B.orthogonal S, B z x ≠ 0 ∧ B z y ≠ 0 := by
  have hex (x : V) (hx : x ∉ S) : ∃ z ∈ B.orthogonal S, B z x ≠ 0 := by
    by_contra! h
    apply hx
    rw [← B.orthogonal_orthogonal hn ha.isRefl S]
    exact h
  obtain ⟨u,hu,hux⟩ := hex x hx
  obtain ⟨v,hv,hvy⟩ := hex y hy
  by_cases huy : B u y = 0
  · by_cases hvx : B v x = 0
    · refine ⟨u+v,(B.orthogonal S).add_mem hu hv,?_,?_⟩ <;>
        simp [map_add,huy,hvx,hux,hvy]
    · exact ⟨v,hv,hvx,hvy⟩
  · exact ⟨u,hu,hux,huy⟩

omit [FiniteDimensional C V] in
private theorem transvection_fixes (S : Submodule C V) {v : V}
    (hv : v ∈ B.orthogonal S) (t : C) (x : V) (hx : x ∈ S) :
    transvection B ha v t x = x := by
  have h : B v x = 0 := ha.isRefl x v (hv x hx)
  simp [transvection_apply,h]

omit [FiniteDimensional C V] in
private theorem difference_orthogonal (S : Submodule C V) (e : V ≃ₗ[C] V)
    (he : ∀ x y, B (e x) (e y) = B x y) (hfix : ∀ x ∈ S, e x = x) (x : V) :
    x-e x ∈ B.orthogonal S := by
  intro y hy
  have h := he y x
  rw [hfix y hy] at h
  rw [map_sub,h,sub_self]

include ha hn hall in
/-- A symplectic transformation can be corrected on one more vector
without changing its already fixed subspace. -/
theorem correction (S : Submodule C V) (e : V ≃ₗ[C] V)
    (he : ∀ x y, B (e x) (e y) = B x y) (hfix : ∀ x ∈ S, e x = x) (x : V) :
    ∃ g : V ≃ₗ[C] V, g ∈ G ∧
      (∀ a b, B (g a) (g b) = B a b) ∧ (∀ y ∈ S, g y = y) ∧ g (e x) = x := by
  by_cases hx : x ∈ S
  · exact ⟨1,G.one_mem,fun _ _ => rfl,fun _ _ => rfl,hfix x hx⟩
  have hex : e x ∉ S := by
    intro hmem
    have h : e x = x := e.injective (hfix (e x) hmem)
    exact hx (h ▸ hmem)
  have hd := difference_orthogonal B S e he hfix x
  by_cases hp : B x (e x) = 0
  · obtain ⟨v,hv,hvx,hve⟩ := common_in_orthogonal B ha hn S x (e x) hx hex
    let z := e x+v
    let g₁ := transvection B ha v (B v (e x))⁻¹
    have hg₁ : g₁ (e x) = z := by
      rw [transvection_apply,inv_mul_cancel₀ hve,one_smul]
    have hz : x-z ∈ B.orthogonal S := by
      have heq : x-z = (x-e x)-v := by dsimp [z]; abel
      rw [heq]
      exact (B.orthogonal S).sub_mem hd hv
    have hxz : B (x-z) z ≠ 0 := by
      have hpair : B (x-z) z = -B v x := by
        rw [map_sub,LinearMap.sub_apply,ha z,sub_zero]
        change B x (e x+v) = -B v x
        rw [map_add,hp,zero_add,← ha.neg_eq v x]
      rw [hpair]
      exact neg_ne_zero.mpr hvx
    let g₂ := transvection B ha (x-z) (B (x-z) z)⁻¹
    have hg₂ : g₂ z = x := by
      rw [transvection_apply,inv_mul_cancel₀ hxz,one_smul]
      abel
    refine ⟨g₂*g₁,G.mul_mem (hall _ _) (hall _ _),?_,?_,?_⟩
    · intro a b
      change B (g₂ (g₁ a)) (g₂ (g₁ b)) = B a b
      rw [transvection_preserves,transvection_preserves]
    · intro y hy
      change g₂ (g₁ y) = y
      rw [transvection_fixes B ha S hv _ y hy,transvection_fixes B ha S hz _ y hy]
    · change g₂ (g₁ (e x)) = x
      rw [hg₁,hg₂]
  · have hdne : B (x-e x) (e x) ≠ 0 := by simpa [map_sub,ha (e x)] using hp
    let g := transvection B ha (x-e x) (B (x-e x) (e x))⁻¹
    refine ⟨g,hall _ _,transvection_preserves B ha _ _,
      transvection_fixes B ha S hd _,?_⟩
    rw [transvection_apply,inv_mul_cancel₀ hdne,one_smul]
    abel

include ha hn hall in
/-- Every isometry of a finite-dimensional nondegenerate alternating
form lies in a subgroup containing all its transvections. -/
theorem isometry_mem (e : V ≃ₗ[C] V) (he : ∀ x y, B (e x) (e y) = B x y) : e ∈ G := by
  classical
  let b := Module.finBasis C V
  have hfinite (s : Finset (Fin (Module.finrank C V))) :
      ∃ g : V ≃ₗ[C] V, g ∈ G ∧ (∀ x y, B (g x) (g y) = B x y) ∧
        ∀ i ∈ s, g (e (b i)) = b i := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1,G.one_mem,fun _ _ => rfl,by simp⟩
    | @insert i s hi ih =>
      obtain ⟨g,hg,hgB,hgs⟩ := ih
      let S := Submodule.span C (b '' (s : Set (Fin (Module.finrank C V))))
      have hfix : ∀ x ∈ S, (g*e) x = x := by
        intro x hx
        induction hx using Submodule.span_induction with
        | mem y hy =>
          obtain ⟨j,hj,rfl⟩ := hy
          exact hgs j hj
        | zero => exact map_zero _
        | add x y _ _ hx hy => rw [map_add,hx,hy]
        | smul c x _ hx => rw [map_smul,hx]
      have heB : ∀ x y, B ((g*e) x) ((g*e) y) = B x y := by
        intro x y
        change B (g (e x)) (g (e y)) = B x y
        rw [hgB,he]
      obtain ⟨h,hh,hhB,hhfix,hhi⟩ := correction B ha hn G hall S (g*e) heB hfix (b i)
      refine ⟨h*g,G.mul_mem hh hg,?_,?_⟩
      · intro x y
        change B (h (g x)) (h (g y)) = B x y
        rw [hhB,hgB]
      · intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact hhi
        · change h (g (e (b j))) = b j
          rw [hgs j hj]
          exact hhfix (b j) (Submodule.subset_span ⟨j,hj,rfl⟩)
  obtain ⟨g,hg,_,hgb⟩ := hfinite Finset.univ
  have hge : g*e = 1 := by
    apply LinearEquiv.toLinearMap_injective
    apply b.ext
    intro i
    exact hgb i (Finset.mem_univ i)
  have heq : e = g⁻¹ := by
    have h := congrArg (fun f : V ≃ₗ[C] V => g⁻¹*f) hge
    simpa only [← mul_assoc,inv_mul_cancel,one_mul,mul_one] using h
  rw [heq]
  exact G.inv_mem hg

end
end BinomialPowerSums.SymplecticTransvectionGeneration
