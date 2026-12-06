import BinomialPowerSums.KaehlerLieCartan

/-! # Independence of the Gauss–Manin action from the affine parameter lifts -/
namespace BinomialPowerSums.KaehlerLie
open KaehlerDifferential TwoChartCartan
open scoped KaehlerDifferential Differential
noncomputable section
variable {K A B : Type*} [Field K] [Differential K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]

omit [Differential K] in
private theorem mapExt {f : A →ₐ[K] B} {g h : Ω[A⁄K] →ₗ[K] B}
    (hs : ∀ a w, g (a • w)=f a*g w) (ht : ∀ a w, h (a • w)=f a*h w)
    (he : ∀ a, g (D K A a)=h (D K A a)) (w : Ω[A⁄K]) : g w=h w := by
  have hw : w∈Submodule.span A (Set.range (D K A)) := (span_range_derivation K A) ▸ Submodule.mem_top
  refine Submodule.span_induction (p:=fun z _ => g z=h z) ?_ (by simp) ?_ ?_ hw
  · rintro _ ⟨a,rfl⟩; exact he a
  · intro a b _ _ ha hb; simp [ha,hb]
  · intro a w _ hv; rw [hs,ht,hv]

omit [Differential K] in
private theorem pull_id (w : Ω[A⁄K]) : pull (AlgHom.id K A) w=w := by
  have hw : w ∈ Submodule.span A (Set.range (D K A)) := (span_range_derivation K A) ▸ Submodule.mem_top
  refine Submodule.span_induction (p:=fun z _ => pull (AlgHom.id K A) z=z) ?_ (by simp) ?_ ?_ hw
  · rintro _ ⟨a,rfl⟩; exact TwoChartCartan.pull_D _ a
  · intro a b _ _ ha hb; simp [ha,hb]
  · intro a w _ hv; rw [pull_smul,hv]; rfl

variable (l r : A →ₐ[K] B) (L R L' R' : Lift K A) (O O' : Lift K B)
variable (hl : ∀ a, l (L.P a)=O.P (l a)) (hl' : ∀ a, l (L'.P a)=O'.P (l a))
variable (u : Ω[A⁄K]) (hu : Submodule.span A {u}=⊤)

/-- The contractions witnessing a change of local parameter lifts are those
of the actual differences of the three derivations. -/
def change : TwoChartCartan.Change (cechLifts l r L R O hl u hu) (cechLifts l r L' R' O' hl' u hu) where
  left := homotopy (AlgHom.id K A) L' L
  right := homotopy (AlgHom.id K A) R' R
  overlap := homotopy (AlgHom.id K B) O' O
  leftCartan w := by
    change L'.forms.deriv w - L.forms.deriv w = _
    simpa only [pull_id] using cartan (AlgHom.id K A) L' L u hu w
  rightCartan w := by
    change R'.forms.deriv w - R.forms.deriv w = _
    simpa only [pull_id] using cartan (AlgHom.id K A) R' R u hu w
  overlapCartan f := (homotopy_D (AlgHom.id K B) O' O f).symm
  leftRestrict w := by
    let g := (homotopy (AlgHom.id K B) O' O).comp (pull l)
    let h := l.toLinearMap.comp (homotopy (AlgHom.id K A) L' L)
    change g w=h w
    apply mapExt (f:=l)
    · intro a z
      dsimp only [g,LinearMap.comp_apply]
      rw [pull_smul,homotopy_smul]
      rfl
    · intro a z
      dsimp only [h,LinearMap.comp_apply]
      rw [AlgHom.toLinearMap_apply,homotopy_smul,map_mul]
      rfl
    · intro a
      dsimp only [g,h,LinearMap.comp_apply]
      rw [pull_D,homotopy_D,homotopy_D,map_sub]
      change O'.P (l a)-O.P (l a) = l (L'.P a)-l (L.P a)
      rw [hl,hl']
  difference w := by
    let g := homotopy r R' O' - homotopy r R O
    let h := r.toLinearMap.comp (homotopy (AlgHom.id K A) R' R) -
      (homotopy (AlgHom.id K B) O' O).comp (pull r)
    change g w=h w
    apply mapExt (f:=r)
    · intro a z
      simp only [g,LinearMap.sub_apply,homotopy_smul,mul_sub]
    · intro a z
      simp only [h,LinearMap.sub_apply,LinearMap.comp_apply,AlgHom.toLinearMap_apply,pull_smul,homotopy_smul,map_mul,AlgHom.id_apply,mul_sub]
    · intro a
      simp only [g,h,LinearMap.sub_apply,LinearMap.comp_apply,AlgHom.toLinearMap_apply,pull_D,homotopy_D,map_sub,AlgHom.id_apply]
      abel

/-- The action on the actual Čech–de Rham quotient is independent of all
three local lifts of the base derivation. -/
theorem intrinsic (z : H₁ l r) :
    (cechLifts l r L' R' O' hl' u hu).connection.deriv z =
      (cechLifts l r L R O hl u hu).connection.deriv z :=
  connection_independent _ _ (change l r L R L' R' O O' hl hl' u hu) z

end
end BinomialPowerSums.KaehlerLie
