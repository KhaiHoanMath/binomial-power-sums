import BinomialPowerSums.OrthogonalAxes

/-!
# Generation of the orthogonal group by reflections

Match the isometry on a nondegenerate subspace, then fix one more
anisotropic vector in its orthogonal complement using at most two
reflections. The proof works for arbitrary finite dimension over ℂ.
-/

namespace BinomialPowerSums.OrthogonalClosure

open Module Polynomial UnipotentOrbit
noncomputable section
set_option maxHeartbeats 550000
variable {V : Type} [AddCommGroup V] [Module ℂ V]
  (B : LinearMap.BilinForm ℂ V) (G : Subgroup (V ≃ₗ[ℂ] V))

private theorem fix {v w : V} (h : B v w = 0) : mirror B v w = w := by
  simp [mirror_apply,h]

private theorem move (hs : B.IsSymm) {x y : V} (h : B x x = B y y)
    (hne : B (x-y) (x-y) ≠ 0) : mirror B (x-y) x = y := by
  have hq : 2 * B (x-y) x = B (x-y) (x-y) := by
    simp only [map_sub,LinearMap.sub_apply,hs.eq y x,h]
    ring
  rw [mirror_apply,hq,div_self hne,one_smul,sub_sub_cancel]

private theorem align (hs : B.IsSymm) (hall : ∀ v, Axis B G v)
    {x y : V} (h : B x x = B y y) (hx : B x x ≠ 0) :
    ∃ g ∈ G, g x = y ∧ ∀ w, B x w = 0 → B y w = 0 → g w = w := by
  by_cases hn : B (x-y) (x-y) = 0
  · have hny : B (x- -y) (x- -y) ≠ 0 := by
      intro he
      apply hx
      simp only [map_sub,map_neg,LinearMap.sub_apply,LinearMap.neg_apply] at he hn
      linear_combination he/4 + hn/4 + h/2
    have hm := move B hs (x := x) (y := -y) (by simpa using h) hny
    refine ⟨_,G.mul_mem (hall y) (hall (x- -y)),?_,?_⟩
    · rw [LinearEquiv.mul_apply,hm,map_neg,mirror_apply,mul_div_assoc,
        div_self (h ▸ hx),mul_one,two_smul]
      abel
    · intro w hw hw'
      rw [LinearEquiv.mul_apply,fix B (v := x- -y) (by simp [hw,hw']),fix B hw']
  · refine ⟨_,hall (x-y),move B hs h hn,fun w hw hw' => ?_⟩
    exact fix B (by simp [hw,hw'])

variable [FiniteDimensional ℂ V]

private theorem complement (hs : B.IsSymm) (hn : B.Nondegenerate)
    (W : Submodule ℂ V) (hw : ∀ x ∈ W, x ∈ B.orthogonal W → x = 0) (ht : W ≠ ⊤) :
    ∃ v ∈ B.orthogonal W, B v v ≠ 0 := by
  by_contra! h
  have he : B.orthogonal W = ⊥ := by
    apply le_bot_iff.mp
    intro x hx
    apply hw x _ hx
    rw [← LinearMap.BilinForm.orthogonal_orthogonal hn hs.isRefl W]
    intro y hy
    have he := h _ ((B.orthogonal W).add_mem hx hy)
    simp only [map_add,LinearMap.add_apply,h _ hx,h _ hy,hs.eq x y] at he
    change B y x = 0
    linear_combination he / 2
  exact ht (by rw [← LinearMap.BilinForm.orthogonal_orthogonal hn hs.isRefl W,he,
    LinearMap.BilinForm.orthogonal_bot])

omit [FiniteDimensional ℂ V] in
private theorem enlarge (hs : B.IsSymm)
    (W : Submodule ℂ V) (hw : ∀ x ∈ W, x ∈ B.orthogonal W → x = 0)
    {v : V} (hv : v ∈ B.orthogonal W) (hn : B v v ≠ 0) :
    let T := W ⊔ Submodule.span ℂ {v}
    W < T ∧ ∀ x ∈ T, x ∈ B.orthogonal T → x = 0 := by
  let T := W ⊔ Submodule.span ℂ {v}
  have hvT : v ∈ T := Submodule.mem_sup_right (Submodule.subset_span rfl)
  refine ⟨lt_of_le_not_ge le_sup_left fun hl => hn (hv v (hl hvT)),?_⟩
  intro x hx ho
  obtain ⟨w,hw',y,hy,rfl⟩ := Submodule.mem_sup.mp hx
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hy
  have hwv : B v w = 0 := (hs.eq v w).trans (hv w hw')
  have hc : B v (w+c • v) = 0 := ho v hvT
  rw [map_add,hwv,zero_add,map_smul,smul_eq_mul] at hc
  have hz := (mul_eq_zero.mp hc).resolve_right hn
  rw [hz,zero_smul,add_zero] at ho ⊢
  exact hw w hw' (fun z hz => ho z (Submodule.mem_sup_left hz))

theorem generated (hs : B.IsSymm) (hn : B.Nondegenerate) (hp : Preserved B G)
    (hall : ∀ v, Axis B G v) (e : V ≃ₗ[ℂ] V) (he : ∀ x y, B (e x) (e y) = B x y) :
    e ∈ G := by
  suffices aux : ∀ (d : ℕ) (W : Submodule ℂ V), finrank ℂ V ≤ finrank ℂ W + d →
      (∀ x ∈ W, x ∈ B.orthogonal W → x = 0) →
      ∀ g ∈ G, (∀ x ∈ W, g x = e x) → e ∈ G by
    exact aux (finrank ℂ V) ⊥ (by omega) (fun _ h _ => h) 1 G.one_mem
      (fun x hx => by rw [show x = 0 from hx,map_zero,map_zero])
  intro d
  induction d with
  | zero =>
    intro W h _ g hg heq
    have ht : W = ⊤ := Submodule.eq_of_le_of_finrank_le le_top
      (by simpa only [finrank_top,add_zero] using h)
    exact (show g = e from LinearEquiv.ext fun x => heq x (ht ▸ Submodule.mem_top)) ▸ hg
  | succ d ih =>
    intro W h hw g hg heq
    by_cases ht : W = ⊤
    · exact (show g = e from LinearEquiv.ext fun x => heq x (ht ▸ Submodule.mem_top)) ▸ hg
    obtain ⟨v,hv,hnv⟩ := complement B hs hn W hw ht
    obtain ⟨hl,ht'⟩ := enlarge B hs W hw hv hnv
    obtain ⟨s,hs',hsv,hsw⟩ := align B G hs hall ((hp g hg v v).trans (he v v).symm)
      ((hp g hg v v).trans_ne hnv)
    have hdim := Submodule.finrank_lt_finrank_of_lt hl
    refine ih _ (by exact (show finrank ℂ V ≤
      finrank ℂ ↥(W ⊔ Submodule.span ℂ {v}) + d by omega)) ht' _ (G.mul_mem hs' hg) ?_
    intro x hx
    obtain ⟨w,hw',y,hy,rfl⟩ := Submodule.mem_sup.mp hx
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hy
    have hwv : B v w = 0 := (hs.eq v w).trans (hv w hw')
    have hf := hsw (g w) ((hp g hg v w).trans hwv)
      (by rw [heq w hw',he,hwv])
    rw [LinearEquiv.mul_apply,map_add,map_smul,map_add,map_smul,hf,hsv,heq w hw',map_add,map_smul]

end
end BinomialPowerSums.OrthogonalClosure
