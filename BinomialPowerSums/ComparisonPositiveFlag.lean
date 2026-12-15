import BinomialPowerSums.SimpleConstituentSerre

/-! # Vectors killed by products of first order differential operators

An element is killed by a finite product of operators ∇−c iff it
belongs to the inductive predicate below. The vectors so obtained
form a differential subspace, even in an infinite-dimensional
ambient module. This condition passes through arbitrary horizontal
subquotients and is preserved by horizontal bilinear operations.
-/

namespace BinomialPowerSums.AffineComparison
open PeriodSubquotient
open scoped Differential
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {K V W U : Type} [Field K] [Differential K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] [AddCommGroup U] [Module K U]
  {D : Connection K V} {E : Connection K W} {F : Connection K U}

/-- A finite ordered string of monic first-order factors annihilates x. -/
inductive Split (D : Connection K V) : V → Prop
  | zero : Split D 0
  | step (x : V) (c : K) (h : Split D (D.deriv x - c • x)) : Split D x

namespace Split

variable {x y : V}

theorem smul (hx : Split D x) (a : K) : Split D (a • x) := by
  by_cases ha : a = 0
  · rw [ha,zero_smul]
    exact .zero
  induction hx with
  | zero => rw [smul_zero]; exact .zero
  | step x c _ ih =>
    apply Split.step _ (a′ / a + c)
    have he : D.deriv (a • x) - (a′ / a + c) • a • x = a • (D.deriv x - c • x) := by
      rw [D.leibniz,smul_smul,add_mul,div_mul_cancel₀ _ ha,add_smul,
        smul_sub,smul_smul,mul_comm a c]
      abel
    rw [he]
    exact ih

private theorem add_right (hx : Split D x) {S : Submodule K V} (hs : D.Stable S)
    (ht : ∀ y ∈ S, Split D y) (hy : y ∈ S) : Split D (x+y) := by
  induction hx generalizing y with
  | zero => rw [zero_add]; exact ht y hy
  | step x c _ ih =>
    apply Split.step _ c
    rw [map_add,smul_add,add_sub_add_comm]
    exact ih (S.sub_mem (hs _ hy) (S.smul_mem c hy))

/-- Each split vector admits a stable subspace consisting entirely of
split vectors. The construction successively adjoins single lines. -/
theorem stable_subspace (hx : Split D x) :
    ∃ S : Submodule K V, D.Stable S ∧ x ∈ S ∧ ∀ y ∈ S, Split D y := by
  induction hx with
  | zero =>
    refine ⟨⊥,?_,Submodule.zero_mem _,?_⟩
    · intro x hx
      rw [show x = 0 from hx,map_zero]
      exact Submodule.zero_mem _
    · intro y hy
      rw [show y = 0 from hy]
      exact .zero
  | step x c h ih =>
    obtain ⟨S,hs,hx,ht⟩ := ih
    let T := Submodule.span K {x} ⊔ S
    have hT : x ∈ T := Submodule.mem_sup_left (Submodule.subset_span (Set.mem_singleton x))
    have hi : S ≤ T := le_sup_right
    refine ⟨T,?_,hT,?_⟩
    · intro y hy
      obtain ⟨v,hv,w,hw,rfl⟩ := Submodule.mem_sup.mp hy
      obtain ⟨b,rfl⟩ := Submodule.mem_span_singleton.mp hv
      have hd : D.deriv x ∈ T := by
        simpa only [sub_add_cancel] using T.add_mem (hi hx) (T.smul_mem c hT)
      rw [map_add,D.leibniz]
      exact T.add_mem (T.add_mem (T.smul_mem _ hT) (T.smul_mem _ hd)) (hi (hs _ hw))
    · intro y hy
      obtain ⟨v,hv,w,hw,rfl⟩ := Submodule.mem_sup.mp hy
      obtain ⟨b,rfl⟩ := Submodule.mem_span_singleton.mp hv
      exact add_right ((Split.step x c h).smul b) hs ht hw

theorem add (hx : Split D x) (hy : Split D y) : Split D (x+y) := by
  obtain ⟨S,hs,hy,ht⟩ := hy.stable_subspace
  exact hx.add_right hs ht hy

theorem horizontal (hx : Split D x) {g : V →ₗ[K] W} (hg : D.Horizontal E g) :
    Split E (g x) := by
  induction hx with
  | zero => rw [map_zero]; exact .zero
  | step x c _ ih =>
    apply Split.step _ c
    rwa [map_sub,map_smul,hg x] at ih

theorem of_horizontal_injective {g : V →ₗ[K] W} (hg : D.Horizontal E g)
    (hi : Function.Injective g) (hx : Split E (g x)) : Split D x := by
  generalize he : g x = y at hx
  induction hx generalizing x with
  | zero =>
    rw [hi (he.trans (map_zero g).symm)]
    exact .zero
  | step y c _ ih =>
    apply Split.step _ c
    apply ih
    rw [map_sub,map_smul,hg x, he]

theorem bilinear (b : V →ₗ[K] W →ₗ[K] U)
    (hb : ∀ x y, F.deriv (b x y) = b (D.deriv x) y + b x (E.deriv y))
    {y : W} (hx : Split D x) (hy : Split E y) : Split F (b x y) := by
  induction hx generalizing y with
  | zero => rw [map_zero,LinearMap.zero_apply]; exact .zero
  | step x c hc ih =>
    induction hy with
    | zero => rw [map_zero]; exact .zero
    | step y d hd jh =>
      apply Split.step _ (c+d)
      rw [hb,add_smul,add_sub_add_comm]
      have h := ih (Split.step y d hd)
      rw [map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply] at h
      rw [map_sub,map_smul] at jh
      exact h.add jh

end Split

/-- A split ambient connection passes the factorization property to
every differential subquotient. -/
theorem split_subquotient (h : E.IsSubquotientOf D) (hx : ∀ x, Split D x) (y : W) :
    Split E y := by
  obtain ⟨S,hs,g,hg,hg'⟩ := h
  obtain ⟨x,rfl⟩ := hg' y
  exact (Split.of_horizontal_injective (D.horizontal_restrict S hs)
    S.subtype_injective (hx x)).horizontal hg

/-- A simple module admitting one nonzero split vector has rank one. -/
theorem rank_one (hs : D.Simple) {x : V} (hx : Split D x) (hn : x ≠ 0) :
    Module.finrank K V = 1 := by
  induction hx with
  | zero => exact (hn rfl).elim
  | step x c _ ih =>
    by_cases h : D.deriv x - c • x = 0
    · let S := Submodule.span K {x}
      have hS : D.Stable S := by
        intro y hy
        obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hy
        rw [D.leibniz,sub_eq_zero.mp h]
        exact S.add_mem (S.smul_mem _ (Submodule.mem_span_singleton_self _))
          (S.smul_mem _ (S.smul_mem _ (Submodule.mem_span_singleton_self _)))
      rcases hs.2 S hS with hbot|htop
      · exact (hn (Submodule.span_singleton_eq_bot.mp hbot)).elim
      · have hr := finrank_span_singleton (K := K) hn
        rw [show Submodule.span K {x} = ⊤ from htop,finrank_top] at hr
        exact hr
    · exact ih h

end
end BinomialPowerSums.AffineComparison
