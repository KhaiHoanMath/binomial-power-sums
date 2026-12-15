import BinomialPowerSums.MiddleConstituent

/-!
# Separation of inequivalent simple differential modules

In a finite sum of horizontal evaluations, pass to the quotient by
one image. Induction puts each remaining summand in that image. A
nonzero intersection would give an isomorphism of the two simple
source modules. The ambient connection can be infinite-dimensional,
and the evaluations may vanish.
-/

namespace BinomialPowerSums.SeedMixture

open PeriodSubquotient
open scoped Differential
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {K U V W : Type} [Field K] [Differential K]
  [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]
  {D : Connection K U} {E : Connection K V} {F : Connection K W}

/-- Exclusion of horizontal isomorphisms. -/
def Inequivalent (D : Connection K U) (E : Connection K V) : Prop :=
  ∀ e : U ≃ₗ[K] V, ¬D.Horizontal E e.toLinearMap

theorem Inequivalent.symm (hne : Inequivalent D E) : Inequivalent E D := by
  intro e he
  apply hne e.symm
  intro x
  apply e.injective
  change e (e.symm _) = e (E.deriv (e.symm x))
  rw [e.apply_symm_apply,show e (E.deriv (e.symm x)) = D.deriv (e (e.symm x))
    from he _,e.apply_symm_apply]

theorem injective_of_simple (hD : D.Simple) {f : U →ₗ[K] W}
    (hf : D.Horizontal F f) {x : U} (hx : f x ≠ 0) : Function.Injective f := by
  rcases hD.2 (LinearMap.ker f) hf.ker_stable with h|h
  · exact LinearMap.ker_eq_bot.mp h
  · exact (hx (LinearMap.mem_ker.mp (show x ∈ LinearMap.ker f by rw [h]; trivial))).elim

/-- The image of one simple module intersects the image of an
inequivalent simple module trivially. -/
theorem zero_of_mem_range (hD : D.Simple) (hE : E.Simple) (hne : Inequivalent D E)
    {f : U →ₗ[K] W} {g : V →ₗ[K] W} (hf : D.Horizontal F f) (hg : E.Horizontal F g)
    {x : U} (hx : f x ∈ LinearMap.range g) : f x = 0 := by
  by_contra hn
  have ht : (LinearMap.range g).comap f = ⊤ := by
    rcases hD.2 _ (hf.comap_stable hg.range_stable) with h|h
    · have hmem : x ∈ (LinearMap.range g).comap f := hx
      rw [h,Submodule.mem_bot] at hmem
      exact (hn (by rw [hmem,map_zero])).elim
    · exact h
  obtain ⟨y,hy⟩ := hx
  have hi := injective_of_simple hE hg (show g y ≠ 0 by rw [hy]; exact hn)
  let e := LinearEquiv.ofInjective g hi
  let j : U →ₗ[K] V := e.symm.toLinearMap.comp
    (f.codRestrict (LinearMap.range g) (fun z => by
      change z ∈ (LinearMap.range g).comap f
      rw [ht]
      trivial))
  have hj (z : U) : g (j z) = f z := by
    change ((e (e.symm ⟨f z,_⟩)) : W) = f z
    rw [e.apply_symm_apply]
  have hhor : D.Horizontal E j := by
    intro z
    apply hi
    rw [hj,hg,hj,hf]
  have hn' : j x ≠ 0 := by
    intro h
    exact hn (by rw [← hj,h,map_zero])
  have hs : Function.Surjective j := by
    rcases hE.2 _ hhor.range_stable with h|h
    · have hmem : j x ∈ LinearMap.range j := ⟨_,rfl⟩
      rw [h,Submodule.mem_bot] at hmem
      exact (hn' hmem).elim
    · exact LinearMap.range_eq_top.mp h
  exact hne (LinearEquiv.ofBijective j ⟨injective_of_simple hD hhor hn',hs⟩) hhor

variable {ι : Type*} {M : ι → Type} [∀ i,AddCommGroup (M i)] [∀ i,Module K (M i)]

/-- Any finite relation can be separated by simple isomorphism class.
Here there is one representative per class. -/
theorem separate_evaluations (A : ∀ i, Connection K (M i))
    (hs : ∀ i, (A i).Simple) (hne : Pairwise fun i j => Inequivalent (A i) (A j))
    (s : Finset ι) (x : ∀ i, M i)
    {W : Type} [AddCommGroup W] [Module K W] (F : Connection K W)
    (φ : ∀ i, M i →ₗ[K] W) (hφ : ∀ i, (A i).Horizontal F (φ i))
    (hz : ∑ i ∈ s, φ i (x i) = 0) :
    ∀ i ∈ s, φ i (x i) = 0 := by
  classical
  induction s using Finset.induction_on generalizing W with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha] at hz
    let S := LinearMap.range (φ a)
    let G := F.quotient S (hφ a).range_stable
    have hq : S.mkQ (φ a (x a)) = 0 :=
      (Submodule.Quotient.mk_eq_zero S).mpr ⟨_,rfl⟩
    have hz' := congrArg S.mkQ hz
    rw [map_add,hq,zero_add,map_sum,map_zero] at hz'
    have ht := ih G (fun i => S.mkQ.comp (φ i)) (by
      intro i z
      rw [LinearMap.comp_apply,hφ]
      rfl) hz'
    have hu (i) (hi : i ∈ s) : φ i (x i) = 0 := by
      apply zero_of_mem_range (hs i) (hs a) (hne (fun he => ha (he ▸ hi))) (hφ i) (hφ a)
      exact (Submodule.Quotient.mk_eq_zero S).mp (ht i hi)
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl|h
    · rwa [Finset.sum_eq_zero hu,add_zero] at hz
    · exact hu i h

end
end BinomialPowerSums.SeedMixture
