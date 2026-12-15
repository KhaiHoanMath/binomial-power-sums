import BinomialPowerSums.MiddleConstituent

/-! # Full systems of horizontal solutions descend to subquotients

On a stable subspace, restrict a spanning family. For a quotient, first
choose solutions whose restrictions to the kernel are independent and
span all the restricted solutions. Subtracting constant combinations
of these produces solutions factoring through the quotient. Independence
on the kernel shows that the resulting solutions span the quotient dual.
The proof uses no dimension or additional constant-field hypothesis.
-/

namespace BinomialPowerSums.PeriodSubquotient.Connection

open scoped Differential
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

universe u
variable {K L : Type*} {V W : Type u} [Field K] [Differential K] [Field L] [Differential L]
  [Algebra K L] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  {D : Connection K V} {E : Connection K W}

theorem FullSolutions.restrict (h : D.FullSolutions L) {S : Submodule K V}
    (hS : D.Stable S) : (D.restrict S hS).FullSolutions L := by
  intro f
  obtain ⟨g,hg⟩ := f.exists_extend
  rw [← hg]
  clear hg
  have hm := h g
  induction hm using Submodule.span_induction with
  | mem _ hp => exact Submodule.subset_span (show (D.restrict S hS).IsSolution _ from
      fun x => hp x.val)
  | zero => rw [LinearMap.zero_comp]; exact Submodule.zero_mem _
  | add _ _ _ _ ha hb => rw [LinearMap.add_comp]; exact Submodule.add_mem _ ha hb
  | smul a _ _ hv => rw [LinearMap.smul_comp]; exact Submodule.smul_mem _ _ hv

private theorem solution_sum_of_constants {ι : Type*} (u : ι → V →ₗ[K] L)
    (hu : ∀ i, D.IsSolution (u i)) (s : Finset ι) (a : ι → L)
    (ha : ∀ i ∈ s, (a i)′ = 0) : D.IsSolution (∑ i ∈ s, a i • u i) := by
  intro x
  rw [LinearMap.sum_apply,LinearMap.sum_apply,map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [LinearMap.smul_apply,LinearMap.smul_apply,smul_eq_mul,smul_eq_mul,Derivation.leibniz,
    ha i hi,smul_zero,add_zero,hu i,smul_eq_mul]

private theorem descend_vanishing {π : V →ₗ[K] W} (hπ : D.Horizontal E π)
    (hs : Function.Surjective π) {g : V →ₗ[K] L} (hg : D.IsSolution g)
    (hz : g.comp π.ker.subtype = 0) :
    ∃ f : W →ₗ[K] L, E.IsSolution f ∧ f.comp π = g := by
  obtain ⟨s,hs'⟩ := π.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hs)
  have he : (g.comp s).comp π = g := by
    apply LinearMap.ext
    intro x
    have hx : s (π x) - x ∈ π.ker := by
      rw [LinearMap.mem_ker,map_sub]
      exact sub_eq_zero.mpr (LinearMap.congr_fun hs' (π x))
    have hv : g (s (π x) - x) = 0 := LinearMap.congr_fun hz ⟨_,hx⟩
    exact sub_eq_zero.mp ((map_sub g _ _).symm.trans hv)
  refine ⟨g.comp s,?_,he⟩
  intro y
  obtain ⟨x,rfl⟩ := hs y
  rw [← hπ]
  change (((g.comp s).comp π) x)′ = ((g.comp s).comp π) (D.deriv x)
  rw [he,hg]

theorem FullSolutions.quotient (h : D.FullSolutions L) {π : V →ₗ[K] W}
    (hπ : D.Horizontal E π) (hs : Function.Surjective π) : E.FullSolutions L := by
  classical
  let v := fun f : {f : V →ₗ[K] L // D.IsSolution f} => f.val.comp π.ker.subtype
  obtain ⟨ι,b,_,hsp,hi⟩ := exists_linearIndependent' L v
  let u : ι → V →ₗ[K] L := fun i => (b i).val
  have hu : ∀ i, D.IsSolution (u i) := fun i => (b i).prop
  let S := Submodule.span L (Set.range u)
  let T := Submodule.span L {f : W →ₗ[K] L | E.IsSolution f}
  have decomp (g : V →ₗ[K] L) : ∃ p ∈ S, ∃ q ∈ T, g = p + q.comp π := by
    have hmem := h g
    induction hmem using Submodule.span_induction with
    | mem g hg =>
      have hm : g.comp π.ker.subtype ∈ Submodule.span L (Set.range (v ∘ b)) := by
        rw [hsp]
        exact Submodule.subset_span ⟨⟨g,hg⟩,rfl⟩
      obtain ⟨a,ha⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hm
      change ∑ i ∈ a.support, a i • (v ∘ b) i = g.comp π.ker.subtype at ha
      have hc := constants_of_solution_sum (D := D.restrict _ hπ.ker_stable)
        a.support a (v ∘ b) (fun i x => hu i x.val) hi (by rw [ha]; exact fun x => hg x.val)
      let p := ∑ i ∈ a.support, a i • u i
      have hp : D.IsSolution p := solution_sum_of_constants u hu _ _ hc
      have hz : (g-p).comp π.ker.subtype = 0 := by
        rw [LinearMap.sub_comp,sub_eq_zero]
        apply LinearMap.ext
        intro x
        rw [← ha,LinearMap.sum_apply]
        change _ = (∑ i ∈ a.support, a i • u i) x.val
        rw [LinearMap.sum_apply]
        rfl
      obtain ⟨q,hq,he⟩ := descend_vanishing hπ hs (g := g-p)
        (fun x => by rw [LinearMap.sub_apply, map_sub,hg x,hp x,LinearMap.sub_apply]) hz
      exact ⟨p,S.sum_mem (fun i _ => S.smul_mem _ (Submodule.subset_span (Set.mem_range_self i))),
        q,Submodule.subset_span hq,by rw [he,add_sub_cancel]⟩
    | zero => exact ⟨0,S.zero_mem,0,T.zero_mem,by simp⟩
    | add _ _ _ _ ha hb =>
      obtain ⟨p,hp,q,hq,rfl⟩ := ha
      obtain ⟨p',hp',q',hq',rfl⟩ := hb
      exact ⟨p+p',S.add_mem hp hp',q+q',T.add_mem hq hq',by rw [LinearMap.add_comp]; abel⟩
    | smul a _ _ hv =>
      obtain ⟨p,hp,q,hq,rfl⟩ := hv
      exact ⟨a • p,S.smul_mem _ hp,a • q,T.smul_mem _ hq,
        by rw [smul_add,LinearMap.smul_comp]⟩
  intro f
  obtain ⟨p,hp,q,hq,he⟩ := decomp (f.comp π)
  have hz : p = 0 := by
    obtain ⟨a,ha⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hp
    change ∑ i ∈ a.support, a i • u i = p at ha
    have hv : ∑ i ∈ a.support, a i • (v ∘ b) i = 0 := by
      apply LinearMap.ext
      intro x
      have hy := LinearMap.congr_fun he x.val
      rw [LinearMap.add_apply,LinearMap.comp_apply,LinearMap.comp_apply,
        show π x.val = 0 from x.prop,map_zero,map_zero,add_zero] at hy
      rw [LinearMap.sum_apply]
      have hh := (LinearMap.congr_fun ha x.val).trans hy.symm
      rw [LinearMap.sum_apply] at hh
      exact hh
    rw [← ha]
    exact Finset.sum_eq_zero fun i hi' => by rw [linearIndependent_iff'.mp hi _ _ hv i hi',zero_smul]
  rw [hz,zero_add] at he
  have hfg : f = q := by
    apply LinearMap.ext
    intro y
    obtain ⟨x,rfl⟩ := hs y
    exact LinearMap.congr_fun he x
  rw [hfg]
  exact hq

theorem FullSolutions.subquotient (h : D.FullSolutions L) (hE : E.IsSubquotientOf D) :
    E.FullSolutions L := by
  obtain ⟨_,hS,_,hπ,hs⟩ := hE
  exact (h.restrict hS).quotient hπ hs

end
end BinomialPowerSums.PeriodSubquotient.Connection
