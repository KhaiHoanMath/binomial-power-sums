import BinomialPowerSums.KatzCoherentKernels

/-! # Finite sums of coherent diagrams and uniform powers -/

namespace BinomialPowerSums.KatzCoherent

open Finset KatzTwist
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 8000

variable {σ R : Type} [Fintype σ] [LinearOrder σ] [CommRing R]
variable {F G : Presheaf σ R} {s t : Finset σ} {a b : σ → ℤ} {i j : σ}

/-- Finite simultaneous denominator clearing. -/
theorem uniform {I : Type} [Finite I] {P : I → ℕ → Prop}
    (h : ∀ i, ∃ n, P i n) (hm : ∀ i n m, P i n → P i (m+n)) : ∃ n, ∀ i, P i n := by
  classical
  let _ := Fintype.ofFinite I
  choose n hn using h
  let N := univ.sup n
  refine ⟨N,fun i => ?_⟩
  have hle : n i ≤ N := le_sup (f := n) (mem_univ i)
  obtain ⟨m,hm'⟩ := Nat.exists_eq_add_of_le hle
  rw [hm',add_comm]
  exact hm _ _ _ (hn i)

namespace Action
variable {A : Action F} {B : Action G} {f : Presheaf.Hom F G}

theorem extend_more (A : Action F) {n : ℕ} (hi : i ∈ s) (j : σ) (x : F.M (insert j s))
    (m : ℕ) (h : ∃ y, F.res (subset_insert j s) y = A.act (insert j s) (n • ratio i j) x) :
    ∃ y, F.res (subset_insert j s) y = A.act (insert j s) ((m+n) • ratio i j) x := by
  obtain ⟨y,hy⟩ := h
  have hr := admissible_ratio hi j
  have hr' := hr.mono (subset_insert j s)
  refine ⟨A.act s (m • ratio i j) y, ?_⟩
  rw [←A.nat (hr.nsmul m),hy,add_smul,A.add (hr'.nsmul m) (hr'.nsmul n)]

theorem kill_more (A : Action F) {n : ℕ} (hi : i ∈ s) (j : σ) (y : F.M s)
    (m : ℕ) (h : A.act s (n • ratio i j) y = 0) :
    A.act s ((m+n) • ratio i j) y = 0 := by
  have hr := admissible_ratio hi j
  rw [add_smul,A.add (hr.nsmul m) (hr.nsmul n),h,map_zero]

variable {I : Type} {D : I → Presheaf σ R} (E : ∀ i, Action (D i))

def prod : Action (Presheaf.prod D) where
  act s a := LinearMap.pi fun k => ((E k).act s a).comp (LinearMap.proj k)
  one s x := funext fun k => (E k).one s (x k)
  add ha hb x := funext fun k => (E k).add ha hb (x k)
  nat ha h x := funext fun k => (E k).nat ha h (x k)

omit [LinearOrder σ] in
theorem proj_compatible (k : I) : (prod E).Compatible (E k) (Presheaf.proj D k) :=
  fun _ _ => rfl

theorem coherent_prod [Fintype I] [IsNoetherianRing R] (h : ∀ k, (E k).Coherent) :
    (prod E).Coherent where
  empty x := funext fun k => (h k).empty (x k)
  fg i := by
    let _ := (prod E).polyModule i
    let _ : ∀ k, Module (MvPolynomial σ R) ((D k).M {i}) := fun k => (E k).polyModule i
    have : ∀ k, Module.Finite (MvPolynomial σ R) ((D k).M {i}) :=
      fun k => (E k).finite_polyModule i ((h k).fg i)
    let φ : (Presheaf.prod D).M {i} →ₗ[MvPolynomial σ R] (∀ k, (D k).M {i}) :=
      LinearMap.pi fun k => polyApp (proj_compatible E k) i
    apply (prod E).generated_of_finite i
    exact Module.Finite.of_injective φ (fun _ _ h => h)
  extend := by
    intro s i hi j x
    obtain ⟨n,hn⟩ := uniform (fun k => (h k).extend hi j (x k)) fun k _ m =>
      (E k).extend_more hi j (x k) m
    choose y hy using hn
    exact ⟨n,y,funext hy⟩
  kill := by
    intro s i hi j y hy
    obtain ⟨n,hn⟩ := uniform (fun k => (h k).kill hi j (y k) (congrFun hy k)) fun k _ m =>
      (E k).kill_more hi j (y k) m
    exact ⟨n,funext hn⟩

end Action

end
end BinomialPowerSums.KatzCoherent
