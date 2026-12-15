import BinomialPowerSums.KatzCoherentAction
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Algebra.MonoidAlgebra.Basic

/-!
# Polynomial actions at the vertices of the coordinate cover

At the i-th vertex every admissible Laurent monomial is a product of
powers of Xⱼ/Xᵢ. The resulting polynomial-ring action allows us to use
the Hilbert basis theorem to control kernels of presentations.
-/

namespace BinomialPowerSums.KatzCoherent

open Finset KatzTwist
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 8000

variable {σ R : Type} [Fintype σ] [LinearOrder σ] [CommRing R]
variable {F G : Presheaf σ R} {s t : Finset σ} {a b : σ → ℤ} {i j : σ}

def weight (i : σ) (m : σ →₀ ℕ) : σ → ℤ := ∑ j, m j • ratio i j

@[simp] theorem weight_zero (i : σ) : weight i 0 = 0 := by simp [weight]

theorem weight_add (i : σ) (m n : σ →₀ ℕ) : weight i (m+n) = weight i m + weight i n := by
  simp [weight,add_smul,sum_add_distrib]

theorem admissible_weight (i : σ) (m : σ →₀ ℕ) : Admissible {i} (weight i m) := by
  unfold weight
  induction (univ : Finset σ) using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [sum_insert hj]
    exact ((admissible_ratio (mem_singleton_self i) j).nsmul _).add ih

theorem weight_of_ne (i : σ) (m : σ →₀ ℕ) {j : σ} (h : j ≠ i) :
    weight i m j = (m j : ℤ) := by
  simp [weight,sum_apply,ratio,Pi.single_apply,h]

theorem exists_weight (ha : Admissible {i} a) : ∃ m, weight i m = a := by
  let m : σ →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun j => (a j).toNat)
  have hne : ∀ j, j ≠ i → weight i m j = a j := by
    intro j h
    rw [weight_of_ne i m h]
    exact Int.toNat_of_nonneg (ha.2 j (by simpa))
  refine ⟨m,?_⟩
  funext j
  by_cases hj : j = i
  · subst j
    have heq : (∑ j ∈ univ.erase i, weight i m j) = ∑ j ∈ univ.erase i, a j :=
      sum_congr rfl fun j hj => hne j (mem_erase.mp hj).1
    have hh : ∑ j, weight i m j = ∑ j, a j := (admissible_weight i m).1.trans ha.1.symm
    rw [←add_sum_erase _ _ (mem_univ i),←add_sum_erase _ a (mem_univ i),heq] at hh
    exact add_right_cancel hh
  exact hne _ hj

namespace Action
variable (A : Action F)

def monoHom (i : σ) : Multiplicative (σ →₀ ℕ) →* Module.End R (F.M {i}) where
  toFun m := A.act {i} (weight i m.toAdd)
  map_one' := by
    change A.act {i} (weight i 0) = 1
    rw [weight_zero]
    exact LinearMap.ext (A.one _)
  map_mul' m n := by
    change A.act {i} (weight i (m.toAdd+n.toAdd)) = _
    rw [weight_add]
    exact LinearMap.ext (A.add (admissible_weight i m.toAdd) (admissible_weight i n.toAdd))

def polyHom (i : σ) : MvPolynomial σ R →ₐ[R] Module.End R (F.M {i}) :=
  AddMonoidAlgebra.lift R _ _ (A.monoHom i)

@[instance_reducible] def polyModule (i : σ) : Module (MvPolynomial σ R) (F.M {i}) :=
  Module.compHom _ (A.polyHom i).toRingHom

theorem poly_monomial (i : σ) (m : σ →₀ ℕ) (r : R) (x : F.M {i}) :
    letI := A.polyModule i
    MvPolynomial.monomial m r • x = r • A.act {i} (weight i m) x := by
  let _ := A.polyModule i
  change (AddMonoidAlgebra.lift R _ _ (A.monoHom i) (AddMonoidAlgebra.single m r)) x = _
  rw [AddMonoidAlgebra.lift_single]
  rfl

theorem poly_scalar (i : σ) (r : R) (x : F.M {i}) :
    letI := A.polyModule i
    MvPolynomial.monomial (0 : σ →₀ ℕ) r • x = r • x := by
  let _ := A.polyModule i
  rw [A.poly_monomial,weight_zero,A.one]

theorem poly_act (i : σ) (ha : Admissible {i} a) (x : F.M {i}) :
    letI := A.polyModule i
    ∃ p : MvPolynomial σ R, p • x = A.act {i} a x := by
  let _ := A.polyModule i
  obtain ⟨m,rfl⟩ := exists_weight ha
  exact ⟨MvPolynomial.monomial m 1, by rw [A.poly_monomial,one_smul]⟩

theorem poly_stable (i : σ) (U : Submodule R (F.M {i}))
    (hu : ∀ w, Admissible {i} w → ∀ x ∈ U, A.act {i} w x ∈ U)
    (x : F.M {i}) (hx : x ∈ U) (p : MvPolynomial σ R) :
    letI := A.polyModule i
    p • x ∈ U := by
  let _ := A.polyModule i
  induction p using MvPolynomial.induction_on' with
  | monomial m r =>
    rw [A.poly_monomial]
    exact U.smul_mem _ (hu _ (admissible_weight _ _) x hx)
  | add f g hf hg => rw [add_smul]; exact U.add_mem hf hg

omit [LinearOrder σ] in
theorem generated_stable (u : Finset (F.M s)) (ha : Admissible s a)
    {x} (hx : x ∈ A.Generated s u) : A.act s a x ∈ A.Generated s u := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨y,hy,b,hb,rfl⟩ := hx
    exact Submodule.subset_span ⟨y,hy,a+b,ha.add hb,A.add ha hb _⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul _ _ _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx

omit [LinearOrder σ] in
theorem mem_generated (u : Finset (F.M s)) {x} (hx : x ∈ u) : x ∈ A.Generated s u :=
  Submodule.subset_span ⟨x,hx,0,admissible_zero s,A.one s x⟩

theorem mem_polySpan (i : σ) (u : Finset (F.M {i})) (x : F.M {i}) :
    letI := A.polyModule i
    x ∈ Submodule.span (MvPolynomial σ R) (u : Set (F.M {i})) ↔ x ∈ A.Generated {i} u := by
  let _ := A.polyModule i
  let S := Submodule.span (MvPolynomial σ R) (u : Set (F.M {i}))
  constructor
  · intro hx
    induction hx using Submodule.span_induction with
    | mem x hx => exact A.mem_generated _ hx
    | zero => exact Submodule.zero_mem _
    | add _ _ _ _ hx hy => exact Submodule.add_mem _ hx hy
    | smul r x _ hx =>
      exact A.poly_stable i _ (fun _ h _ hy => A.generated_stable _ h hy) _ hx r
  · intro hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨y,hy,w,hw,rfl⟩ := hx
      obtain ⟨p,hp⟩ := A.poly_act i hw y
      rw [←hp]
      exact S.smul_mem _ (Submodule.subset_span hy)
    | zero => exact S.zero_mem
    | add _ _ _ _ hx hy => exact S.add_mem hx hy
    | smul r x _ hx => rw [←A.poly_scalar i]; exact S.smul_mem _ hx

theorem finite_polyModule (i : σ) (h : ∃ u, A.Generated {i} u = ⊤) :
    letI := A.polyModule i
    Module.Finite (MvPolynomial σ R) (F.M {i}) := by
  let _ := A.polyModule i
  obtain ⟨u,hu⟩ := h
  apply Module.finite_def.mpr
  refine ⟨u,?_⟩
  exact top_unique fun x _ => (A.mem_polySpan i u x).mpr (by rw [hu]; trivial)

theorem generated_of_finite (i : σ) (h :
    letI := A.polyModule i
    Module.Finite (MvPolynomial σ R) (F.M {i})) : ∃ u, A.Generated {i} u = ⊤ := by
  let _ := A.polyModule i
  obtain ⟨u,hu⟩ := Module.finite_def.mp h
  refine ⟨u,?_⟩
  exact top_unique fun x _ => (A.mem_polySpan i u x).mp (by rw [hu]; trivial)

end Action

end
end BinomialPowerSums.KatzCoherent
