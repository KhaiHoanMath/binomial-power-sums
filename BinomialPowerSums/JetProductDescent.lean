import BinomialPowerSums.AutomorphismConstantDescent
import BinomialPowerSums.JetOrbitExact

/-!
# Descent from an independently acting field

Suppose a family of automorphisms acts on A inside S and its fixed
field in A is K. Linear equations with fixed entries that can be
solved over A can be solved over K, preserving a single inequation.
Consequently adjoining A to a field T fixed pointwise introduces no
new invariants. We also descend polynomial relations this way.
-/

namespace BinomialPowerSums.JetProduct

noncomputable section
open Set
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 6000

variable {K S : Type} [Field K] [Field S] [Algebra K S]


variable {A : IntermediateField K S} {H : Set (S ≃ₐ[K] S)}

structure Acts (A : IntermediateField K S) (H : Set (S ≃ₐ[K] S)) : Prop where
  stable : ∀ g ∈ H, ∀ x : S, g x ∈ A ↔ x ∈ A
  fixed : ∀ x ∈ A, (∀ g ∈ H, g x = x) → ∃ c : K, x = algebraMap K S c

def Fixes (H : Set (S ≃ₐ[K] S)) (T : IntermediateField K S) :=
  ∀ g ∈ H, ∀ x ∈ T, g x = x

namespace Acts

def restrict (h : Acts A H) (g : H) : A ≃ₐ[K] A where
  toFun x := ⟨g.val x,(h.stable g.val g.prop x).mpr x.prop⟩
  invFun y := ⟨g.val.symm y,(h.stable g.val g.prop _).mp (by simp)⟩
  left_inv x := Subtype.ext (g.val.symm_apply_apply x)
  right_inv y := Subtype.ext (g.val.apply_symm_apply y)
  map_mul' x y := Subtype.ext (map_mul g.val (x : S) (y : S))
  map_add' x y := Subtype.ext (map_add g.val (x : S) (y : S))
  commutes' c := Subtype.ext (g.val.commutes c)

variable {I : Type} [Fintype I]

theorem descend (h : Acts A H) (x y : I → S)
    (hx : ∀ g ∈ H, ∀ i, g (x i) = x i)
    (a : I → A) (ha : (∑ i, (a i : S) * x i) = 0)
    (hy : (∑ i, (a i : S) * y i) ≠ 0) :
    ∃ c : I → K, (∑ i, algebraMap K S (c i) * x i) = 0 ∧
      (∑ i, algebraMap K S (c i) * y i) ≠ 0 := by
  let X := Fintype.linearCombination A x
  let Y := Fintype.linearCombination A y
  have hk : a ∈ X.ker := LinearMap.mem_ker.mpr ha
  have ht (g : H) (u : I → A) (hu : u ∈ X.ker) :
      (fun i => restrict h g (u i)) ∈ X.ker := by
    have e := congrArg g.val (show (∑ i, (u i : S) * x i) = 0 from hu)
    simp only [map_sum,map_mul,map_zero,hx g.val g.prop] at e
    exact e
  have hf (z : A) (hz : ∀ g : H, restrict h g z = z) :
      ∃ c : K, z = algebraMap K A c := by
    obtain ⟨c,hc⟩ := h.fixed z z.prop (fun g hg => congrArg Subtype.val (hz ⟨g,hg⟩))
    exact ⟨c,Subtype.ext hc⟩
  by_contra! hn
  have hl : X.ker ≤ Y.ker := by
    rw [AutomorphismConstants.eq_span_base_coordinates _ hf _ ht]
    apply Submodule.span_le.mpr
    intro u hu
    obtain ⟨hu,hc⟩ := hu
    choose c he using hc
    have he' (i) : (u i : S) = algebraMap K S (c i) := congrArg Subtype.val (he i)
    change (∑ i, (u i : S) * x i) = 0 at hu
    change (∑ i, (u i : S) * y i) = 0
    simp only [he'] at hu ⊢
    exact hn c hu
  exact hy (hl hk)


open MvPolynomial

omit [Fintype I] in
theorem independent (h : Acts A H) (x : I → S) (hi : AlgebraicIndependent K x)
    (hx : ∀ g ∈ H, ∀ i, g (x i) = x i) : AlgebraicIndependent A x := by
  classical
  rw [algebraicIndependent_iff]
  intro p hp
  by_contra hn
  obtain ⟨m,hm⟩ := support_nonempty.mpr hn
  let z (d : I →₀ ℕ) := d.prod fun i k => x i ^ k
  let u (d : ↥p.support) := z d.val
  have hf (g : S ≃ₐ[K] S) (hg : g ∈ H) (d : ↥p.support) : g (u d) = u d := by
    simp only [u,z,Finsupp.prod,map_prod,map_pow,hx g hg]
  have he : (∑ i : ↥p.support, ((coeff i.val p : A) : S) * u i) = 0 := by
    rw [as_sum p] at hp
    rw [map_sum,Finset.sum_subtype p.support (p:=fun d => d ∈ p.support) (fun _ => Iff.rfl)] at hp
    simp only [aeval_monomial] at hp
    exact hp
  let j : ↥p.support := ⟨m,hm⟩
  let y : ↥p.support → S := Pi.single j 1
  have hy : (∑ i : ↥p.support, ((coeff i.val p : A) : S) * y i) ≠ 0 := by
    simp only [y,Pi.single_apply,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,
      if_true]
    exact fun h0 => mem_support_iff.mp hm (Subtype.ext h0)
  obtain ⟨c,hc,hne⟩ := h.descend u y hf (fun d => coeff d.val p) he hy
  let Q := ∑ i : ↥p.support, monomial i.val (c i)
  have hq : Q = 0 := by
    apply algebraicIndependent_iff.mp hi
    simp only [Q,map_sum,aeval_monomial]
    exact hc
  have hz : c j = 0 := by
    have heq := congrArg (coeff j.val) hq
    simpa [Q,coeff_sum,coeff_monomial,Subtype.val_inj] using heq
  apply hne
  simp [y,Pi.single_apply,hz]

end Acts
end
end BinomialPowerSums.JetProduct
