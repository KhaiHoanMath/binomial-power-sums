import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.Ring
import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic.Abel
import Mathlib.Algebra.Group.Pi.Lemmas
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Data.Finset.NoncommProd
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Module.Basic
import BinomialPowerSums.Spectra
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! # Pointwise stabilizers of classical groups

For an arbitrary subspace `W` and a vector outside it, we compute the
drop in dimension of the infinitesimal stabilizer on fixing that vector.
The argument does not assume that the restriction of the form to `W`
is nondegenerate. This is the tangent-space calculation of §12.
-/

namespace BinomialPowerSums.CompanionJets

open Module Submodule

noncomputable section

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  (B : V ≃ₗ[K] Dual K V) (W : Submodule K V) (v : V)

/-- Endomorphisms skew-adjoint for the pairing that vanish on `W`. -/
def infinitesimal : Submodule K (Module.End K V) where
  carrier := {X | (∀ w ∈ W, X w = 0) ∧ ∀ a b, B (X a) b + B a (X b) = 0}
  zero_mem' := by simp
  add_mem' := by
    rintro X Y ⟨hX, hx⟩ ⟨hY, hy⟩
    refine ⟨fun w hw ↦ by simp [hX w hw, hY w hw], fun a b ↦ ?_⟩
    simp only [LinearMap.add_apply, map_add]
    rw [add_add_add_comm, hx, hy, zero_add]
  smul_mem' := by
    rintro c X ⟨hX, hx⟩
    refine ⟨fun w hw ↦ by simp [hX w hw], fun a b ↦ ?_⟩
    simp only [LinearMap.smul_apply, map_smul, ← smul_add, hx, smul_zero]

/-- Evaluate an infinitesimal transformation at `v` and use the form to
identify the resulting vector with a covector. -/
def tangentMap : infinitesimal B W →ₗ[K] Dual K V where
  toFun X := B (X.val v)
  map_add' X Y := by change B (X.val v + Y.val v) = _; exact map_add B _ _
  map_smul' c X := by change B (c • X.val v) = _; exact map_smul B _ _

private theorem normalized_dual (hv : v ∉ W) :
    ∃ l : Dual K V, l v = 1 ∧ ∀ w ∈ W, l w = 0 := by
  obtain ⟨g, hgv, hg⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hv inferInstance
  refine ⟨(g v)⁻¹ • g, by simp [hgv], ?_⟩
  intro w hw
  have h : g w ∈ W.map g := ⟨w, hw, rfl⟩
  rw [hg, mem_bot] at h
  simp [h]

variable {B W v}

/-- A prescribed first row extends to a symmetric or alternating form
vanishing on `W`. Here `orth = true` is the orthogonal case, in which
the constructed form is alternating. -/
private theorem extend_row (orth : Bool) (hv : v ∉ W) (φ : Dual K V)
    (hw : ∀ w ∈ W, φ w = 0) (hvφ : orth = true → φ v = 0) :
    ∃ T : V →ₗ[K] Dual K V, T v = φ ∧ (∀ w ∈ W, T w = 0) ∧
      ∀ x y, T x y + (if orth then T y x else -T y x) = 0 := by
  obtain ⟨l, hl, hlw⟩ := normalized_dual W v hv
  cases orth with
  | true =>
    refine ⟨l.smulRight φ - φ.smulRight l, by simp [hl, hvφ rfl],
      fun w h ↦ by simp [hlw w h, hw w h], ?_⟩
    intro x y
    simp only [LinearMap.sub_apply, LinearMap.smulRight_apply, LinearMap.smul_apply,
      smul_eq_mul, if_true]
    ring
  | false =>
    refine ⟨l.smulRight φ + (φ - (φ v) • l).smulRight l, by simp [hl],
      fun w h ↦ by simp [hlw w h, hw w h], ?_⟩
    intro x y
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smulRight_apply,
      LinearMap.smul_apply, smul_eq_mul, Bool.false_eq_true, if_false]
    ring

/-- The range is the annihilator of the old span in the symplectic
case, and of the enlarged span in the orthogonal case. -/
theorem tangentMap_range [CharZero K] (orth : Bool)
    (hsym : ∀ x y, B x y = if orth then B y x else -B y x) (hv : v ∉ W) :
    LinearMap.range (tangentMap B W v) =
      (if orth then W ⊔ span K {v} else W).dualAnnihilator := by
  ext φ
  rw [LinearMap.mem_range, mem_dualAnnihilator]
  constructor
  · rintro ⟨X, rfl⟩
    change ∀ w ∈ _, B (X.val v) w = 0
    have hw (w : V) (h : w ∈ W) : B (X.val v) w = 0 := by
      simpa [X.property.1 w h] using X.property.2 v w
    cases orth with
    | false => exact hw
    | true =>
      have hself : B (X.val v) v = 0 := by
        have ht := X.property.2 v v
        rw [hsym v (X.val v), if_pos rfl, ← two_mul] at ht
        exact (mul_eq_zero.mp ht).resolve_left two_ne_zero
      intro w h
      obtain ⟨w₁, hw₁, w₂, hw₂, rfl⟩ := Submodule.mem_sup.mp h
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw₂
      simp [hw w₁ hw₁, hself]
  · intro h
    have hW : W ≤ (if orth then W ⊔ span K {v} else W) := by
      split
      · exact le_sup_left
      · exact le_rfl
    have hφ : orth = true → φ v = 0 := by
      intro ho
      apply h
      rw [if_pos ho]
      exact Submodule.mem_sup_right (show v ∈ span K {v} from subset_span (Set.mem_singleton v))
    obtain ⟨T, hT, hTw, hTxy⟩ := extend_row orth hv φ (fun w hw ↦ h w (hW hw)) hφ
    let X := B.symm.toLinearMap.comp T
    have hx (x : V) : B (X x) = T x := B.apply_symm_apply _
    have hX : X ∈ infinitesimal B W := by
      refine ⟨fun w hw ↦ ?_, fun x y ↦ ?_⟩
      · apply B.injective
        rw [hx, hTw w hw, map_zero]
      · rw [hsym x (X y), hx, hx]
        exact hTxy x y
    exact ⟨⟨X, hX⟩, (hx v).trans hT⟩

theorem tangentMap_ker :
    (LinearMap.ker (tangentMap B W v)).map (infinitesimal B W).subtype =
      infinitesimal B (W ⊔ span K {v}) := by
  ext X
  constructor
  · rintro ⟨Y, h, rfl⟩
    have hv : Y.val v = 0 := by
      apply B.injective
      rw [map_zero]
      exact LinearMap.mem_ker.mp h
    refine ⟨?_, Y.property.2⟩
    intro w hw
    obtain ⟨u, hu, z, hz, rfl⟩ := Submodule.mem_sup.mp hw
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz
    change Y.val (u + c • v) = 0
    simp [Y.property.1 u hu, hv]
  · intro h
    have hw : W ≤ W ⊔ span K {v} := le_sup_left
    have hX : X ∈ infinitesimal B W := ⟨fun u hu ↦ h.1 u (hw hu), h.2⟩
    refine ⟨⟨X, hX⟩, LinearMap.mem_ker.mpr ?_, rfl⟩
    change B (X v) = 0
    have hv : v ∈ W ⊔ span K {v} := Submodule.mem_sup_right
      (show v ∈ span K {v} from subset_span (Set.mem_singleton v))
    rw [h.1 v hv, map_zero]

/-- The dimension increment used in Theorem 12.1 for a new homogeneous
companion. It is `d-j` for a symplectic form and `d-j-1` for a symmetric one. -/
theorem stabilizer_drop [CharZero K] [FiniteDimensional K V] (orth : Bool)
    (hsym : ∀ x y, B x y = if orth then B y x else -B y x) (hv : v ∉ W) :
    finrank K (infinitesimal B W) - finrank K (infinitesimal B (W ⊔ span K {v})) =
      finrank K V - finrank K W - (if orth then 1 else 0) := by
  have h := LinearMap.finrank_range_add_finrank_ker (tangentMap B W v)
  have hker := (Submodule.equivMapOfInjective _ (infinitesimal B W).subtype_injective
    (LinearMap.ker (tangentMap B W v))).finrank_eq
  rw [tangentMap_ker] at hker
  rw [tangentMap_range orth hsym hv, hker] at h
  have hd := Subspace.finrank_add_finrank_dualAnnihilator_eq
    (if orth then W ⊔ span K {v} else W)
  have he : finrank K (if orth then W ⊔ span K {v} else W : Submodule K V) =
      finrank K W + (if orth then 1 else 0) := by
    cases orth
    · simp
    · exact Submodule.finrank_sup_span_singleton hv
  rw [he] at hd
  rw [← h, Nat.add_sub_cancel, Nat.sub_sub, ← hd, Nat.add_sub_cancel_left]

end
end BinomialPowerSums.CompanionJets

/-! # Maximality of the translation subgroup

We give a direct proof of the linear algebra step of §12, avoiding a
semisimplicity argument. A single reflection or transvection gives
a rank-one difference from the identity. Irreducibility then suffices
to propagate this one rank-one map to every row. This proof works
over any field and for different spaces at the different labels.
-/

namespace BinomialPowerSums.CompanionJets

open Module Set Submodule

noncomputable section

variable {K V G I W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

private def row (d : I → K) : V →ₗ[K] (I → V) where
  toFun v j := d j • v
  map_add' v w := funext fun j ↦ smul_add (d j) v w
  map_smul' c v := funext fun j ↦ smul_comm (d j) c v

variable (N : Submodule K W) (T : (I → V) →ₗ[K] W) (P : W →ₗ[K] (I → V))
  (ρ : G → Module.End K V)

/-- Propagate the difference `φ ⊗ b` associated to an isolated local
monodromy by the action before and after that difference. -/
private theorem propagated_rows (hPT : ∀ d, P (T d) = d)
    (horb : ∀ v ≠ 0, span K (range fun g ↦ ρ g v) = ⊤)
    (hact : ∀ x ∈ N, ∀ g, T (fun j ↦ ρ g (P x j) - P x j) ∈ N)
    (a : G) (b : V) (hb : b ≠ 0) (φ : Dual K V)
    (ha : ∀ u, ρ a u - u = φ u • b)
    {x : W} (hx : x ∈ N) (g : G) (v : V) :
    T (row (fun j ↦ φ (ρ g (P x j))) v) ∈ N := by
  let d (j : I) := φ (ρ g (P x j))
  let A := N.comap (T.comp (row d))
  let z := x + T (fun j ↦ ρ g (P x j) - P x j)
  have hz : z ∈ N := N.add_mem hx (hact x hx g)
  have hPz (j : I) : P z j = ρ g (P x j) := by
    unfold z
    rw [map_add, hPT, Pi.add_apply]
    abel
  have hrow : T (row d b) ∈ N := by
    have h := hact z hz a
    simp_rw [ha, hPz] at h
    exact h
  have hA : span K (range fun k ↦ ρ k b) ≤ A := by
    refine span_le.mpr ?_
    rintro _ ⟨k, rfl⟩
    change T (row d (ρ k b)) ∈ N
    have h := N.add_mem hrow (hact _ hrow k)
    rw [hPT, ← map_add] at h
    have he : row d b + (fun j ↦ ρ k (row d b j) - row d b j) = row d (ρ k b) := by
      funext j
      change d j • b + (ρ k (d j • b) - d j • b) = d j • ρ k b
      rw [map_smul]
      abel
    rwa [he] at h
  rw [horb b hb] at hA
  exact hA (show v ∈ (⊤ : Submodule K V) from trivial)

/-- The image of a translation block belongs to `N` if there is no
nonzero linear combination of its coordinates annihilating `N`.
The hypothesis on the action says that the group acts independently
on this block, through an irreducible representation containing a
rank-one perturbation of the identity. -/
theorem full_translation_block [Fintype I] (hPT : ∀ d, P (T d) = d)
    (horb : ∀ v ≠ 0, span K (range fun g ↦ ρ g v) = ⊤)
    (hact : ∀ x ∈ N, ∀ g, T (fun j ↦ ρ g (P x j) - P x j) ∈ N)
    (hrank : ∃ (a : G) (b : V) (φ : Dual K V), b ≠ 0 ∧ φ ≠ 0 ∧
      ∀ u, ρ a u - u = φ u • b)
    (hsep : ∀ c : I → K, (∀ x ∈ N, ∑ j, c j • P x j = 0) → c = 0)
    (y : I → V) : T y ∈ N := by
  classical
  obtain ⟨a, b, φ, hb, hφ, ha⟩ := hrank
  by_contra h
  obtain ⟨F, hF, hFN⟩ := Submodule.exists_dual_map_eq_bot_of_notMem h inferInstance
  have hzero (x : W) (hx : x ∈ N) : F x = 0 := by
    have hm : F x ∈ N.map F := ⟨x, hx, rfl⟩
    rwa [hFN, Submodule.mem_bot] at hm
  have hsingle (v : V) (j : I) : F (T (Pi.single j v)) = 0 := by
    let c (i : I) := F (T (Pi.single i v))
    have hrow (d : I → K) : F (T (row d v)) = ∑ i, c i * d i := by
      rw [← Finset.univ_sum_single (row d v), map_sum, map_sum]
      apply Finset.sum_congr rfl
      intro i _
      change F (T (Pi.single i (d i • v))) = c i * d i
      rw [Pi.single_smul', map_smul, map_smul, smul_eq_mul, mul_comm]
    have hc : c = 0 := by
      apply hsep
      intro x hx
      by_contra hne
      have hspan : span K (range fun g ↦ ρ g (∑ i, c i • P x i)) ≤ LinearMap.ker φ := by
        refine span_le.mpr ?_
        rintro _ ⟨g, rfl⟩
        change φ (ρ g (∑ i, c i • P x i)) = 0
        have hm := hzero _ (propagated_rows N T P ρ hPT horb hact a b hb φ ha hx g v)
        rw [hrow] at hm
        simpa only [map_sum, map_smul, smul_eq_mul] using hm
      rw [horb _ hne, top_le_iff, LinearMap.ker_eq_top] at hspan
      exact hφ hspan
    exact congrFun hc j
  apply hF
  rw [← Finset.univ_sum_single y, map_sum, map_sum]
  exact Finset.sum_eq_zero fun j _ ↦ hsingle (y j) j

/-- Product version with a different representation and a different
number of copies in each block. -/
theorem full_translation_space {F : Type*} [Fintype F] [DecidableEq F]
    {J : F → Type*} [∀ f, Fintype (J f)] {S : F → Type*}
    [∀ f, AddCommGroup (S f)] [∀ f, Module K (S f)] {H : F → Type*}
    (A : Submodule K (∀ f, J f → S f)) (r : ∀ f, H f → Module.End K (S f))
    (horb : ∀ f v, v ≠ 0 → span K (range fun g ↦ r f g v) = ⊤)
    (hact : ∀ f x, x ∈ A → ∀ g, Pi.single f (fun j ↦ r f g (x f j) - x f j) ∈ A)
    (hrank : ∀ f, ∃ (a : H f) (b : S f) (φ : Dual K (S f)), b ≠ 0 ∧ φ ≠ 0 ∧
      ∀ u, r f a u - u = φ u • b)
    (hsep : ∀ f (c : J f → K), (∀ x ∈ A, ∑ j, c j • x f j = 0) → c = 0) :
    A = ⊤ := by
  refine top_le_iff.mp fun y _ ↦ ?_
  rw [← Finset.univ_sum_single y]
  refine A.sum_mem fun f _ ↦ ?_
  exact full_translation_block A (LinearMap.single K (fun f ↦ J f → S f) f)
    (LinearMap.proj f) (r f) (fun u ↦ by simp [LinearMap.proj_apply])
    (horb f) (hact f) (hrank f) (hsep f) (y f)

end

section Correction

variable {G V : Type*} [Group G] [AddCommGroup V] [DistribMulAction G V]

/-- Sah's argument applied before descent. It suffices that the chosen
element be central *modulo* the kernel of the restriction to the
homogeneous Picard–Vessiot field. The conclusion supplies an invariant
correction to twice the combination of inhomogeneous companions. -/
theorem correction_mod_kernel (N : Subgroup G) (S : AddSubgroup V) (a : G) (y : V)
    (ha : ∀ g, ∃ n ∈ N, a*g = g*a*n)
    (hneg : ∀ u ∈ S, a • u = -u)
    (hhom : ∀ g : G, g • y - y ∈ S)
    (hfixed : ∀ n ∈ N, n • y = y) :
    ∃ z ∈ S, ∀ g : G, g • (y + y + z) = y + y + z := by
  refine ⟨a • y - y, hhom a, ?_⟩
  intro g
  obtain ⟨n, hn, he⟩ := ha g
  have h := hneg _ (hhom g)
  rw [smul_sub, ← mul_smul, he, mul_smul, hfixed n hn, mul_smul] at h
  rw [show y + y + (a • y - y) = y + a • y by abel, smul_add, sub_eq_iff_eq_add.mp h]
  abel

end Correction
end BinomialPowerSums.CompanionJets

/-! # Separating the factors of a simultaneous group

This is the group-theoretic part of the separation argument of §12.
An element attached to a label may act nontrivially on several spaces.
Only the smaller labels must be fixed. Its component at the given label
must normally generate that factor. The statement allows distinct groups
in every coordinate and uses no topological closure.
-/

namespace BinomialPowerSums.CompanionJets

section Product

variable {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)]
  (H : Subgroup (∀ i, G i))

private theorem isolated_normal [DecidableEq ι] (i : ι)
    (hsur : ∀ x : G i, ∃ u ∈ H, u i = x) :
    (H.comap (MonoidHom.mulSingle G i)).Normal := by
  constructor
  intro n hn x
  obtain ⟨u, hu, rfl⟩ := hsur x
  change Pi.mulSingle i n ∈ H at hn
  change Pi.mulSingle i (u i * n * (u i)⁻¹) ∈ H
  have he : Pi.mulSingle i (u i * n * (u i)⁻¹) = u * Pi.mulSingle i n * u⁻¹ := by
    funext j
    by_cases h : j = i
    · subst j; simp
    · simp [h]
  rw [he]
  exact H.mul_mem (H.mul_mem hu hn) (H.inv_mem hu)

/-- Subdirect product criterion for finitely many equations ordered by
their largest characteristic roots. At a new singularity, all factors
of strictly smaller weight are required to be trivial. -/
theorem simultaneous_product [Finite ι] {α : Type*} [LinearOrder α]
    (weight : ι → α) (hw : Function.Injective weight)
    (hsur : ∀ i, ∀ x : G i, ∃ u ∈ H, u i = x)
    (hloop : ∀ i, ∃ g ∈ H, (∀ j, weight j < weight i → g j = 1) ∧
      Subgroup.normalClosure ({g i} : Set (G i)) = ⊤) : H = ⊤ := by
  classical
  let := Fintype.ofFinite ι
  let N (i : ι) := H.comap (MonoidHom.mulSingle G i)
  have hN : ∀ i, N i = ⊤ := by
    by_contra! hn
    let bad := Finset.univ.filter fun i ↦ N i ≠ ⊤
    obtain ⟨k, hk⟩ := hn
    have hbad : bad.Nonempty := ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩⟩
    obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image bad weight hbad
    obtain ⟨g, hg, hsmall, hgen⟩ := hloop i
    let a : ∀ j, G j := Pi.mulSingle i (g i)
    have hrest : g / a ∈ H := by
      rw [← Finset.noncommProd_mulSingle (g / a)]
      apply H.noncommProd_mem
      intro j _
      rcases lt_trichotomy (weight j) (weight i) with h | h | h
      · have hne : j ≠ i := fun he ↦ h.ne (congrArg weight he)
        simp [a, hsmall j h, hne]
      · have hji := hw h
        subst j; simp [a]
      · have hj : N j = ⊤ := by
          by_contra he
          exact h.not_ge (hmax j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩))
        change (g / a) j ∈ N j
        rw [hj]
        trivial
    have hsingle : g i ∈ N i := by
      change a ∈ H
      simpa using H.mul_mem (H.inv_mem hrest) hg
    let : (N i).Normal := isolated_normal H i (hsur i)
    have htop : N i = ⊤ := by
      apply top_le_iff.mp
      rw [← hgen]
      exact Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.mpr hsingle)
    exact (Finset.mem_filter.mp hi).2 htop
  refine top_le_iff.mp fun g _ ↦ ?_
  rw [← Finset.noncommProd_mulSingle g]
  apply H.noncommProd_mem
  intro i _
  change g i ∈ N i
  rw [hN]
  trivial

end Product

section Central

variable {G V : Type*} [Group G] [AddCommGroup V] [DistribMulAction G V]

/-- The central involution argument for the translation cocycle.
The fixed vector is twice the corrected solution, so this identity
does not require division by two. -/
theorem central_correction (a : G) (y : V) (ha : ∀ g, Commute a g)
    (hneg : ∀ g : G, a • (g • y - y) = -(g • y - y)) (g : G) :
    g • (y + a • y) = y + a • y := by
  have h := hneg g
  rw [smul_sub, ← mul_smul, (ha g).eq, mul_smul] at h
  rw [smul_add, sub_eq_iff_eq_add.mp h]
  abel

end Central
end BinomialPowerSums.CompanionJets

/-! # Separation of the largest characteristic roots

For alternating exponents at least five, Bernoulli's inequality and
`sin² x ≤ x²` put the dominant value between consecutive powers of two.
Exponents three and four can be evaluated directly. This gives distinct
weights for the subdirect-product argument in §12.
-/

namespace BinomialPowerSums.CompanionJets

open Spectra

noncomputable section

private theorem cos_pow_lower {r : ℕ} (hr : 4 ≤ r) :
    (1 : ℝ) / 2 < Real.cos (Real.pi / (2 * (r : ℝ))) ^ (2*r) := by
  rcases hr.eq_or_lt with rfl | hr
  · have h : (7:ℝ)/5 < Real.sqrt 2 := by
      nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
    have h' : (17:ℝ)/20 < Real.cos (Real.pi / (2 * (4 : ℝ))) ^ 2 := by
      rw [show (2:ℝ) * 4 = 8 by norm_num, Real.cos_pi_div_eight, div_pow,
        Real.sq_sqrt (by positivity)]
      linarith
    rw [pow_mul, Nat.cast_ofNat]
    exact lt_trans (show (1:ℝ)/2 < (17/20:ℝ)^4 by norm_num)
      (pow_lt_pow_left₀ h' (by norm_num) (by decide))
  have hr' : (5:ℝ) ≤ r := by exact_mod_cast hr
  have hp : 0 < (r : ℝ) := by linarith
  have hπ : Real.pi^2 < 10 := by nlinarith [Real.pi_pos, Real.pi_lt_d2]
  let t : ℝ := Real.pi / (2 * (r : ℝ))
  have hsmall : (r : ℝ) * t^2 < 1/2 := by
    dsimp [t]
    field_simp
    linarith
  rw [pow_mul]
  refine lt_of_lt_of_le ?_
    (one_add_mul_sub_le_pow (show (-1:ℝ) ≤ Real.cos t ^ 2 by nlinarith) r)
  have hsin := mul_le_mul_of_nonneg_left (Real.sin_sq_le_sq (x := t)) hp.le
  linarith [congrArg (fun z : ℝ ↦ r * z) (Real.sin_sq_add_cos_sq t)]

theorem alternating_leading_bounds {r : ℕ} (hr : 4 ≤ r) :
    (2:ℝ)^(2*r-1) < alternatingValue r 0 ∧ alternatingValue r 0 < (2:ℝ)^(2*r) := by
  have hp : 0 < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  have hr' : (4:ℝ) ≤ r := by exact_mod_cast hr
  let t : ℝ := Real.pi / (2 * (r : ℝ))
  have ht : 0 < t := by unfold t; positivity
  have htp : t < Real.pi / 2 := by
    unfold t
    exact div_lt_div_of_pos_left Real.pi_pos (by norm_num) (by linarith)
  have hc : Real.cos t < 1 := by
    simpa using Real.cos_lt_cos_of_nonneg_of_le_pi_div_two (le_refl 0) htp.le ht
  have hc0 := Real.cos_pos_of_mem_Ioo (show t ∈ Set.Ioo (-(Real.pi/2)) (Real.pi/2) from
    ⟨by linarith, htp⟩)
  have he : alternatingValue r 0 = (2:ℝ)^(2*r) * Real.cos t ^ (2*r) := by
    simp [alternatingValue, angle, t, mul_pow]
  rw [he]
  constructor
  · have half : (2:ℝ)^(2*r-1) = (2:ℝ)^(2*r) * (1/2) := by
      have he' := pow_succ (2:ℝ) (2*r-1)
      rw [show 2*r-1+1 = 2*r by omega] at he'
      linarith
    rw [half]
    exact mul_lt_mul_of_pos_left (cos_pow_lower hr) (by positivity)
  · exact mul_lt_of_lt_one_right (by positivity)
      (pow_lt_one₀ hc0.le hc (by omega))

/-- Integer part of the base-two logarithm of the first alternating value. -/
def alternatingBand (r : ℕ) := if r = 3 then 4 else 2*r-1

theorem alternating_band {r : ℕ} (hr : 3 ≤ r) :
    (2:ℝ)^(alternatingBand r) < alternatingValue r 0 ∧
      alternatingValue r 0 < (2:ℝ)^(alternatingBand r + 1) := by
  rcases hr.eq_or_lt with rfl | h
  · have h3 : alternatingValue 3 0 = 27 := by
      have hs : (Real.sqrt 3)^2 = 3 := Real.sq_sqrt (by norm_num)
      simp only [alternatingValue, angle, Nat.mul_zero, zero_add, Nat.cast_one, one_mul,
        Nat.cast_ofNat, show (2:ℝ)*3 = 6 by norm_num, Real.cos_pi_div_six]
      rw [show (2:ℝ) * (Real.sqrt 3 / 2) = Real.sqrt 3 by ring, pow_mul, hs]
      norm_num
    rw [h3]
    norm_num [alternatingBand]
  · rw [alternatingBand, if_neg h.ne', show 2*r-1+1 = 2*r by omega]
    exact alternating_leading_bounds h

theorem alternating_ne_power {r : ℕ} (hr : 3 ≤ r) (m : ℕ) :
    alternatingValue r 0 ≠ (2:ℝ)^m := by
  obtain ⟨h₁, h₂⟩ := alternating_band hr
  rcases le_or_gt m (alternatingBand r) with hm | hm
  · exact (lt_of_le_of_lt (pow_le_pow_right₀ (by norm_num) hm) h₁).ne'
  · exact (h₂.trans_le (pow_le_pow_right₀ (by norm_num) hm)).ne

theorem alternating_leading_strictMono : StrictMonoOn (fun r ↦ alternatingValue r 0)
    (Set.Ici 3) := by
  intro r hr s hs hrs
  change 3 ≤ r at hr
  change 3 ≤ s at hs
  have h : alternatingBand r + 1 ≤ alternatingBand s := by
    unfold alternatingBand
    split_ifs <;> omega
  exact ((alternating_band hr).2.trans_le (pow_le_pow_right₀ (by norm_num) h)).trans
    (alternating_band hs).1

/-- The first coordinate is true for the alternating family. -/
def leadingValue (f : Bool × ℕ) : ℝ :=
  if f.1 then alternatingValue f.2 0 else ordinaryValue f.2 0

theorem leadingValue_injOn : Set.InjOn leadingValue {f | 3 ≤ f.2} := by
  have hF (r : ℕ) : ordinaryValue r 0 = (2:ℝ)^r := by simp [ordinaryValue, angle]
  rintro ⟨a, r⟩ (hr : 3 ≤ r) ⟨b, s⟩ (hs : 3 ≤ s) he
  cases a <;> cases b <;> simp only [leadingValue, Bool.false_eq_true, if_false, if_true, hF] at he
  · exact congrArg (Prod.mk false) ((pow_right_strictMono₀ (show (1:ℝ) < 2 by norm_num)).injective he)
  · exact False.elim (alternating_ne_power hs r he.symm)
  · exact False.elim (alternating_ne_power hr s he)
  · exact congrArg (Prod.mk true) (alternating_leading_strictMono.injOn hr hs he)

/-- Once the isolated local elements and surjective projections have
been constructed, the simultaneous group is the entire product. -/
theorem binomial_product {ι : Type*} [Finite ι] {G : ι → Type*} [∀ i, Group (G i)]
    (H : Subgroup (∀ i, G i)) (f : ι → Bool × ℕ) (hf : Function.Injective f)
    (hr : ∀ i, 3 ≤ (f i).2)
    (hsur : ∀ i, ∀ x : G i, ∃ u ∈ H, u i = x)
    (hloop : ∀ i, ∃ g ∈ H, (∀ j, leadingValue (f j) < leadingValue (f i) → g j = 1) ∧
      Subgroup.normalClosure ({g i} : Set (G i)) = ⊤) : H = ⊤ :=
  simultaneous_product H (leadingValue ∘ f)
    (fun i j h ↦ hf (leadingValue_injOn (hr i) (hr j) h)) hsur hloop

end
end BinomialPowerSums.CompanionJets
