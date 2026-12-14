import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Finsupp.Pi
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.RingTheory.SimpleRing.Basic
import Mathlib.Tactic.Choose
import Mathlib.Tactic.ByContra

/-!
# Descent of coefficient subspaces fixed by field automorphisms

An invariant subspace of finitely supported coefficient vectors is
spanned by vectors fixed by every automorphism. Normalize a nonzero
vector of minimal support: subtracting any of its conjugates removes the
normalized coordinate, so the difference vanishes. Eliminating this
coordinate then proves the spanning statement by induction.

When the common fixed field is the base field, the invariant subspace
descends to base coefficients. The fixed-field hypothesis is explicit.
-/

namespace BinomialPowerSums.AutomorphismConstants

noncomputable section

variable {K L I Γ : Type*} [Field K] [Field L] [Algebra K L]

def coefficientAction (σ : L ≃ₐ[K] L) (v : I →₀ L) : I →₀ L :=
  v.mapRange σ (map_zero σ)

@[simp] theorem coefficientAction_apply (σ : L ≃ₐ[K] L) (v : I →₀ L) (i : I) :
    coefficientAction σ v i = σ (v i) := rfl

theorem coefficientAction_support (σ : L ≃ₐ[K] L) (v : I →₀ L) :
    (coefficientAction σ v).support ⊆ v.support := Finsupp.support_mapRange

/-- A nonzero invariant subspace contains a normalized common fixed
vector, supported on the original finite support. -/
theorem exists_fixed_supported (σ : Γ → L ≃ₐ[K] L) (W : Submodule L (I →₀ L))
    (hW : ∀ g v, v ∈ W → coefficientAction (σ g) v ∈ W)
    (v : I →₀ L) (hv : v ∈ W) (hne : v ≠ 0) :
    ∃ u : I →₀ L, ∃ i : I, u ∈ W ∧
      (∀ g, coefficientAction (σ g) u = u) ∧ u.support ⊆ v.support ∧ u i = 1 := by
  classical
  let P : ℕ → Prop := fun n => ∃ u : I →₀ L,
    u ∈ W ∧ u ≠ 0 ∧ u.support ⊆ v.support ∧ u.support.card = n
  have hex : ∃ n, P n := ⟨v.support.card,v,hv,hne,fun _ h => h,rfl⟩
  obtain ⟨u,hu,hun,hsu,hcu⟩ := Nat.find_spec hex
  have hmin (w : I →₀ L) (hw : w ∈ W) (hwn : w ≠ 0)
      (hws : w.support ⊆ v.support) : u.support.card ≤ w.support.card := by
    rw [hcu]
    exact Nat.find_min' hex ⟨w,hw,hwn,hws,rfl⟩
  obtain ⟨i,hi⟩ := Finsupp.support_nonempty_iff.mpr hun
  have hui : u i ≠ 0 := Finsupp.mem_support_iff.mp hi
  let q : I →₀ L := (u i)⁻¹ • u
  have hq : q ∈ W := W.smul_mem _ hu
  have hqi : q i = 1 := by
    change (u i)⁻¹*u i = 1
    exact inv_mul_cancel₀ hui
  have hqs : q.support ⊆ u.support := Finsupp.support_smul
  have hfixed (g : Γ) : coefficientAction (σ g) q = q := by
    let d := coefficientAction (σ g) q - q
    have hdi : d i = 0 := by simp only [d,Finsupp.sub_apply,coefficientAction_apply,hqi,map_one,sub_self]
    have hds : d.support ⊆ q.support.erase i := by
      intro j hj
      refine Finset.mem_erase.mpr ⟨?_,?_⟩
      · intro he
        subst j
        exact Finsupp.mem_support_iff.mp hj hdi
      · by_contra hjq
        have hqj : q j = 0 := Finsupp.notMem_support_iff.mp hjq
        apply Finsupp.mem_support_iff.mp hj
        simp only [d,Finsupp.sub_apply,coefficientAction_apply,hqj,map_zero,sub_self]
    apply sub_eq_zero.mp
    change d = 0
    by_contra hd
    have hsmall := hmin d (W.sub_mem (hW g q hq) hq) hd
      (hds.trans (Finset.erase_subset _ _) |>.trans hqs |>.trans hsu)
    have hiq : i ∈ q.support := Finsupp.mem_support_iff.mpr (by rw [hqi]; exact one_ne_zero)
    have hlt : d.support.card < u.support.card :=
      lt_of_lt_of_le
        (lt_of_le_of_lt (Finset.card_le_card hds) (Finset.card_erase_lt_of_mem hiq))
        (Finset.card_le_card hqs)
    exact (not_lt_of_ge hsmall) hlt
  exact ⟨q,i,hq,hfixed,hqs.trans hsu,hqi⟩

/-- An invariant coefficient subspace is spanned by its common fixed
vectors. No algebraicity or finite-dimensionality of the field is used. -/
theorem eq_span_fixed (σ : Γ → L ≃ₐ[K] L) (W : Submodule L (I →₀ L))
    (hW : ∀ g v, v ∈ W → coefficientAction (σ g) v ∈ W) :
    W = Submodule.span L
      {v : I →₀ L | v ∈ W ∧ ∀ g, coefficientAction (σ g) v = v} := by
  classical
  let T := Submodule.span L
    {v : I →₀ L | v ∈ W ∧ ∀ g, coefficientAction (σ g) v = v}
  have hall : ∀ n : ℕ, ∀ v : I →₀ L, v ∈ W → v.support.card = n → v ∈ T := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro v hv hn
      by_cases hz : v = 0
      · rw [hz]
        exact T.zero_mem
      obtain ⟨u,i,hu,hdu,hus,hui⟩ := exists_fixed_supported σ W hW v hv hz
      let w : I →₀ L := v-(v i) • u
      have hw : w ∈ W := W.sub_mem hv (W.smul_mem _ hu)
      have hiu : i ∈ u.support := Finsupp.mem_support_iff.mpr (by rw [hui]; exact one_ne_zero)
      have hiv : i ∈ v.support := hus hiu
      have hws : w.support ⊆ v.support.erase i := by
        intro j hj
        refine Finset.mem_erase.mpr ⟨?_,?_⟩
        · intro hji
          subst j
          apply Finsupp.mem_support_iff.mp hj
          simp only [w,Finsupp.sub_apply,Finsupp.smul_apply,smul_eq_mul,hui,mul_one,sub_self]
        · by_contra hjv
          have hvj : v j = 0 := Finsupp.notMem_support_iff.mp hjv
          have huj : u j = 0 := not_ne_iff.mp
            (fun h => hjv (hus (Finsupp.mem_support_iff.mpr h)))
          apply Finsupp.mem_support_iff.mp hj
          simp only [w,Finsupp.sub_apply,Finsupp.smul_apply,smul_eq_mul,hvj,huj,mul_zero,sub_self]
      have hlt : w.support.card < n := by
        rw [← hn]
        exact lt_of_le_of_lt (Finset.card_le_card hws) (Finset.card_erase_lt_of_mem hiv)
      have hwT : w ∈ T := ih w.support.card hlt w hw rfl
      have huT : u ∈ T := Submodule.subset_span ⟨hu,hdu⟩
      have hsum := T.add_mem hwT (T.smul_mem (v i) huT)
      simpa only [w,sub_add_cancel] using hsum
  apply le_antisymm
  · intro v hv
    exact hall v.support.card v hv rfl
  · exact Submodule.span_le.mpr fun _ h => h.1

/-- If the common fixed field is the base, the invariant subspace is
spanned by vectors all of whose coefficients lie in the base field. -/
theorem eq_span_base_coefficients (σ : Γ → L ≃ₐ[K] L)
    (hfixed : ∀ a : L, (∀ g, σ g a = a) → ∃ c : K, a = algebraMap K L c)
    (W : Submodule L (I →₀ L))
    (hW : ∀ g v, v ∈ W → coefficientAction (σ g) v ∈ W) :
    W = Submodule.span L
      {v : I →₀ L | v ∈ W ∧ ∀ i, ∃ c : K, v i = algebraMap K L c} := by
  apply le_antisymm
  · conv_lhs => rw [eq_span_fixed σ W hW]
    apply Submodule.span_mono
    rintro v ⟨hv,hvfix⟩
    refine ⟨hv,fun i => hfixed (v i) (fun g => ?_)⟩
    exact congrArg (fun f : I →₀ L => f i) (hvfix g)
  · exact Submodule.span_le.mpr fun _ h => h.1

/-- Finite coordinate vectors satisfy the same descent statement. -/
theorem eq_span_base_coordinates [Finite I] (σ : Γ → L ≃ₐ[K] L)
    (hfixed : ∀ a : L, (∀ g, σ g a = a) → ∃ c : K, a = algebraMap K L c)
    (W : Submodule L (I → L))
    (hW : ∀ g v, v ∈ W → (fun i => σ g (v i)) ∈ W) :
    W = Submodule.span L
      {v : I → L | v ∈ W ∧ ∀ i, ∃ c : K, v i = algebraMap K L c} := by
  let e := Finsupp.linearEquivFunOnFinite L L I
  let U := W.comap e.toLinearMap
  have hU : ∀ g v, v ∈ U → coefficientAction (σ g) v ∈ U := by
    intro g v hv
    exact hW g (e v) hv
  have he : U.map e.toLinearMap = W :=
    Submodule.map_comap_eq_of_surjective e.surjective W
  apply le_antisymm
  · conv_lhs => rw [← he,eq_span_base_coefficients σ hfixed U hU,Submodule.map_span]
    apply Submodule.span_mono
    rintro _ ⟨v,hv,rfl⟩
    exact ⟨hv.1,hv.2⟩
  · exact Submodule.span_le.mpr fun _ h => h.1

/-- Extend the coefficients of a finite coordinate vector. -/
def coordinateInclusion : (I → K) →ₗ[K] (I → L) where
  toFun v i := algebraMap K L (v i)
  map_add' v w := by ext i; simp
  map_smul' a v := by ext i; simp [Algebra.smul_def]

@[simp] theorem coordinateInclusion_apply (v : I → K) (i : I) :
    coordinateInclusion v i = algebraMap K L (v i) := rfl

theorem coordinateInclusion_injective :
    Function.Injective (coordinateInclusion (K := K) (L := L) (I := I)) := by
  intro v w h
  funext i
  exact (algebraMap K L).injective (congrFun h i)

/-- The base-coordinate vectors already lying in the given extension-field subspace. -/
def descendedSpace (W : Submodule L (I → L)) : Submodule K (I → K) :=
  (W.restrictScalars K).comap coordinateInclusion

@[simp] theorem mem_descendedSpace (W : Submodule L (I → L)) (v : I → K) :
    v ∈ descendedSpace W ↔ coordinateInclusion v ∈ W := Iff.rfl

/-- Descent with an actual base-field subspace, not only a predicate on
the coefficients of extension-field vectors. -/
theorem eq_span_descendedSpace [Finite I] (σ : Γ → L ≃ₐ[K] L)
    (hfixed : ∀ a : L, (∀ g, σ g a = a) → ∃ c : K, a = algebraMap K L c)
    (W : Submodule L (I → L))
    (hW : ∀ g v, v ∈ W → (fun i => σ g (v i)) ∈ W) :
    W = Submodule.span L (coordinateInclusion ''
      (descendedSpace (K := K) W : Set (I → K))) := by
  classical
  trans Submodule.span L
    {v : I → L | v ∈ W ∧ ∀ i, ∃ c : K, v i = algebraMap K L c}
  · exact eq_span_base_coordinates σ hfixed W hW
  congr 1
  ext v
  constructor
  · rintro ⟨hv,hc⟩
    choose c hc using hc
    have he : coordinateInclusion c = v := by ext i; exact (hc i).symm
    exact ⟨c,by change coordinateInclusion c ∈ W; rw [he]; exact hv,he⟩
  · rintro ⟨c,hc,rfl⟩
    exact ⟨hc,fun i => ⟨c i,rfl⟩⟩

/-- Properness is detected after descent: if every base-coordinate
vector belongs to the subspace, the standard basis spans the whole
extension-coordinate space. -/
theorem descendedSpace_eq_top_iff [Finite I] (W : Submodule L (I → L)) :
    descendedSpace (K := K) W = ⊤ ↔ W = ⊤ := by
  classical
  let := Fintype.ofFinite I
  constructor
  · intro h
    apply eq_top_iff.mpr
    intro x _
    have hbasis (i : I) : Pi.single i (1 : L) ∈ W := by
      have hm : Pi.single i (1 : K) ∈ descendedSpace (K := K) W := by
        rw [h]
        exact Submodule.mem_top
      change coordinateInclusion (Pi.single i (1 : K)) ∈ W at hm
      have he : coordinateInclusion (Pi.single i (1 : K)) = Pi.single i (1 : L) := by
        ext j
        simp [coordinateInclusion,Pi.single_apply]
      rwa [he] at hm
    rw [← Finset.univ_sum_single x]
    apply Submodule.sum_mem
    intro i _
    have he : Pi.single i (x i) = (x i) • Pi.single i (1 : L) := by
      rw [← Pi.single_smul']
      simp only [smul_eq_mul,mul_one]
    rw [he]
    exact W.smul_mem _ (hbasis i)
  · intro h
    subst W
    ext v
    simp

/-- An invariant subspace is zero exactly when its descended subspace
is zero. The reverse implication uses the fixed-field theorem. -/
theorem descendedSpace_eq_bot_iff [Finite I] (σ : Γ → L ≃ₐ[K] L)
    (hfixed : ∀ a : L, (∀ g, σ g a = a) → ∃ c : K, a = algebraMap K L c)
    (W : Submodule L (I → L))
    (hW : ∀ g v, v ∈ W → (fun i => σ g (v i)) ∈ W) :
    descendedSpace (K := K) W = ⊥ ↔ W = ⊥ := by
  constructor
  · intro h
    have he := eq_span_descendedSpace σ hfixed W hW
    simpa [h] using he
  · intro h
    apply eq_bot_iff.mpr
    intro v hv
    have hz : coordinateInclusion v = (0 : I → L) := by
      change coordinateInclusion v ∈ W at hv
      rwa [h,Submodule.mem_bot] at hv
    change v = 0
    exact coordinateInclusion_injective (hz.trans (map_zero coordinateInclusion).symm)

/-- Nonzero proper invariant subspaces descend to nonzero proper base
subspaces, the form needed for irreducibility descent. -/
theorem descendedSpace_nonzero_proper [Finite I] (σ : Γ → L ≃ₐ[K] L)
    (hfixed : ∀ a : L, (∀ g, σ g a = a) → ∃ c : K, a = algebraMap K L c)
    (W : Submodule L (I → L))
    (hW : ∀ g v, v ∈ W → (fun i => σ g (v i)) ∈ W)
    (hne : W ≠ ⊥) (hproper : W ≠ ⊤) :
    descendedSpace (K := K) W ≠ ⊥ ∧ descendedSpace (K := K) W ≠ ⊤ :=
  ⟨fun h => hne ((descendedSpace_eq_bot_iff σ hfixed W hW).mp h),
    fun h => hproper ((descendedSpace_eq_top_iff (K := K) W).mp h)⟩

end
end BinomialPowerSums.AutomorphismConstants
