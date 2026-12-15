import BinomialPowerSums.KatzOrderBasic

/-!
# Projective charts

For a closed subscheme of projective space, the elementary affine
input consists of coordinate ratios on the standard opens and their
intersections. Only the singleton charts require generators. Higher
intersections are obtained by localizing at one coordinate at a time.
-/

namespace BinomialPowerSums.KatzOrder

open GeometricObstruction.Ramified.Arithmetic PeriodSubquotient RelativePeriodAlgebra
open Filter
open scoped Differential Classical
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] rationalParameter
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 720000
set_option synthInstance.maxHeartbeats 10000
local notation "K" => RatFunc ℚ

variable {A B : Type} [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
  {s : Finset K} {t : Finset A} {u : Finset B}

structure ProjectiveAtlas (σ : Type) [Fintype σ] [LinearOrder σ] where
  A : Finset σ → Type
  [ring : ∀ s, CommRing (A s)]
  [alg : ∀ s, Algebra K (A s)]
  res : ∀ {s t : Finset σ}, s ⊆ t → A s →ₐ[K] A t
  refl : ∀ s, res (Finset.Subset.refl s) = AlgHom.id K _
  trans : ∀ {s t u : Finset σ} (h : s ⊆ t) (k : t ⊆ u), (res k).comp (res h) = res (h.trans k)
  X : ∀ s : Finset σ, ∀ i ∈ s, σ → A s
  self : ∀ {s : Finset σ} {i : σ} (hi : i ∈ s), X s i hi i = 1
  mul : ∀ {s : Finset σ} {i j : σ} (hi : i ∈ s) (hj : j ∈ s) (k : σ),
    X s i hi j * X s j hj k = X s i hi k
  natural : ∀ {s t : Finset σ} (h : s ⊆ t) {i} (hi : i ∈ s) (j : σ),
    res h (X s i hi j) = X t i (h hi) j
  generate : ∀ i, Algebra.adjoin K (Set.range (X {i} i (Finset.mem_singleton_self i))) = ⊤
  away : ∀ {s : Finset σ} {i : σ} (hi : i ∈ s) (j : σ),
    letI := (res (Finset.subset_insert j s)).toRingHom.toAlgebra
    IsLocalization.Away (X s i hi j) (A (insert j s))

attribute [instance] ProjectiveAtlas.ring ProjectiveAtlas.alg

namespace ProjectiveAtlas

variable {σ : Type} [Fintype σ] [LinearOrder σ] (P : ProjectiveAtlas σ)
  {U V W : Finset σ} {i j : σ}

open Finset

/-- Include all available choices of denominator. -/
def coordinates (U : Finset σ) : Finset (P.A U) :=
  univ.image (fun p : U × σ => P.X U p.1.val p.1.prop p.2)

theorem mem_coordinates {y : P.A U} :
    y ∈ P.coordinates U ↔ ∃ i, ∃ h : i ∈ U, ∃ j, P.X U i h j = y := by
  constructor
  · intro h
    obtain ⟨⟨i,j⟩,_,rfl⟩ := mem_image.mp h
    exact ⟨_,i.prop,j,rfl⟩
  · rintro ⟨i,hi,j,rfl⟩
    exact mem_image.mpr ⟨(⟨i,hi⟩,j),mem_univ _,rfl⟩

theorem X_mem (hi : i ∈ U) (j : σ) : P.X U i hi j ∈ P.coordinates U :=
  (P.mem_coordinates).mpr ⟨_,hi,j,rfl⟩

theorem res_coordinate (h : U ⊆ V) {y : P.A U} (hy : y ∈ P.coordinates U) :
    P.res h y ∈ P.coordinates V := by
  obtain ⟨i,hi,j,rfl⟩ := P.mem_coordinates.mp hy
  rw [P.natural]
  exact P.X_mem _ _

theorem maps (s : Finset K) (h : U ⊆ V) :
    Maps s (P.coordinates U) (P.coordinates V) (P.res h) := by
  intro y hy
  induction hy using Algebra.adjoin_induction with
  | mem x hx => exact coord (P.res_coordinate h hx)
  | algebraMap a =>
    change P.res h (algebraMap K _ a.val) ∈ _
    rw [(P.res h).commutes]
    exact scalar a.prop
  | add _ _ _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | mul _ _ _ _ hx hy => rw [map_mul]; exact mul_mem hx hy

theorem generate_coordinates (hU : U.Nonempty) :
    Algebra.adjoin K (P.coordinates U : Set (P.A U)) = ⊤ := by
  induction U using Finset.induction_on with
  | empty => exact (not_nonempty_empty hU).elim
  | @insert j U _ ih =>
    by_cases h : U.Nonempty
    · obtain ⟨i,hi⟩ := h
      let r := P.res (subset_insert j U)
      let := r.toRingHom.toAlgebra
      let : IsLocalization.Away (P.X U i hi j) (P.A (insert j U)) := P.away hi j
      let T := Algebra.adjoin K (P.coordinates (insert j U) : Set (P.A (insert j U)))
      have hr (a : P.A U) : r a ∈ T := by
        have ha : a ∈ Algebra.adjoin K (P.coordinates U : Set (P.A U)) := by
          rw [ih ⟨_,hi⟩]
          trivial
        induction ha using Algebra.adjoin_induction with
        | mem x hx => exact Algebra.subset_adjoin (P.res_coordinate _ hx)
        | algebraMap a => rw [r.commutes]; exact T.algebraMap_mem _
        | add _ _ _ _ hx hy => rw [map_add]; exact add_mem hx hy
        | mul _ _ _ _ hx hy => rw [map_mul]; exact mul_mem hx hy
      apply top_unique
      intro y _
      obtain ⟨m,a,ha⟩ := IsLocalization.Away.surj (P.X U i hi j) y
      let z := P.X (insert j U) j (mem_insert_self ..) i
      have hz : z ∈ T := Algebra.subset_adjoin (P.X_mem _ _)
      have hi' : r (P.X U i hi j) * z = 1 :=
        (congrArg (· * z) (P.natural (subset_insert j U) hi j)).trans
          ((P.mul _ _ _).trans (P.self _))
      have he : y = r a * z ^ m := by
        change y * r (P.X U i hi j) ^ m = r a at ha
        rw [← ha,mul_assoc,← mul_pow,hi',one_pow,mul_one]
      rw [he]
      exact mul_mem (hr a) (pow_mem hz _)
    · rw [not_nonempty_iff_eq_empty.mp h,insert_empty_eq]
      apply top_unique
      rw [← P.generate j]
      apply Algebra.adjoin_mono
      rintro y ⟨k,rfl⟩
      exact P.X_mem _ k

end ProjectiveAtlas
end
end BinomialPowerSums.KatzOrder
