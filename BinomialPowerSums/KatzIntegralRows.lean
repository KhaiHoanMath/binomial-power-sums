import BinomialPowerSums.KatzIntegralTotal
import BinomialPowerSums.KatzCoherentFinite
import BinomialPowerSums.ComparisonProjectiveRows

/-!
# The form-degree filtration on the integral total complex

A form of degree k on a face of cardinality q contributes to total degree
k + q - 1. For a closed cochain with no components in lower form degrees,
the leading component is a Čech cocycle. If its class vanishes, subtracting
a total boundary removes that component. This gives finite generation of
the projected cycles, even when projection is linear only on cycles.
-/

namespace BinomialPowerSums.Katz

open Finset KatzTwist KatzCoherent
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

variable {σ R : Type} [LinearOrder σ] [CommRing R]
variable {F : ℕ → Presheaf σ R} {m : ℤ} {j k q : ℕ}

namespace FormRows

def filtration (F : ℕ → Presheaf σ R) (m : ℤ) (k : ℕ) : Submodule R (Term F m) where
  carrier := {x | ∀ s n, n < k → (x s).val n = 0}
  zero_mem' _ _ _ := rfl
  add_mem' := by
    intro x y hx hy s n hn
    change (x s).val n + (y s).val n = 0
    rw [hx s n hn,hy s n hn,add_zero]
  smul_mem' := by
    intro a x hx s n hn
    change a • (x s).val n = 0
    rw [hx s n hn,smul_zero]

def row (F : ℕ → Presheaf σ R) (m : ℤ) (k q : ℕ) : Term F m →ₗ[R] (F k).C q where
  toFun x s := (x s.val).val k
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl

def put (m : ℤ) (y : (F k).C q) : Term F m :=
  fun s => if h : s.card = q then Katz.single (F := F) m (y ⟨s,h⟩) else 0

omit [LinearOrder σ] in
theorem row_put (y : (F k).C q) (he : (k:ℤ) + q = m+1) :
    row F m k q (put m y) = y := by
  funext s
  change (put m y s.val).val k = _
  rw [put,dif_pos s.prop]
  exact single_eq _ (by rw [s.prop,he])

omit [LinearOrder σ] in
theorem put_mem (y : (F k).C q) (he : (k:ℤ) + q = m+1) :
    put m y ∈ filtration F m k := by
  intro s n hn
  by_cases h : s.card = q
  · exact off _ (by omega)
  · rw [put,dif_neg h]
    rfl

omit [LinearOrder σ] in
theorem deeper {x : Term F m} (hx : x ∈ filtration F m k)
    (he : (k:ℤ) + q = m+1) (hr : row F m k q x = 0) : x ∈ filtration F m (k+1) := by
  intro s n hn
  by_cases h : n = k
  · subst n
    by_cases hs : s.card = q
    · exact congrFun hr ⟨s,hs⟩
    exact off _ (by omega)
  exact hx _ _ (by omega)

theorem terminal (O : Operators F) {x : Term F j} (hx : x ∈ filtration F j (j+1)) : x = 0 := by
  apply term_ext
  intro s k hk
  rcases s.eq_empty_or_nonempty with rfl | hs
  · exact O.empty _ _
  have := card_pos.mpr hs
  exact hx _ _ (by omega)


variable (O : Operators F)

theorem diff_component {x : Term F m} (hx : x ∈ filtration F m k)
    (s : Finset σ) (n : ℕ) (hn : n ≤ k) (he : (n:ℤ) + s.card = m+1+1) :
    (O.diff m x s).val n = ∑ i ∈ s.attach, sign s i.val •
      (F n).res (erase_subset i.val s) ((x (s.erase i.val)).val n) := by
  have hz : (O.vert m s (x s)).val n = 0 := by
    cases n with
    | zero => exact O.vert_zero _ he
    | succ n => rw [O.vert_succ _ (by omega),hx _ _ (by omega),map_zero,smul_zero]
  rw [O.diff_apply,Submodule.coe_add,Pi.add_apply,Operators.hor_apply x he,hz,add_zero]

theorem diff_mem {x : Term F m} (hx : x ∈ filtration F m k) :
    O.diff m x ∈ filtration F (m+1) k := by
  intro s n hn
  by_cases he : (n:ℤ) + s.card = m+1+1
  · rw [diff_component O hx s n hn.le he]
    apply sum_eq_zero
    intro i _
    rw [hx _ _ hn,map_zero,smul_zero]
  exact off _ he

theorem row_diff {x : Term F m} (hx : x ∈ filtration F m k)
    (he : (k:ℤ) + q = m+1) :
    row F (m+1) k (q+1) (O.diff m x) = (F k).d q (row F m k q x) := by
  funext s
  exact diff_component O hx s.val k le_rfl (by have := s.prop; omega)

theorem lift (y : (F k).C q) (he : (k:ℤ) + q = j) :
    ∃ a, O.prev j a ∈ filtration F j k ∧ row F j k (q+1) (O.prev j a) = (F k).d q y := by
  let m : ℤ := (j:ℤ)-1
  have hm : (k:ℤ) + q = m+1 := by dsimp [m]; omega
  have hy := put_mem y hm
  refine ⟨put m y,?_,?_⟩
  · intro s n hn
    rw [O.prev_apply]
    exact diff_mem O hy s n hn
  · have hh := row_diff O hy hm
    rw [row_put _ hm] at hh
    funext s
    change (O.prev j _ s.val).val k = _
    rw [O.prev_apply]
    exact congrFun hh s

def cycles (j k : ℕ) := filtration F j k ⊓ LinearMap.ker (O.diff j)

theorem cycles_closed (x : cycles O j k) (hk : k ≤ j) :
    row F j k (j-k+1) x.val ∈ LinearMap.ker ((F k).d (j-k+1)) := by
  rw [LinearMap.mem_ker,←row_diff O x.prop.1 (by omega),
    show O.diff _ x.val = 0 from x.prop.2,map_zero]

def leading (j k : ℕ) (hk : k ≤ j) : cycles O j k →ₗ[R] (F k).classes (j-k) :=
  ((F k).classOf (j-k)).comp
    (((row F j k (j-k+1)).comp (cycles O j k).subtype).codRestrict _ fun x =>
      cycles_closed O x hk)


variable {V : Type} [AddCommGroup V] [Module R V]
    (j : ℕ) (π : Term F j →+ V)
    (hπ : ∀ (x : Term F j), O.diff j x = 0 → ∀ a : R, π (a • x) = a • π x)

def project (k : ℕ) : cycles O j k →ₗ[R] V where
  toFun x := π x.val
  map_add' x y := map_add π x.val y.val
  map_smul' a x := hπ _ x.prop.2 a

variable (he : ∀ x : Term F ((j:ℤ)-1), π (O.prev j x) = 0)
    (hsq : ∀ x, O.diff j (O.prev j x) = 0)

include he hsq in
theorem subtract_boundary (hk : k ≤ j) (z : cycles O j k) (hz : leading O j k hk z = 0) :
    project O j π hπ k z ∈ LinearMap.range (project O j π hπ (k+1)) := by
  let b : LinearMap.ker ((F k).d (j-k+1)) :=
    ⟨row F j k (j-k+1) z.val, cycles_closed O z hk⟩
  obtain ⟨y,hy⟩ := ((F k).classOf_eq_zero (j-k) b).mp hz
  obtain ⟨a,ha,hrow⟩ := lift O (j := j) y (by omega)
  have hh : z.val - O.prev j a ∈ filtration F j (k+1) := by
    apply deeper ((filtration F j k).sub_mem z.prop.1 ha) (q := j-k+1) (by omega)
    rw [map_sub,hrow,hy,sub_self]
  have hc : O.diff j (z.val - O.prev j a) = 0 := by
    rw [map_sub,hsq,show O.diff j z.val = 0 from z.prop.2,sub_zero]
  refine ⟨⟨_,hh,hc⟩,?_⟩
  change π (z.val - O.prev j a) = π z.val
  rw [map_sub,he,sub_zero]

end FormRows

open FormRows GeometricObstruction.Ramified.Arithmetic

variable {V : Type} [AddCommGroup V] [Module R V] [IsNoetherianRing R]

/-- Over a Noetherian order the projected integral cycles have finitely
generated image, provided the Čech cohomology in the relevant bidegrees
is finite. The projection need only be linear on closed representatives. -/
theorem Operators.finite_image (O : Operators F) (j : ℕ) (π : Term F j →+ V)
    (hπ : ∀ (x : Term F j), O.diff j x = 0 → ∀ a : R, π (a • x) = a • π x)
    (he : ∀ x : Term F ((j:ℤ)-1), π (O.prev j x) = 0)
    (hsq : ∀ x, O.diff j (O.prev j x) = 0)
    (hf : ∀ n ≤ j, (F n).Small (j-n)) :
    ∃ P : Submodule R V, P.FG ∧ ∀ x : Term F j, O.diff j x = 0 → π x ∈ P := by
  let P (k : ℕ) := LinearMap.range (project O j π hπ k)
  have hP : RowImage.Rows P (j+1) := by
    constructor
    · apply bot_unique
      rintro _ ⟨x,rfl⟩
      change π x.val = 0
      rw [terminal O x.prop.1,map_zero]
    · intro k hk
      have hkj := Nat.le_of_lt_succ hk
      exact ⟨cycles O j k,(F k).classes (j-k),inferInstance,inferInstance,inferInstance,
        inferInstance,(hf k hkj).finite,project O j π hπ k,leading O j k hkj,rfl,
        subtract_boundary O j π hπ he hsq hkj⟩
  refine ⟨P 0,hP.finite,fun x hx => ?_⟩
  exact ⟨⟨x,fun _ _ h => False.elim (Nat.not_lt_zero _ h),hx⟩,rfl⟩

end
end BinomialPowerSums.Katz
