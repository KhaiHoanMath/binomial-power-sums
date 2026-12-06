import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.Algebra.BigOperators.Group.List.Lemmas

namespace BinomialPowerSums.LogBoundary
noncomputable section
variable {A S J : Type*} [CommRing A] [CommRing S] [Algebra A S]
variable (r : J → A) (ids : List J) [IsLocalization.Away (ids.map r).prod S]

theorem component_isUnit (j : J) (hj : j ∈ ids) : IsUnit (algebraMap A S (r j)) :=
  IsLocalization.Away.isUnit_of_dvd (ids.map r).prod (List.dvd_prod (List.mem_map.mpr ⟨j, hj, rfl⟩))

def componentUnit (h : ∀ j, j ∈ ids) (j : J) : Sˣ :=
  (component_isUnit (S := S) r ids j (h j)).unit

@[simp] theorem componentUnit_val (h : ∀ j, j ∈ ids) (j : J) :
    (componentUnit (S := S) r ids h j : S) = algebraMap A S (r j) :=
  (component_isUnit (S := S) r ids j (h j)).unit_spec

omit [IsLocalization.Away (ids.map r).prod S] in
theorem product_units_val {u : J → Sˣ} (h : ∀ j, (u j : S) = algebraMap A S (r j)) :
    ((ids.map u).prod : S) = algebraMap A S (ids.map r).prod := by
  induction ids with
  | nil => simp
  | cons i l ih => simp only [List.map_cons, List.prod_cons, Units.val_mul, h, map_mul]; rw [ih]

end
end BinomialPowerSums.LogBoundary
