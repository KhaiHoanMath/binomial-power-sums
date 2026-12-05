import BinomialPowerSums.RelativeGeometricFiltration
import Mathlib.LinearAlgebra.Prod

/-! # Finite sums of geometric periods

The integral blocks for different companions can live on varieties of
different dimensions. In a common differential module, their linear
combinations and the polynomial correction from initial coefficients can
be treated without choosing a common presentation of the varieties.
-/

namespace BinomialPowerSums.PeriodSubquotient

universe u v
open scoped Differential

variable {K : Type u} [Field K] [Differential K]
variable {P : DifferentialProperty.{u,v} K} (hP : SerreClosed P)
variable {V W : Type v} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

/-- Direct sum of two connections. -/
def Connection.prod (D : Connection K V) (E : Connection K W) : Connection K (V × W) where
  deriv := D.deriv.prodMap E.deriv
  leibniz k x := Prod.ext (D.leibniz k x.1) (E.leibniz k x.2)

include hP

theorem SerreClosed.prod (D : Connection K V) (E : Connection K W) (hD : P D) (hE : P E) :
    P (D.prod E) := by
  apply hP.of_exact D (D.prod E) E (LinearMap.inl K V W) (LinearMap.snd K V W)
  · intro v
    change (D.deriv v, 0) = (D.deriv v, E.deriv 0)
    rw [map_zero]
  · intro x
    rfl
  · exact LinearMap.range_inl K V W
  · exact hD
  · exact hE

/-- A surjective horizontal map presents its target as the differential
quotient by its kernel. -/
theorem SerreClosed.of_horizontal_surjective (D : Connection K V) (E : Connection K W)
    (f : V →ₗ[K] W) (hf : D.Horizontal E f) (hs : Function.Surjective f) (hD : P D) :
    P E := by
  apply hP.equiv _ _ (f.quotKerEquivOfSurjective hs) _ (hP.quot D _ hf.ker_stable hD)
  rintro ⟨v⟩
  exact (hf v : f (D.deriv v) = E.deriv (f v))

/-- A horizontal period evaluation takes any class in a given Serre class of
connections to a period whose cyclic module belongs to the same class. -/
theorem SerreClosed.cyclic_image (D : Connection K V) (E : Connection K W)
    (L : V →ₗ[K] W) (hL : D.Horizontal E L) (v : V) (hD : P D) :
    P (E.restrictCyclic (L v)) := by
  obtain ⟨S, hS, e, _, he⟩ := cyclic_period_subquotient D E L hL v
  apply hP.equiv _ _ e _ (hP.quot (D.restrictCyclic v) S hS
    (hP.sub D (D.cyclic v) (fun _ hx ↦ D.cyclic_stable v hx) hD))
  rintro ⟨x⟩
  exact he x

omit hP in
private def generator (E : Connection K W) (v : W) : E.cyclic v :=
  ⟨v, Submodule.subset_span ⟨0, rfl⟩⟩

theorem SerreClosed.cyclic_add (E : Connection K W) (x y : W)
    (hx : P (E.restrictCyclic x)) (hy : P (E.restrictCyclic y)) :
    P (E.restrictCyclic (x+y)) := by
  let D := (E.restrictCyclic x).prod (E.restrictCyclic y)
  let L := (E.cyclic x).subtype.comp (LinearMap.fst K _ (E.cyclic y)) +
    (E.cyclic y).subtype.comp (LinearMap.snd K (E.cyclic x) _)
  have hL : D.Horizontal E L := by
    intro v
    exact (map_add E.deriv (v.1 : W) (v.2 : W)).symm
  exact hP.cyclic_image D E L hL (generator E x, generator E y) (hP.prod _ _ hx hy)

theorem SerreClosed.cyclic_smul (E : Connection K W) (k : K) (x : W)
    (hx : P (E.restrictCyclic x)) : P (E.restrictCyclic (k • x)) :=
  hP.cyclic_image (E.restrictCyclic x) E (E.cyclic x).subtype (fun _ ↦ rfl)
    (k • generator E x) hx

/-- A rational finite-prefix term and finitely many companion periods give
a geometric cyclic module whenever the summands do. The weights may even
be rational functions in the parameter. -/
theorem SerreClosed.corrected_period_sum {ι : Type*} (E : Connection K W)
    (s : Finset ι) (k : ι → K) (w : ι → W) (p : W)
    (hw : ∀ i ∈ s, P (E.restrictCyclic (w i))) (hp : P (E.restrictCyclic p)) :
    P (E.restrictCyclic (p + ∑ i ∈ s, k i • w i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, add_zero]; exact hp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, add_comm (k i • w i), ← add_assoc]
    exact hP.cyclic_add E _ _ (ih (fun j hj ↦ hw j (Finset.mem_insert_of_mem hj)))
      (hP.cyclic_smul E _ _ (hw i (Finset.mem_insert_self i s)))

end BinomialPowerSums.PeriodSubquotient
