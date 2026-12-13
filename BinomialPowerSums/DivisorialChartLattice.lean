import BinomialPowerSums.DivisorialLogLocalTerms
import BinomialPowerSums.DivisorialAffineEquations
import BinomialPowerSums.CartierCrossingQuasiIso

/-! # The intrinsic logarithmic lattice in a finite chart

An ordered list of all the equations defines the same lattice as the
intrinsic divisorial filtration. On a chart of cotangent rank d the full
lattice is its weight d part in every degree, including those above d.
-/

namespace BinomialPowerSums.DivisorialLog
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open KaehlerDifferential ProductLogResidue.SplitLaurent LogBoundary
open scoped ExteriorAlgebra
noncomputable section
universe u
variable {K : Type u} [Field K] {I : Type u} {d : ℕ}
set_option backward.isDefEq.respectTransparency false

section Ring
variable {A S : Type u} [CommRing A] [CommRing S] [Algebra K A] [Algebra K S]

/-- A listing without repetitions gives the same product as the finite index set. -/
theorem prod_list_eq_univ [Fintype I] (t : I → A) (ids : List I)
    (hn : ids.Nodup) (all : ∀ i, i ∈ ids) :
    (ids.map t).prod = ∏ i, t i := by
  classical
  have hu : ids.toFinset = Finset.univ := by ext i; simp [all i]
  rw [← List.prod_toFinset t hn, hu]

/-- Weight d suffices in all degrees. Above d there are no ordered wedge indices. -/
theorem ringWeight_eq_rank (f : A →ₐ[K] S) (b : Module.Basis (Fin d) S Ω[S⁄K]) (n : ℕ) :
    ringWeight f n n = ringWeight f n d := by
  refine le_antisymm ?_ (ringWeight_le_degree f n d)
  by_cases h : n ≤ d
  · exact ringWeight_mono f n h
  intro x _
  have hx : x = 0 := by
    apply (formCoordinates b n).injective
    funext s
    exact (h (by simpa using Fintype.card_le_of_injective s s.injective)).elim
  rw [hx]
  exact Submodule.zero_mem _

variable (f : A →ₐ[K] S) (t : I → A) (ht : ∀ i, Prime (t i) ∨ IsUnit (t i))
  (hr : ∀ i, IsLeftRegular (t i)) (b : Module.Basis (Fin d) A Ω[A⁄K])
  (ids : List I) (hn : ids.Nodup) (all : ∀ i, i ∈ ids)
  [alg : Algebra A S] [IsScalarTower K A S] [IsLocalization.Away (ids.map t).prod S]
  (hf : ∀ a, algebraMap A S a = f a)

include ht hr hn hf in
/-- The equation list computes every intrinsic weight on the localization. -/
theorem ringWeight_eq_componentWeight (n w : ℕ) :
    ringWeight f n w =
      weightSpace (K:=K) (A:=A) (componentUnit (S:=S) t ids all) n w := by
  have ha : alg = f.toRingHom.toAlgebra := Algebra.algebra_ext _ _ hf
  subst alg
  classical
  let := f.toRingHom.toAlgebra
  let := Fintype.ofSurjective (fun i : Fin ids.length => ids.get i)
    (fun i => List.mem_iff_get.mp (all i))
  have : IsLocalization.Away (∏ i, t i) S := by
    rw [← prod_list_eq_univ t ids hn all]
    infer_instance
  have hu : equationUnit (S:=S) t = componentUnit (S:=S) t ids all := by
    funext i
    apply Units.ext
    exact (equation_isUnit t i).unit_spec.trans (componentUnit_val t ids all i).symm
  have hw := divisorialWeight_eq_primeEquations_of_regular_prime_or_unit (K:=K) (S:=S) t ht hr n w
  rw [hu] at hw
  exact congrArg (Submodule.restrictScalars K) hw

include ht hr b hn hf in
/-- The full lattice in an arbitrary degree is exactly the fixed weight used
in the crossing comparison, with the same list of component units. -/
theorem ringWeight_eq_componentLattice (n : ℕ) :
    ringWeight f n n =
      weightSpace (K:=K) (A:=A) (componentUnit (S:=S) t ids all) n d := by
  let c := b.ofIsLocalizedModule S (Submonoid.powers (ids.map t).prod)
    (KaehlerDifferential.map K K A S)
  rw [ringWeight_eq_rank f c n]
  exact ringWeight_eq_componentWeight f t ht hr ids hn all hf n d

end Ring

variable {X : Scheme.{u}} (p : X ⟶ Spec (.of K)) (U V : Opens X) [Fintype I]
private abbrev R := SchemeForms.regularAlgebras p

/-- The ring of sections on the punctured open is the required principal
localization, in the ordering of the chart equations. -/
theorem chartLocalization (t : I → (R p).obj (op V)) (hV : IsAffineOpen V)
    (hcut : V ⊓ U = X.basicOpen (∏ i, t i)) (ids : List I)
    (hn : ids.Nodup) (all : ∀ i, i ∈ ids) :
    letI := (toPuncturedRing p U (op V)).toRingHom.toAlgebra
    IsLocalization.Away (ids.map t).prod ((R p).obj (puncturedOpen U (op V))) := by
  let := (toPuncturedRing p U (op V)).toRingHom.toAlgebra
  rw [prod_list_eq_univ t ids hn all]
  have he : (puncturedOpen U (op V)).unop = X.basicOpen (∏ i, t i) :=
    (Opens.functor_map_eq_inf U V).trans hcut
  have hle : (puncturedOpen U (op V)).unop ≤ V :=
    (Opens.functor_map_eq_inf U V).le.trans inf_le_left
  exact hV.isLocalization_of_eq_basicOpen (∏ i, t i) (homOfLE hle) he

end
end BinomialPowerSums.DivisorialLog
