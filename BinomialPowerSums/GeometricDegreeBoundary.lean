import BinomialPowerSums.GeometricDegreeFree

/-! # Comparing through an exact sequence of cochains

The degree-preserving action on the relative cochains is constructed
from a graded splitting of the Katz–Oda sequence. The kernel carries
the negative differential, as required by the shift. Only the local
parameter coefficient of the absolute differential has to be calculated.
Compatibility on cohomology can be checked using arbitrary lifts of
individual closed representatives, independently of the splitting.
-/

namespace BinomialPowerSums.GeometricObstruction.Ramified.Arithmetic

open QuarticJet QuarticJet.Frobenius PrimeJet CompanionJets PeriodSubquotient RelativePeriodAlgebra
open Filter
open scoped Differential PowerSeries LaurentSeries RatFunc Polynomial
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] rationalParameter baseAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000
local notation "QK" => RatFunc ℚ

variable {C E : Type} [AddCommGroup C] [AddCommGroup E]

/-- A split sequence on underlying additive groups with no compatibility
between the splitting and the differential required. Here C denotes the
total relative cochains and E denotes the absolute cochains modulo terms
of parameter degree at least two. -/
structure Sequence (C E : Type) [AddCommGroup C] [AddCommGroup E] where
  d : C →+ C
  δ : E →+ E
  incl : C →+ E
  proj : E →+ C
  split : C →+ E
  d_square : ∀ x, d (d x) = 0
  δ_square : ∀ x, δ (δ x) = 0
  inj : Function.Injective incl
  kernel : ∀ x, proj x = 0 ↔ ∃ y, incl y = x
  section_proj : ∀ x, proj (split x) = x
  quotient_d : ∀ x, proj (δ x) = d (proj x)
  shifted_d : ∀ x, δ (incl x) = -incl (d x)

namespace Sequence

variable (S : Sequence C E)

private theorem exists_boundary (x : C) :
    ∃ y, S.incl y = S.δ (S.split x) - S.split (S.d x) := by
  apply (S.kernel _).mp
  rw [map_sub,S.quotient_d,S.section_proj,S.section_proj,sub_self]

/-- The degree-preserving lift of the connecting operation. -/
def boundary : C →+ C where
  toFun x := (S.exists_boundary x).choose
  map_zero' := S.inj (by rw [(S.exists_boundary 0).choose_spec]; simp)
  map_add' x y := S.inj (by
    rw [(S.exists_boundary _).choose_spec,map_add S.incl,(S.exists_boundary x).choose_spec,
      (S.exists_boundary y).choose_spec]
    simp only [map_add]
    abel)

theorem incl_boundary (x : C) :
    S.incl (S.boundary x) = S.δ (S.split x) - S.split (S.d x) :=
  (S.exists_boundary x).choose_spec

theorem commute : Function.Commute S.boundary S.d := by
  intro x
  apply S.inj
  apply neg_injective
  rw [← S.shifted_d,S.incl_boundary,S.incl_boundary,map_sub,S.δ_square,
    S.d_square,map_zero,zero_sub,sub_zero]

/-- On a closed class the boundary can be read using any absolute lift.
The difference of the two answers is an explicit relative coboundary. -/
theorem boundary_of_lift {x y : C} (hx : S.d x = 0)
    {a : E} (ha : S.proj a = x) (hy : S.δ a = S.incl y) :
    ∃ z, y = S.boundary x + S.d z := by
  have h : S.proj (S.split x - a) = 0 := by rw [map_sub,S.section_proj,ha,sub_self]
  obtain ⟨z,hz⟩ := (S.kernel _).mp h
  have hdz := congrArg S.δ hz
  rw [S.shifted_d,map_sub,hy] at hdz
  refine ⟨z,S.inj ?_⟩
  rw [map_add,S.incl_boundary,hx,map_zero,sub_zero]
  rw [← neg_inj,neg_add,hdz]
  abel

end Sequence

/-- Čech degree filtrations on the short exact sequence. Projection to
the graded relative forms and extraction of the parameter coefficient
give the local descriptions. The parameter differential for the Euler
operator is dz/z. -/
structure Charts (p j : ℕ) (S : Sequence C E) where
  degree : AddSubgroup C
  next : AddSubgroup E
  F : ℕ → AddSubgroup C
  H : ℕ → AddSubgroup E
  degree_δ : ∀ x ∈ degree, S.δ (S.split x) ∈ next
  degree_d : ∀ x ∈ degree, S.split (S.d x) ∈ next
  degree_incl : ∀ x, S.incl x ∈ next → x ∈ degree
  first : F 0 = ⊤
  last : ∀ x ∈ degree, x ∈ F (j+1) → x = 0
  d_mem : ∀ k, ∀ x ∈ F k, S.d x ∈ F k
  δ_mem : ∀ k, ∀ x ∈ H k, S.δ x ∈ H k
  split_mem : ∀ k, ∀ x ∈ F k, S.split x ∈ H k
  strict : ∀ k x, S.incl x ∈ H k → x ∈ F k
  forms : ∀ k ≤ j, ∃ (A : Type) (_ : Ring A) (G : Calculus p A)
      (π : C →+ A) (res : E →+ A),
    (∀ x ∈ F k, res (S.incl x) = π x) ∧
    (∀ x ∈ F k, res (S.split x) = 0) ∧
    (∀ x ∈ F k, res (S.δ (S.split x)) = G.lie (π x)) ∧
    (∀ x ∈ F k, π (S.d x) = G.d (π x)) ∧
    (∀ x ∈ F k, π x = 0 → x ∈ F (k+1)) ∧
    (∀ x ∈ F k, x ∈ degree → ∃ y ∈ F k, S.d y ∈ degree ∧ π y = G.contraction (π x))

variable {p j : ℕ} {S : Sequence C E}

namespace Charts

variable (X : Charts p j S)

theorem boundary_mem (k : ℕ) {x : C} (hx : x ∈ X.F k) : S.boundary x ∈ X.F k := by
  apply X.strict
  rw [S.incl_boundary]
  exact (X.H k).sub_mem (X.δ_mem k _ (X.split_mem k x hx)) (X.split_mem k _ (X.d_mem k x hx))

/-- The connection and its action on the associated graded pieces follow
from the cochain sequence and the parameter coefficient. -/
def filtered : Filtered p j C where
  d := S.d
  T := S.boundary
  degree := X.degree
  F := X.F
  square_zero := S.d_square
  commute := S.commute
  degree_T := by
    intro x hx
    apply X.degree_incl
    rw [S.incl_boundary]
    exact X.next.sub_mem (X.degree_δ x hx) (X.degree_d x hx)
  first := X.first
  last := X.last
  d_mem := X.d_mem
  T_mem := fun k _ hx => X.boundary_mem k hx
  local_forms := by
    intro k hk
    obtain ⟨A,_,G,π,res,hi,hs,hδ,hd,hker,hlift⟩ := X.forms k hk
    refine ⟨A,inferInstance,G,π,?_,hd,hker,hlift⟩
    intro x hx
    rw [← hi _ (X.boundary_mem k hx),S.incl_boundary,map_sub,hδ _ hx,
      hs _ (X.d_mem k _ hx),sub_zero]

/-- A consequence entirely in characteristic p for an arbitrary
Katz–Oda cochain extension with such charts. -/
theorem boundary_curvature_exact (hp : p.Prime) {x : C} (hx : x ∈ X.degree)
    (hd : S.d x = 0) : ∃ y, (curvature S.boundary p)^[j+1] x = S.d y :=
  X.filtered.curvature_exact hp hx hd

end Charts

/-- Comparison of an integral operator with a cochain sequence by absolute
lifts. In particular no action on the relative cohomology is supplied. -/
structure Cocycles {M : Type} [AddCommGroup M] (U : M →+ M) (X : Charts p j S) where
  lift : M →+ C
  degree : ∀ x, lift x ∈ X.degree
  closed : ∀ x, S.d (lift x) = 0
  absolute : ∀ x, ∃ a : E, S.proj a = lift x ∧ S.δ a = S.incl (lift (U x))
  detect : ∀ x, (∃ y, lift x = S.d y) → ∃ z, x = p • z

def Cocycles.reduction {M : Type} [AddCommGroup M] {U : M →+ M} {X : Charts p j S}
    (L : Cocycles U X) : Reduction U X.filtered where
  lift := L.lift
  degree := L.degree
  closed := L.closed
  horizontal := by
    intro x
    obtain ⟨_,h,h'⟩ := L.absolute x
    exact S.boundary_of_lift (L.closed x) h h'
  detect := L.detect

variable {V : Type} [AddCommGroup V] [Module QK V] {ι : Type} [Fintype ι]
  {D : Connection QK V} {B : Module.Basis ι QK V}

/-- Cochain data on a free model imply the required arithmetic comparison. -/
theorem Model.comparison_of_cocycles (R : Model D B) (X : Charts p j S)
    (L : Cocycles R.action X) : R.Comparison p j :=
  ⟨C,inferInstance,X.filtered,⟨L.reduction⟩⟩

end
end BinomialPowerSums.GeometricObstruction.Ramified.Arithmetic
