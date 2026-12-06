import BinomialPowerSums.LaurentProductLogCohomology

/-! # Logarithmic comparison with several split normal coordinates

A split product with coordinate hyperplanes is built by adjoining one
normal coordinate at a time. Inverting all normal coordinates gives the
complex of forms on the complement. The restriction from logarithmic
forms is a horizontal chain homotopy equivalence over a differential
field of characteristic zero. All maps act on finite Laurent expansions.
In particular the normal contraction in an inner coordinate changes sign
on forms with an outer normal differential.

The construction is for split product charts, with the parameter
connection fixing every normal coordinate. It does not assume a
comparison theorem on their cohomology.
-/

namespace BinomialPowerSums.ProductLogResidue.Iterated

open PeriodSubquotient
open CategoryTheory

noncomputable section
universe u v

variable (K : Type u) [Field K] [Differential K]

/-- An integer-graded coefficient complex carrying a parameter connection. -/
structure CoeffComplex where
  X : ℤ → ModuleCat.{v} K
  d : ∀ j, X j →ₗ[K] X (j+1)
  sq : ∀ j x, d (j+1) (d j x) = 0
  nabla : ∀ j, Connection K (X j)
  hd : ∀ j, (nabla j).Horizontal (nabla (j+1)) (d j)

variable {K}

namespace CoeffComplex

/-- Use a given horizontal complex of modules as the tangential complex. -/
def ofComplex (C : CochainComplex (ModuleCat.{v} K) ℤ)
    (D : ∀ j, Connection K (C.X j))
    (hD : ∀ j, (D j).Horizontal (D (j+1)) (C.d j (j+1)).hom) :
    CoeffComplex.{u,v} K where
  X := C.X
  d j := (C.d j (j+1)).hom
  sq j x := LinearMap.congr_fun
    (congrArg ModuleCat.Hom.hom (C.d_comp_d j (j+1) ((j+1)+1))) x
  nabla := D
  hd := hD

abbrev forms (C : CoeffComplex.{u,v} K) (j : ℤ) := (C.X j : Type v)

/-- Adjoin a polynomial coordinate with the logarithmic basis 1, dlog x. -/
def log (C : CoeffComplex.{u,v} K) : CoeffComplex.{u,v} K where
  X j := ModuleCat.of K (Forms C.forms j)
  d := Laurent.logLinearD C.forms C.d
  sq := logD_sq C.forms C.d C.sq
  nabla := parameterConnection C.forms C.nabla
  hd j := logD_horizontal C.forms C.d C.nabla C.hd j

/-- Invert the new coordinate, allowing all integer exponents. -/
def punctured (C : CoeffComplex.{u,v} K) : CoeffComplex.{u,v} K where
  X j := ModuleCat.of K (Laurent.LForms C.forms j)
  d := Laurent.openD C.forms C.d
  sq := Laurent.openD_sq C.forms C.d C.sq
  nabla := Laurent.openConnection C.forms C.nabla
  hd := Laurent.openD_horizontal C.forms C.d C.nabla C.hd

/-- Adjoin a prescribed number of polynomial logarithmic coordinates. -/
def logChart (C : CoeffComplex.{u,v} K) : ℕ → CoeffComplex.{u,v} K
  | 0 => C
  | n+1 => (logChart C n).log

/-- Adjoin the same number of invertible coordinates. -/
def torusChart (C : CoeffComplex.{u,v} K) : ℕ → CoeffComplex.{u,v} K
  | 0 => C
  | n+1 => (torusChart C n).punctured

end CoeffComplex

variable {A B C : CoeffComplex.{u,v} K}

/-- A degree-preserving map commuting with both differentials. -/
structure ChartMap (A B : CoeffComplex.{u,v} K) where
  f : ∀ j, A.X j →ₗ[K] B.X j
  chain : ∀ j x, f (j+1) (A.d j x) = B.d j (f j x)
  horizontal : ∀ j, (A.nabla j).Horizontal (B.nabla j) (f j)

namespace ChartMap

def id (A : CoeffComplex.{u,v} K) : ChartMap A A where
  f _ := LinearMap.id
  chain _ _ := rfl
  horizontal _ _ := rfl

def trans (g : ChartMap A B) (h : ChartMap B C) : ChartMap A C where
  f j := (h.f j).comp (g.f j)
  chain j x := by change h.f _ (g.f _ _) = _; rw [g.chain, h.chain]; rfl
  horizontal j x := by change h.f _ (g.f _ _) = _; rw [g.horizontal j, h.horizontal j]; rfl

private def coeffMap {M N : Type v} [AddCommGroup M] [AddCommGroup N]
    [Module K M] [Module K N] (f : M →ₗ[K] N) :
    Coeff M →ₗ[K] Coeff N := Finsupp.mapRange.linearMap f

/-- Extend a horizontal chain map coefficientwise in a polynomial normal
coordinate, preserving the two summands in the logarithmic basis. -/
def log (g : ChartMap A B) : ChartMap A.log B.log where
  f j := LinearMap.prodMap (coeffMap (g.f (j+1))) (coeffMap (g.f j))
  chain j x := by
    apply Prod.ext
    · ext n
      exact g.chain (j+1) (x.1 n)
    · ext n
      change g.f (j+1) (n • x.1 n - A.d j (x.2 n)) =
        n • g.f (j+1) (x.1 n) - B.d j (g.f j (x.2 n))
      rw [map_sub, map_nsmul, g.chain]
  horizontal j x := by
    apply Prod.ext
    · ext n
      exact g.horizontal (j+1) (x.1 n)
    · ext n
      exact g.horizontal j (x.2 n)

end ChartMap

/-- A horizontal deformation retraction with an explicit cochain homotopy.
The index of h is its target degree. -/
structure Retraction (A B : CoeffComplex.{u,v} K) where
  incl : ChartMap A B
  proj : ChartMap B A
  left : ∀ j x, proj.f j (incl.f j x) = x
  h : ∀ j, B.X (j+1) →ₗ[K] B.X j
  h_horizontal : ∀ j, (B.nabla (j+1)).Horizontal (B.nabla j) (h j)
  homotopy : ∀ j x, B.d j (h j x) + h (j+1) (B.d (j+1) x) =
    x - incl.f (j+1) (proj.f (j+1) x)

namespace Retraction

def refl (A : CoeffComplex.{u,v} K) : Retraction A A where
  incl := ChartMap.id A
  proj := ChartMap.id A
  left _ _ := rfl
  h _ := 0
  h_horizontal _ _ := (map_zero _).symm
  homotopy j x := by change A.d j 0 + 0 = x - x; simp

/-- Retractions compose, with homotopy h₂+i₂h₁p₂. -/
def trans (s : Retraction A B) (t : Retraction B C) : Retraction A C where
  incl := s.incl.trans t.incl
  proj := t.proj.trans s.proj
  left j x := by change s.proj.f _ (t.proj.f _ (t.incl.f _ (s.incl.f _ x))) = _; rw [t.left, s.left]
  h j := t.h j + (t.incl.f j).comp ((s.h j).comp (t.proj.f (j+1)))
  h_horizontal j x := by
    change t.h j ((C.nabla (j+1)).deriv x) +
      t.incl.f j (s.h j (t.proj.f (j+1) ((C.nabla (j+1)).deriv x))) =
      (C.nabla j).deriv (t.h j x + t.incl.f j (s.h j (t.proj.f (j+1) x)))
    rw [map_add, t.h_horizontal j, t.proj.horizontal (j+1), s.h_horizontal j, t.incl.horizontal j]
  homotopy j x := by
    change C.d j (t.h j x + t.incl.f j (s.h j (t.proj.f (j+1) x))) +
      (t.h (j+1) (C.d (j+1) x) +
        t.incl.f (j+1) (s.h (j+1) (t.proj.f ((j+1)+1) (C.d (j+1) x)))) =
      x - t.incl.f (j+1) (s.incl.f (j+1) (s.proj.f (j+1) (t.proj.f (j+1) x)))
    rw [map_add, ← t.incl.chain j, t.proj.chain (j+1)]
    have hs := congrArg (t.incl.f (j+1)) (s.homotopy j (t.proj.f (j+1) x))
    rw [map_add, map_sub] at hs
    calc
      _ = (C.d j (t.h j x) + t.h (j+1) (C.d (j+1) x)) +
        (t.incl.f (j+1) (B.d j (s.h j (t.proj.f (j+1) x))) +
         t.incl.f (j+1) (s.h (j+1) (B.d (j+1) (t.proj.f (j+1) x)))) := by abel
      _ = _ := by rw [t.homotopy, hs]; abel

/-- Extend the homotopy coefficientwise. The minus sign on its normal
component is necessary because dlog x has odd degree. -/
def log (s : Retraction A B) : Retraction A.log B.log where
  incl := s.incl.log
  proj := s.proj.log
  left j x := by
    apply Prod.ext
    · ext n
      exact s.left (j+1) (x.1 n)
    · ext n
      exact s.left j (x.2 n)
  h j := LinearMap.prodMap (Finsupp.mapRange.linearMap (s.h (j+1)))
    (Finsupp.mapRange.linearMap (-s.h j))
  h_horizontal j x := by
    apply Prod.ext
    · ext n
      exact s.h_horizontal (j+1) (x.1 n)
    · ext n
      change -(s.h j ((B.nabla (j+1)).deriv (x.2 n))) = (B.nabla j).deriv (-s.h j (x.2 n))
      rw [map_neg, s.h_horizontal]
  homotopy j x := by
    apply Prod.ext
    · ext n
      exact s.homotopy (j+1) (x.1 n)
    · ext n
      change (n • s.h (j+1) (x.1 n) - B.d j (-s.h j (x.2 n))) +
        -(s.h (j+1) (n • x.1 n - B.d (j+1) (x.2 n))) =
        x.2 n - s.incl.f (j+1) (s.proj.f (j+1) (x.2 n))
      rw [map_neg, map_sub, map_nsmul, ← s.homotopy]
      abel

/-- The existing one-coordinate contraction with horizontal inclusion,
truncation and homotopy. -/
def one [CharZero K] (A : CoeffComplex.{u,v} K) : Retraction A.log A.punctured where
  incl := { f := Laurent.includeLog A.forms
            chain := Laurent.includeLog_differential A.forms A.d
            horizontal := Laurent.includeLog_horizontal A.forms A.nabla }
  proj := { f := Laurent.projectLog A.forms
            chain := Laurent.projectLog_differential A.forms A.d
            horizontal := Laurent.projectLog_horizontal A.forms A.nabla }
  left := Laurent.projectLog_includeLog A.forms
  h := Laurent.homotopy A.forms
  h_horizontal := Laurent.homotopy_horizontal A.forms A.nabla
  homotopy := Laurent.homotopy_identity A.forms A.d

end Retraction

/-- Restriction from polynomial logarithmic forms to the complement of any
finite number of split coordinate hyperplanes is a horizontal deformation
retraction in all degrees. The retraction drops negative exponents in each
normal coordinate. -/
def logTorusRetraction [CharZero K] (C : CoeffComplex.{u,v} K) :
    (n : ℕ) → Retraction (C.logChart n) (C.torusChart n)
  | 0 => Retraction.refl C
  | n+1 => (logTorusRetraction C n).log.trans (Retraction.one (C.torusChart n))

/-- A closed Laurent form on the punctured chart is cohomologous to the
restriction of its polynomial logarithmic truncation. The primitive is
constructed by the multicoordinate homotopy. -/
theorem closed_sub_restriction [CharZero K] (C : CoeffComplex.{u,v} K) (n : ℕ)
    (j : ℤ) (x : (C.torusChart n).X (j+1)) (hx : (C.torusChart n).d (j+1) x = 0) :
    (C.torusChart n).d j ((logTorusRetraction C n).h j x) =
      x - (logTorusRetraction C n).incl.f (j+1) ((logTorusRetraction C n).proj.f (j+1) x) := by
  simpa [hx] using (logTorusRetraction C n).homotopy j x

/-- A logarithmic cycle which is exact on the complement already has a
logarithmic primitive, given by projecting any Laurent primitive. -/
theorem restriction_boundary_iff [CharZero K] (C : CoeffComplex.{u,v} K) (n : ℕ)
    (j : ℤ) (x : (C.logChart n).X (j+1)) :
    (∃ y, (C.torusChart n).d j y = (logTorusRetraction C n).incl.f (j+1) x) ↔
      ∃ z, (C.logChart n).d j z = x := by
  let s := logTorusRetraction C n
  constructor
  · rintro ⟨y,hy⟩
    refine ⟨s.proj.f j y, ?_⟩
    rw [← s.proj.chain, hy, s.left]
  · rintro ⟨z,hz⟩
    refine ⟨s.incl.f j z, ?_⟩
    rw [← s.incl.chain, hz]

namespace CoeffComplex

/-- Cohomology at the middle term of the two differentials starting at j. -/
abbrev cohomology (A : CoeffComplex.{u,v} K) (j : ℤ) :=
  LinearMap.ker (A.d (j+1)) ⧸ boundariesInCycles (A.d j) (A.d (j+1))

/-- The parameter connection on cohomology of the coefficient complex. -/
def cohomConnection (A : CoeffComplex.{u,v} K) (j : ℤ) :
    Connection K (A.cohomology j) :=
  cohomologyConnection _ _ _ _ _ (A.hd j) (A.hd (j+1))

end CoeffComplex

/-- The map induced by a horizontal chain map on cycles modulo boundaries. -/
def ChartMap.onCohomology (g : ChartMap A B) (j : ℤ) :
    A.cohomology j →ₗ[K] B.cohomology j :=
  let cycles := ((g.f (j+1)).comp (LinearMap.ker (A.d (j+1))).subtype).codRestrict
    (LinearMap.ker (B.d (j+1))) (by
      intro x
      change B.d (j+1) (g.f _ x.val) = 0
      rw [← g.chain, show A.d (j+1) x.val = 0 from x.property, map_zero])
  (boundariesInCycles _ _).mapQ (boundariesInCycles _ _) cycles (by
    rintro ⟨x,hx⟩ ⟨y,hy⟩
    exact ⟨g.f j y, (g.chain j y).symm.trans (congrArg (g.f (j+1)) hy)⟩)

/-- Horizontality descends to the induced map on cohomology. -/
theorem ChartMap.onCohomology_horizontal (g : ChartMap A B) (j : ℤ) :
    (A.cohomConnection j).Horizontal (B.cohomConnection j) (g.onCohomology j) := by
  rintro ⟨x⟩
  apply congrArg (boundariesInCycles _ _).mkQ
  exact Subtype.ext (g.horizontal (j+1) x.val)

/-- A horizontal deformation retraction induces an isomorphism on ordinary
cohomology by inclusion of cycles and projection of representatives. -/
def Retraction.cohomologyEquiv (s : Retraction A B) (j : ℤ) :
    A.cohomology j ≃ₗ[K] B.cohomology j :=
  { s.incl.onCohomology j with
    invFun := s.proj.onCohomology j
    left_inv := by
      rintro ⟨x⟩
      apply congrArg (boundariesInCycles _ _).mkQ
      exact Subtype.ext (s.left (j+1) x.val)
    right_inv := by
      rintro ⟨x⟩
      symm
      apply (Submodule.Quotient.eq _).mpr
      refine ⟨s.h j x.val, ?_⟩
      have h := s.homotopy j x.val
      rw [show B.d (j+1) x.val = 0 from x.property, map_zero, add_zero] at h
      exact h }

/-- Horizontal logarithmic comparison for m split hypersurfaces in total
degree q. Each use of the single-coordinate normal form puts the
tangential summand in index one higher, so the two adjacent differentials
start in the chart at q−m−1. -/
def logTorusCohomologyEquiv [CharZero K] (C : CoeffComplex.{u,v} K) (m : ℕ) (q : ℤ) :
    (C.logChart m).cohomology (q-m-1) ≃ₗ[K] (C.torusChart m).cohomology (q-m-1) :=
  (logTorusRetraction C m).cohomologyEquiv (q-m-1)

/-- The isomorphism commutes with the parameter connection in all degrees. -/
theorem logTorusCohomologyEquiv_horizontal [CharZero K] (C : CoeffComplex.{u,v} K)
    (m : ℕ) (q : ℤ) :
    ((C.logChart m).cohomConnection (q-m-1)).Horizontal
      ((C.torusChart m).cohomConnection (q-m-1)) (logTorusCohomologyEquiv C m q).toLinearMap :=
  (logTorusRetraction C m).incl.onCohomology_horizontal (q-m-1)

end
end BinomialPowerSums.ProductLogResidue.Iterated
