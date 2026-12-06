import BinomialPowerSums.IteratedLogComparison

/-! # Naturality of logarithmic comparison on split charts

Suppose a map between tangential coefficient complexes commutes with the
parameter connection. Extend it over the polynomial and invertible normal
coordinates while fixing those coordinates. Restriction, truncation and the
chain contraction then commute with it on the nose. This supplies the
compatibility needed when chart restrictions preserve the split coordinates.
-/

namespace BinomialPowerSums.ProductLogResidue.Iterated

open PeriodSubquotient

noncomputable section
universe u v
variable {K : Type u} [Field K] [Differential K]
variable {A B C A' B' C' : CoeffComplex.{u,v} K}

namespace ChartMap

/-- Extend a horizontal chain map coefficientwise in an invertible normal coordinate. -/
def punctured (g : ChartMap A B) : ChartMap A.punctured B.punctured where
  f j := LinearMap.prodMap (Finsupp.mapRange.linearMap (g.f (j+1))) (Finsupp.mapRange.linearMap (g.f j))
  chain j x := by
    apply Prod.ext
    · ext n
      exact g.chain (j+1) (x.1 n)
    · ext n
      change g.f (j+1) ((n : K) • x.1 n - A.d j (x.2 n)) =
        (n : K) • g.f (j+1) (x.1 n) - B.d j (g.f j (x.2 n))
      rw [map_sub, map_smul, g.chain]
  horizontal j x := by
    apply Prod.ext
    · ext n
      exact g.horizontal (j+1) (x.1 n)
    · ext n
      exact g.horizontal j (x.2 n)

/-- Extension over m polynomial normal coordinates. -/
def logChart (g : ChartMap A B) : (m : ℕ) → ChartMap (A.logChart m) (B.logChart m)
  | 0 => g
  | n+1 => (logChart g n).log

/-- Extension over m invertible normal coordinates. -/
def torusChart (g : ChartMap A B) : (m : ℕ) → ChartMap (A.torusChart m) (B.torusChart m)
  | 0 => g
  | n+1 => (torusChart g n).punctured

end ChartMap

namespace Retraction

/-- A pair of horizontal chain maps intertwines inclusion, projection and the
chosen chain contraction between two comparisons. -/
structure Compatible (s : Retraction A B) (t : Retraction A' B')
    (a : ChartMap A A') (b : ChartMap B B') : Prop where
  incl : ∀ j x, b.f j (s.incl.f j x) = t.incl.f j (a.f j x)
  proj : ∀ j x, a.f j (s.proj.f j x) = t.proj.f j (b.f j x)
  h : ∀ j x, b.f j (s.h j x) = t.h j (b.f (j+1) x)

namespace Compatible

theorem refl (a : ChartMap A A') : Compatible (Retraction.refl A) (Retraction.refl A') a a where
  incl _ _ := rfl
  proj _ _ := rfl
  h j _ := map_zero (a.f j)

/-- Compose two compatible comparisons along their common intermediate complex. -/
theorem trans {s : Retraction A B} {t : Retraction A' B'} {u : Retraction B C}
    {v : Retraction B' C'} {a : ChartMap A A'} {b : ChartMap B B'} {c : ChartMap C C'}
    (p : Compatible s t a b) (q : Compatible u v b c) :
    Compatible (s.trans u) (t.trans v) a c where
  incl j x := (q.incl j (s.incl.f j x)).trans (congrArg (v.incl.f j) (p.incl j x))
  proj j x := (p.proj j (u.proj.f j x)).trans (congrArg (t.proj.f j) (q.proj j x))
  h j x := by
    change c.f j (u.h j x + u.incl.f j (s.h j (u.proj.f (j+1) x))) =
      v.h j (c.f (j+1) x) + v.incl.f j (t.h j (v.proj.f (j+1) (c.f (j+1) x)))
    rw [map_add, q.h, q.incl, p.h, q.proj]

/-- Restrict coefficients and extend a comparison over a fixed polynomial coordinate. -/
theorem log {s : Retraction A B} {t : Retraction A' B'} {a : ChartMap A A'} {b : ChartMap B B'}
    (p : Compatible s t a b) : Compatible s.log t.log a.log b.log where
  incl j x := by
    apply Prod.ext
    · ext n
      exact p.incl (j+1) (x.1 n)
    · ext n
      exact p.incl j (x.2 n)
  proj j x := by
    apply Prod.ext
    · ext n
      exact p.proj (j+1) (x.1 n)
    · ext n
      exact p.proj j (x.2 n)
  h j x := by
    apply Prod.ext
    · ext n
      exact p.h (j+1) (x.1 n)
    · ext n
      change b.f j (-(s.h j (x.2 n))) = -(t.h j (b.f (j+1) (x.2 n)))
      rw [map_neg, p.h]

/-- The one-coordinate Laurent contraction, which divides a coefficient by its
negative exponent, is natural in the tangential coefficient complex. -/
theorem one [CharZero K] (a : ChartMap A A') :
    Compatible (Retraction.one A) (Retraction.one A') a.log a.punctured where
  incl j x := by
    apply Prod.ext
    · exact (Finsupp.mapDomain_mapRange Int.ofNat x.1 (a.f (j+1))
        (map_zero _) (map_add _)).symm
    · exact (Finsupp.mapDomain_mapRange Int.ofNat x.2 (a.f j)
        (map_zero _) (map_add _)).symm
  proj j x := by apply Prod.ext <;> ext n <;> rfl
  h j x := by
    apply Prod.ext
    · ext n
      change a.f (j+1) ((if n < 0 then (n : K)⁻¹ else 0) • x.2 n) =
        (if n < 0 then (n : K)⁻¹ else 0) • a.f (j+1) (x.2 n)
      exact map_smul _ _ _
    · ext n
      exact map_zero (a.f j)

end Compatible
end Retraction

/-- The horizontal logarithmic comparison on m fixed split normal coordinates
commutes with arbitrary horizontal chain maps on tangential coefficients.
The equality holds for restriction, projection and the homotopy separately. -/
theorem logTorusRetraction_natural [CharZero K] (a : ChartMap A B) :
    ∀ m, Retraction.Compatible (logTorusRetraction A m) (logTorusRetraction B m)
      (a.logChart m) (a.torusChart m)
  | 0 => Retraction.Compatible.refl a
  | m+1 => (logTorusRetraction_natural a m).log.trans (Retraction.Compatible.one (a.torusChart m))

/-- The resulting comparison isomorphisms commute with horizontal
restriction of tangential coefficients on cohomology. -/
theorem logTorusCohomologyEquiv_natural [CharZero K] (a : ChartMap A B)
    (m : ℕ) (q : ℤ) (z : (A.logChart m).cohomology (q-m-1)) :
    (a.torusChart m).onCohomology (q-m-1) (logTorusCohomologyEquiv A m q z) =
      logTorusCohomologyEquiv B m q ((a.logChart m).onCohomology (q-m-1) z) := by
  obtain ⟨x⟩ := z
  apply congrArg (boundariesInCycles _ _).mkQ
  exact Subtype.ext ((logTorusRetraction_natural a m).incl ((q-m-1)+1) x.val)

end
end BinomialPowerSums.ProductLogResidue.Iterated
