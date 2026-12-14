import BinomialPowerSums.FiniteConnectionFiltration
import BinomialPowerSums.MiddleConstituentTwo

/-! # Projective geometric filtrations with a cohomological degree bound

The leaves are actual horizontal subquotients of middle cohomology of
smooth projective schemes over `ℚ(z)`, with dimensions and degrees at
most the stated bound. Finite extensions of these leaves form a Serre class. For a
finite-dimensional connection, membership is equivalent to this projective
bound for all simple constituents.

This is a finite-extension assertion. It does not turn an arbitrary
connection into a subquotient of a single projective cohomology group.
-/

namespace BinomialPowerSums.PeriodSubquotient

open AlgebraicGeometry CategoryTheory ParameterCotangent RelativePeriodAlgebra
open ProjectivePolynomialChart
noncomputable section
local notation "K" => RatFunc ℚ
attribute [local instance] rationalParameter HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 6000
set_option maxHeartbeats 700000

/-- A single smooth projective realization in a nonnegative degree at
most `q`, equal to the model's relative dimension. The actual finite
projective-space embedding is part of the conclusion. -/
def ProjectiveDegreeAtMost (q : ℕ) {V : Type} [AddCommGroup V] [Module K V]
    (D : Connection K V) : Prop :=
  ∃ m : ℕ, m ≤ q ∧ ∃ (X : Scheme) (p : X ⟶ Spec (.of K)) (hs : Smooth p)
    (n : ℕ) (i : X ⟶ projectiveSpace (Option (Fin n)) K),
    IsClosedImmersion i ∧ i ≫ structureMap (Option (Fin n)) K = p ∧
      SmoothOfRelativeDimension m p ∧
        D.IsSubquotientOf (@gaussManinConnection X p hs (m : ℤ))

/-- A finite extension of projective de Rham subquotients, all in degrees
between zero and `q`. -/
def BoundedProjectiveConnection (q : ℕ) {V : Type} [AddCommGroup V] [Module K V]
    (D : Connection K V) : Prop :=
  IteratedExtension (ProjectiveDegreeAtMost q) D

theorem projectiveDegreeAtMost_subquotientClosed (q : ℕ) :
    SubquotientClosed (ProjectiveDegreeAtMost q) := by
  intro V W _ _ _ _ D E hD hE
  obtain ⟨m,hm,X,p,hs,n,i,hi,hp,hd,h⟩ := hD
  exact ⟨m,hm,X,p,hs,n,i,hi,hp,hd,hE.trans h⟩

/-- The bounded projective construction is closed under horizontal
submodules, quotients, and finite extensions. -/
theorem boundedProjectiveConnection_serreClosed (q : ℕ) :
    SerreClosed (BoundedProjectiveConnection q) :=
  IteratedExtension.serreClosed (projectiveDegreeAtMost_subquotientClosed q)

theorem ProjectiveDegreeAtMost.geometric {q : ℕ} {V : Type}
    [AddCommGroup V] [Module K V] {D : Connection K V}
    (h : ProjectiveDegreeAtMost q D) : GeometricConnection D := by
  obtain ⟨m,_,X,p,hs,n,i,hi,hp,_,hD⟩ := h
  have : IsProper p := by rw [← hp]; infer_instance
  exact .single D ⟨X,p,hs,inferInstance,m,hD⟩

/-- The middle-dimension bound includes the earlier projective-degree
interface as a direct consequence. -/
theorem ProjectiveDegreeAtMost.projective {q : ℕ} {V : Type}
    [AddCommGroup V] [Module K V] {D : Connection K V}
    (h : ProjectiveDegreeAtMost q D) :
    ∃ m : ℕ, m ≤ q ∧ ProjectiveDegree m D := by
  obtain ⟨m,hm,X,p,hs,n,i,hi,hp,_,hD⟩ := h
  exact ⟨m,hm,X,p,hs,n,i,hi,hp,hD⟩

/-- The scalar constituent has degree and dimension zero on the spectrum
of the original parameter field. It therefore belongs to every
nonnegative middle-degree bound. -/
theorem scalar_projective_middle_bound (q : ℕ) :
    ProjectiveDegreeAtMost q (TorusResidue.scalarConnection («K» := K)) := by
  obtain ⟨hs,n,i,hi,hover⟩ := finite_field_projective K
  have hid : fieldStructureMap K = 𝟙 (Spec (.of K)) := by
    change Spec.map (𝟙 (CommRingCat.of K)) = _
    exact Spec.map_id _
  have hdim : SmoothOfRelativeDimension 0 (fieldStructureMap K) := by
    rw [hid]
    infer_instance
  exact ⟨0,Nat.zero_le _,_,fieldStructureMap K,hs,n,i,hi,hover,hdim,
    finite_field_subquotient K (TorusResidue.scalarConnection («K» := K))
      Differential.deriv (fun _ => rfl)⟩

/-- Forgetting the degree bound recovers the existing geometric-origin
predicate, using the same smooth proper objects and horizontal maps. -/
theorem BoundedProjectiveConnection.geometric {q : ℕ} {V : Type}
    [AddCommGroup V] [Module K V] {D : Connection K V}
    (h : BoundedProjectiveConnection q D) : GeometricConnection D := by
  apply h.property serreClosed_geometricConnection
  intro W _ _ E hE
  exact hE.geometric

/-- For a finite-dimensional connection it is enough to bound every
simple constituent. No semisimplicity of the connection is required. -/
theorem boundedProjectiveConnection_of_simple_constituents (q : ℕ)
    {V : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (D : Connection K V)
    (h : ∀ {W : Type} [AddCommGroup W] [Module K W] (E : Connection K W),
      E.Simple → E.IsSubquotientOf D → ProjectiveDegreeAtMost q E) :
    BoundedProjectiveConnection q D :=
  D.iteratedExtension_of_simple_subquotients (ProjectiveDegreeAtMost q) h

/-- The bounded finite-extension condition is equivalent to the bound
on all actual simple constituents. The reverse implication is the
finite-dimensional induction proved in `FiniteConnectionFiltration`. -/
theorem boundedProjectiveConnection_iff_simple_constituents (q : ℕ)
    {V : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (D : Connection K V) :
    BoundedProjectiveConnection q D ↔
      ∀ {W : Type} [AddCommGroup W] [Module K W] (E : Connection K W),
        E.Simple → E.IsSubquotientOf D → ProjectiveDegreeAtMost q E := by
  constructor
  · intro h W _ _ E hE hED
    exact hE.of_iteratedExtension (projectiveDegreeAtMost_subquotientClosed q) h hED
  · exact boundedProjectiveConnection_of_simple_constituents q D

/-- A simple connection in the bounded extension class has one actual
projective realization within that bound. -/
theorem Connection.Simple.projectiveDegreeAtMost_iff {q : ℕ} {V : Type}
    [AddCommGroup V] [Module K V] {D : Connection K V} (hD : D.Simple) :
    BoundedProjectiveConnection q D ↔ ProjectiveDegreeAtMost q D := by
  constructor
  · intro h
    exact hD.of_iteratedExtension (projectiveDegreeAtMost_subquotientClosed q) h (.refl D)
  · intro h
    exact .single D h

end
end BinomialPowerSums.PeriodSubquotient
