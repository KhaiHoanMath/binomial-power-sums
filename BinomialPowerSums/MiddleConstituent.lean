import BinomialPowerSums.DixonCechPeriod
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.Prime.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import BinomialPowerSums.RelativeFaceProjectiveAmbient
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import BinomialPowerSums.MinimalOperatorQuotient
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Algebra.Algebra.Equiv
import Mathlib.Tactic.Abel
import BinomialPowerSums.RelativeGeometricFiltration
import Mathlib.LinearAlgebra.Basis.VectorSpace
import BinomialPowerSums.GeometricExtensions
import BinomialPowerSums.ProjectivePolynomialSpace

/-! # Simple constituents and the least degree of a smooth realization

The reduction in Proposition 11.3 uses two local facts. A full system of
solutions on a differential module allows horizontal functionals on its
submodules to extend. A long unipotent block remains long under positive
powers of monodromy. Together they show that the bound on the lengths of
monodromy blocks in lower cohomology excludes the proposed constituent.

The final theorem `Connection.Simple.middle_degree_of_residues` is
conditional on the geometric residue data, the local monodromy bound,
and the seed's simplicity and local block. It uses the actual Katz–Oda
connections on de Rham cohomology and projective space over ℚ(z).
-/

/-! ## The top of a unipotent block under ramification

For a field automorphism `σ`, a scalar `x` killed by `(σ−1)^(q+1)`
satisfies `(σ^m−1)^q x = m^q (σ−1)^q x`. Thus passing to any positive
power of monodromy preserves the obstruction in characteristic zero.
-/

namespace BinomialPowerSums.PeriodSubquotient
open Function

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- The difference operator induced by the automorphism of a solution field. -/
def variation (σ : L ≃ₐ[K] L) (x : L) : L := σ x - x

@[simp] theorem variation_zero (σ : L ≃ₐ[K] L) : variation σ 0 = 0 := by
  rw [variation, map_zero, sub_zero]

private theorem variation_commute (σ : L ≃ₐ[K] L) (m : ℕ) :
    Function.Commute (variation σ) (variation (σ ^ m)) := by
  intro x
  unfold variation
  rw [map_sub, map_sub, ← AlgEquiv.mul_apply, ← AlgEquiv.mul_apply, ← pow_succ', ← pow_succ]
  abel

private theorem variation_power_of_fixed {σ : L ≃ₐ[K] L} {x : L}
    (hx : variation σ x = 0) (m : ℕ) : variation (σ ^ m) x = 0 := by
  rw [variation, AlgEquiv.coe_pow, iterate_fixed (sub_eq_zero.mp hx), sub_self]

private theorem variation_power_of_square_zero {σ : L ≃ₐ[K] L} {x : L}
    (hx : variation σ (variation σ x) = 0) (m : ℕ) :
    variation (σ ^ m) x = (m : L) * variation σ x := by
  induction m with
  | zero => simp [variation]
  | succ m ih =>
    have hf : (σ ^ m) (variation σ x) = variation σ x :=
      sub_eq_zero.mp (variation_power_of_fixed hx m)
    rw [variation, map_sub] at hf
    rw [variation, pow_succ, AlgEquiv.mul_apply, ← sub_add_sub_cancel _ ((σ ^ m) x) x, hf]
    change variation σ x + variation (σ ^ m) x = _
    rw [ih, Nat.cast_succ, add_mul, one_mul, add_comm]

/-- If `x` is in the unipotent part of length at most `q+1`, then
ramification of index `m` scales its top difference by exactly `m^q`. -/
theorem variation_power_top {σ : L ≃ₐ[K] L} {x : L} {q : ℕ}
    (hx : (variation σ)^[q+1] x = 0) (m : ℕ) :
    (variation (σ ^ m))^[q] x = (m : L) ^ q * (variation σ)^[q] x := by
  induction q generalizing x with
  | zero => simp
  | succ q ih =>
    rw [iterate_succ_apply'] at hx
    have hm : (variation σ)^[q+1] (variation (σ ^ m) x) = 0 := by
      rw [(variation_commute σ m).iterate_left (q+1) x]
      exact variation_power_of_fixed hx m
    rw [iterate_succ_apply, ih hm, (variation_commute σ m).iterate_left q x]
    rw [iterate_succ_apply'] at hx ⊢
    rw [variation_power_of_square_zero hx m, pow_succ, mul_assoc]

/-- A nonzero top difference remains nonzero after every finite ramification
of positive index. -/
theorem variation_power_top_ne_zero [CharZero L] {σ : L ≃ₐ[K] L} {x : L} {q m : ℕ}
    (hx : (variation σ)^[q+1] x = 0) (hne : (variation σ)^[q] x ≠ 0) (hm : 0 < m) :
    (variation (σ ^ m))^[q] x ≠ 0 := by
  rw [variation_power_top hx m]
  exact mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr hm.ne')) hne

end BinomialPowerSums.PeriodSubquotient

/-! ## Restricting a full system of solutions

Let `K ⊆ L` be differential fields. If the horizontal functionals on a
differential module `V` span its `L`-valued dual over `L`, every horizontal
functional on a differential submodule `S` extends horizontally to `V`.
Indeed the restrictions span the dual of `S`. The coefficients of a
horizontal functional in an independent subfamily are constants.

This gives the exactness needed to pass local monodromy bounds from
cohomology to its horizontal subquotients. The existence of a full
solution field and the bounds on cohomology are separate hypotheses.
-/

namespace BinomialPowerSums.PeriodSubquotient.Connection
open scoped Differential
noncomputable section

variable {K L V : Type*} [Field K] [Differential K] [Field L] [Differential L]
  [Algebra K L] [AddCommGroup V] [Module K V]

/-- A scalar-valued solution in the differential field `L`. -/
def IsSolution (D : Connection K V) (f : V →ₗ[K] L) : Prop :=
  ∀ x, (f x)′ = f (D.deriv x)

/-- A full system of solutions over `L` spans the scalar-valued dual. -/
def FullSolutions (D : Connection K V) (L : Type*) [Field L] [Differential L] [Algebra K L] :
    Prop :=
  ∀ f : V →ₗ[K] L, f ∈ Submodule.span L {g | D.IsSolution g}

variable {D : Connection K V} {S : Submodule K V}

private theorem derivative_sum {ι : Type*} (s : Finset ι) (a : ι → L)
    (u : ι → V →ₗ[K] L) (hu : ∀ i, D.IsSolution (u i)) (x : V) :
    ((∑ i ∈ s, a i • u i) x)′ =
      (∑ i ∈ s, a i • u i) (D.deriv x) + (∑ i ∈ s, (a i)′ • u i) x := by
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, map_sum,
    Derivation.leibniz, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [hu i x, mul_comm (u i x)]

/-- In an independent family of solutions, a combination that is itself
a solution can use only constant coefficients. -/
theorem constants_of_solution_sum {ι : Type*} (s : Finset ι) (a : ι → L)
    (u : ι → V →ₗ[K] L) (hu : ∀ i, D.IsSolution (u i)) (hli : LinearIndependent L u)
    (h : D.IsSolution (∑ i ∈ s, a i • u i)) : ∀ i ∈ s, (a i)′ = 0 := by
  apply linearIndependent_iff'.mp hli s (fun i => (a i)′)
  ext x
  exact add_left_cancel ((derivative_sum s a u hu x).symm.trans
    ((h x).trans (add_zero _).symm))

private theorem extend_in_span (hS : D.Stable S) {ι : Type*}
    (u : ι → V →ₗ[K] L) (hu : ∀ i, D.IsSolution (u i))
    (hli : LinearIndependent L (fun i => (u i).comp S.subtype))
    {f : S →ₗ[K] L} (hf : (D.restrict S hS).IsSolution f)
    (hspan : f ∈ Submodule.span L (Set.range fun i => (u i).comp S.subtype)) :
    ∃ g : V →ₗ[K] L, D.IsSolution g ∧ g.comp S.subtype = f ∧
      g ∈ Submodule.span L (Set.range u) := by
  let v := fun i => (u i).comp S.subtype
  obtain ⟨a, ha⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hspan
  change ∑ i ∈ a.support, a i • v i = f at ha
  have hv : ∀ i, (D.restrict S hS).IsSolution (v i) := fun i x => hu i x.val
  have hc := constants_of_solution_sum a.support a v hv hli (ha.symm ▸ hf)
  refine ⟨∑ i ∈ a.support, a i • u i, ?_, ?_, ?_⟩
  · intro x
    rw [derivative_sum a.support a u hu x, Finset.sum_eq_zero
      (f := fun i => (a i)′ • u i) (fun i hi => by rw [hc i hi, zero_smul])]
    simp
  · ext x
    rw [← ha]
    simp only [LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply]
    rfl
  · exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))

/-- Any horizontal functional on a stable subspace extends horizontally
to the whole module when there is a full system of solutions. -/
theorem FullSolutions.extend (hD : D.FullSolutions L) (hS : D.Stable S)
    {f : S →ₗ[K] L} (hf : (D.restrict S hS).IsSolution f) :
    ∃ g : V →ₗ[K] L, D.IsSolution g ∧ g.comp S.subtype = f := by
  let v := fun g : {g : V →ₗ[K] L // D.IsSolution g} => g.val.comp S.subtype
  have hspan : f ∈ Submodule.span L (Set.range v) := by
    obtain ⟨g, hg⟩ := f.exists_extend
    rw [← hg]
    clear hg
    have hm := hD g
    induction hm using Submodule.span_induction with
    | mem p hp => exact Submodule.subset_span ⟨⟨p, hp⟩, rfl⟩
    | zero => rw [LinearMap.zero_comp]; exact Submodule.zero_mem _
    | add p q _ _ hp hq => rw [LinearMap.add_comp]; exact Submodule.add_mem _ hp hq
    | smul a p _ hp => rw [LinearMap.smul_comp]; exact Submodule.smul_mem _ _ hp
  obtain ⟨ι, b, _, hsp, hli⟩ := exists_linearIndependent' L v
  rw [← hsp] at hspan
  let u : ι → V →ₗ[K] L := fun i => (b i).val
  have hu : ∀ i, D.IsSolution (u i) := fun i => (b i).property
  obtain ⟨g, hg, he, _⟩ := extend_in_span hS u hu hli hf hspan
  exact ⟨g, hg, he⟩

end
end BinomialPowerSums.PeriodSubquotient.Connection

/-! ## Comparing lengths of local monodromy blocks

We work with scalar-valued solutions in a common differential field.
A bound for the ambient module is imposed only after a finite ramification.
By lifting solutions from stable subspaces, the same bound holds for
their horizontal quotients. A unipotent block of larger length in a
constituent contradicts this bound, even if the ramification index is
unknown.
-/

namespace BinomialPowerSums.PeriodSubquotient.Connection
open scoped Differential
open Function

variable {K L V W : Type*} [Field K] [Differential K] [Field L] [Differential L]
  [Algebra K L] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

/-- After raising monodromy to some positive power, the indicated power
of the resulting difference kills every solution. -/
def MonodromyBound (D : Connection K V) (σ : L ≃ₐ[K] L) (b : ℕ) : Prop :=
  ∃ m : ℕ, 0 < m ∧ ∀ f : V →ₗ[K] L, D.IsSolution f →
    ∀ x, (variation (σ ^ m))^[b] (f x) = 0

/-- A solution exhibiting a unipotent block of length at least `q+1`.
Only one scalar value of the solution is needed. -/
def HasLongBlock (D : Connection K V) (σ : L ≃ₐ[K] L) (q : ℕ) : Prop :=
  ∃ f : V →ₗ[K] L, D.IsSolution f ∧
    ∃ x, (variation σ)^[q+1] (f x) = 0 ∧ (variation σ)^[q] (f x) ≠ 0

/-- Some scalar value of some solution changes under one turn. -/
def HasNontrivialMonodromy (D : Connection K V) (σ : L ≃ₐ[K] L) : Prop :=
  ∃ f : V →ₗ[K] L, D.IsSolution f ∧ ∃ x, σ (f x) ≠ f x

variable {D : Connection K V} {E : Connection K W} {σ : L ≃ₐ[K] L} {b q : ℕ}

theorem HasLongBlock.nontrivial (h : D.HasLongBlock σ q) (hq : 0 < q) :
    D.HasNontrivialMonodromy σ := by
  obtain ⟨f, hf, x, _, hx⟩ := h
  refine ⟨f, hf, x, fun he => hx ?_⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
  rw [iterate_succ_apply, show variation σ (f x) = 0 from sub_eq_zero.mpr he]
  exact iterate_fixed (variation_zero σ) n

theorem MonodromyBound.mono (h : D.MonodromyBound σ b) (hb : b ≤ q) :
    D.MonodromyBound σ q := by
  obtain ⟨m, hm, h⟩ := h
  refine ⟨m, hm, fun f hf x => ?_⟩
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hb
  rw [hk, add_comm b k, iterate_add_apply, h f hf x, iterate_fixed (variation_zero _)]

/-- A block of length at least `q+1` precludes a bound `b ≤ q` after
any positive power of monodromy. -/
theorem HasLongBlock.not_bound [CharZero L] (h : D.HasLongBlock σ q) (hb : b ≤ q) :
    ¬ D.MonodromyBound σ b := by
  intro hD
  obtain ⟨m, hm, hu⟩ := hD.mono hb
  obtain ⟨f, hf, x, hx, hne⟩ := h
  exact variation_power_top_ne_zero hx hne hm (hu f hf x)

/-- Pull back a solution along a horizontal map. -/
theorem IsSolution.comp {g : W →ₗ[K] L} (hg : E.IsSolution g) {π : V →ₗ[K] W}
    (hπ : D.Horizontal E π) : D.IsSolution (g.comp π) := by
  intro x
  rw [LinearMap.comp_apply, hg, LinearMap.comp_apply, hπ]

theorem MonodromyBound.quotient (h : D.MonodromyBound σ b) (π : V →ₗ[K] W)
    (hπ : D.Horizontal E π) (hs : Surjective π) : E.MonodromyBound σ b := by
  obtain ⟨m, hm, h⟩ := h
  refine ⟨m, hm, fun g hg y => ?_⟩
  obtain ⟨x, rfl⟩ := hs y
  exact h _ (hg.comp hπ) x

theorem MonodromyBound.restrict (h : D.MonodromyBound σ b) (hD : D.FullSolutions L)
    {S : Submodule K V} (hS : D.Stable S) : (D.restrict S hS).MonodromyBound σ b := by
  obtain ⟨m, hm, h⟩ := h
  refine ⟨m, hm, fun f hf x => ?_⟩
  obtain ⟨g, hg, rfl⟩ := hD.extend hS hf
  exact h g hg x.val

/-- The top torus cohomology in the residue argument is a trivial line,
described by a single horizontal spanning vector. -/
def IsTrivialLine (D : Connection K V) : Prop :=
  ∃ e : V, e ≠ 0 ∧ D.deriv e = 0 ∧ ∀ x, ∃ a : K, a • e = x

/-- A quotient of a submodule of a trivial line has trivial monodromy.
Here it suffices that the turn fixes differential constants. -/
theorem IsTrivialLine.not_nontrivial_quotient (hD : D.IsTrivialLine)
    (hfix : ∀ c : L, c′ = 0 → σ c = c)
    {S : Submodule K V} (hS : D.Stable S) (π : S →ₗ[K] W)
    (hπ : (D.restrict S hS).Horizontal E π) (hs : Surjective π) :
    ¬ E.HasNontrivialMonodromy σ := by
  rintro ⟨g, hg, x, hx⟩
  obtain ⟨s, rfl⟩ := hs x
  obtain ⟨e, _, he, he'⟩ := hD
  obtain ⟨a, ha⟩ := he' s.val
  by_cases ha0 : a = 0
  · have hs0 : s = 0 := Subtype.ext (ha.symm.trans (by rw [ha0, zero_smul]; rfl))
    exact hx (by simp [hs0])
  have hem : e ∈ S := by
    have h := S.smul_mem a⁻¹ s.property
    rwa [← ha, inv_smul_smul₀ ha0] at h
  let t : S := ⟨e, hem⟩
  have ht : (D.restrict S hS).deriv t = 0 := Subtype.ext he
  have hfix' : σ (g (π t)) = g (π t) := hfix _ (by
    rw [hg, ← hπ, ht, map_zero, map_zero])
  have hst : s = a • t := Subtype.ext ha.symm
  apply hx
  rw [hst, map_smul, map_smul, map_smul, hfix']

end BinomialPowerSums.PeriodSubquotient.Connection

/-! ## Simple constituents of geometric connections

For a horizontal exact segment `A → B → C`, a simple subquotient of `B`
is a subquotient of one of the two end terms. No injectivity on the left
or surjectivity on the right is needed. As a first application, a simple
geometric connection already occurs in a single smooth proper Gauss–Manin
module. The degree of this realization is not prescribed.
-/

namespace BinomialPowerSums.PeriodSubquotient
open AlgebraicGeometry CategoryTheory ParameterCotangent RelativePeriodAlgebra
noncomputable section

universe u v

section Simple
variable {K : Type u} [Field K] [Differential K]
  {A B C X : Type v} [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
  [AddCommGroup C] [Module K C] [AddCommGroup X] [Module K X]

/-- A nonzero differential module with no nontrivial differential submodule. -/
def Connection.Simple (G : Connection K X) : Prop :=
  Nontrivial X ∧ ∀ S : Submodule K X, G.Stable S → S = ⊥ ∨ S = ⊤

/-- A connection of rank one is simple over its differential field. -/
theorem Connection.simple_of_finrank_one (G : Connection K X)
    (hr : Module.finrank K X = 1) : G.Simple := by
  obtain ⟨x, hx, _⟩ := finrank_eq_one_iff'.mp hr
  refine ⟨nontrivial_iff.mpr ⟨x, 0, hx⟩, fun S _ => ?_⟩
  by_cases h : S = ⊥
  · exact Or.inl h
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  right
  apply top_unique
  intro y _
  obtain ⟨c, rfl⟩ := (finrank_eq_one_iff_of_nonzero' v hv0).mp hr y
  exact S.smul_mem c hv

namespace Connection.Simple
variable {D : Connection K A} {E : Connection K B} {F : Connection K C} {G : Connection K X}

/-- In an exact segment, a simple constituent of the middle occurs on
the left or on the right. This applies even to a long exact sequence. -/
theorem of_exact (hG : G.Simple) (h : G.IsSubquotientOf E)
    (i : A →ₗ[K] B) (q : B →ₗ[K] C)
    (hi : D.Horizontal E i) (hq : E.Horizontal F q)
    (hex : LinearMap.range i = LinearMap.ker q) :
    G.IsSubquotientOf D ∨ G.IsSubquotientOf F := by
  obtain ⟨S,hS,hD,hF⟩ := h.induced i q hi hq hex
  rcases hG.2 S hS with hbot | htop
  · right
    apply Connection.IsSubquotientOf.trans _ hF
    exact Connection.IsSubquotientOf.of_factor S.mkQ LinearMap.id
      (G.horizontal_quotient S hS) (fun _ => rfl)
      (by rw [Submodule.ker_mkQ, hbot]; exact bot_le) Function.surjective_id
  · left
    apply Connection.IsSubquotientOf.trans _ hD
    apply Connection.IsSubquotientOf.of_surjective S.subtype (G.horizontal_restrict S hS)
    exact fun x => ⟨⟨x, htop.symm ▸ Submodule.mem_top⟩, rfl⟩

/-- A simple constituent of a finite extension belongs to one of the
original terms up to taking a single horizontal subquotient. -/
theorem of_iteratedExtension (hG : G.Simple) {P : DifferentialProperty.{u,v} K}
    (hP : SubquotientClosed P) (hE : IteratedExtension P E)
    (h : G.IsSubquotientOf E) : P G := by
  induction hE with
  | zero M hz =>
    obtain ⟨S, _, f, _, hf⟩ := h
    obtain ⟨x, y, hxy⟩ := hG.1.exists_pair_ne
    obtain ⟨a, rfl⟩ := hf x
    obtain ⟨b, rfl⟩ := hf y
    exact (hxy (congrArg f (Subtype.ext (hz.elim _ _)))).elim
  | single M hM => exact hP hM h
  | step U V W i q hi hq _ _ hex _ _ ih₁ ih₂ =>
    exact (hG.of_exact h i q hi hq hex).elim ih₁ ih₂

end Connection.Simple
end Simple

section Residue

variable {K : Type u} [Field K] [Differential K]
  {A B C X P : Type v} [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
  [AddCommGroup C] [Module K C] [AddCommGroup X] [Module K X]
  [AddCommGroup P] [Module K P]
  {D : Connection K A} {E : Connection K B} {F : Connection K C}
  {G : Connection K X} {Y : Connection K P}

variable {L : Type*} [Field L] [Differential L] [Algebra K L]
  {σ : L ≃ₐ[K] L} {j q : ℕ}

/-- Monodromy bounds pass to horizontal subquotients. -/
theorem Connection.MonodromyBound.subquotient (h : D.MonodromyBound σ j)
    (hD : D.FullSolutions L) (hE : E.IsSubquotientOf D) : E.MonodromyBound σ j := by
  obtain ⟨S, hS, π, hπ, hs⟩ := hE
  exact (h.restrict hD hS).quotient π hπ hs

/-- A local block of length at least `q+1` rules out every realization
inside an ambient module with block lengths at most `j ≤ q`. -/
theorem Connection.HasLongBlock.excludes [CharZero L] (h : G.HasLongBlock σ q)
    (hD : D.FullSolutions L) (hb : D.MonodromyBound σ j) (hj : j ≤ q) :
    ¬ G.IsSubquotientOf D :=
  fun hG => h.not_bound hj (hb.subquotient hD hG)

/-- The torus term in the residue sequence contributes no simple
constituent with nontrivial monodromy. -/
theorem Connection.Simple.of_residue (hG : G.Simple) (h : G.IsSubquotientOf E)
    (i : A →ₗ[K] B) (r : B →ₗ[K] C) (hi : D.Horizontal E i) (hr : E.Horizontal F r)
    (hex : LinearMap.range i = LinearMap.ker r)
    (ht : D.IsTrivialLine) (hfix : ∀ c : L, Differential.deriv c = 0 → σ c = c)
    (hσ : G.HasNontrivialMonodromy σ) : G.IsSubquotientOf F := by
  apply (hG.of_exact h i r hi hr hex).resolve_left
  rintro ⟨S, hS, π, hπ, hs⟩
  exact ht.not_nontrivial_quotient hfix hS π hπ hs hσ

/-- A finite sequence of horizontal exact segments at degree `q`, with
successive residue terms in the prescribed class `H (q−1)`. At degree
zero the chain consists only of its initial term. -/
inductive ResidueTower (H : ℕ → DifferentialProperty.{u,v} K)
    (q : ℕ) (Y : Connection K P) :
    ∀ {V : Type v} [AddCommGroup V] [Module K V], Connection K V → Prop where
  | initial : ResidueTower H q Y Y
  | step {U V W : Type v} [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
      [AddCommGroup W] [Module K W] (M : Connection K U) (N : Connection K V)
      (R : Connection K W) (i : U →ₗ[K] V) (r : V →ₗ[K] W)
      (hi : M.Horizontal N i) (hr : N.Horizontal R r)
      (hex : LinearMap.range i = LinearMap.ker r) (hq : 0 < q)
      (residue : H (q-1) R) (prev : ResidueTower H q Y M) : ResidueTower H q Y N

/-- A simple constituent which cannot occur at smaller degrees must
already occur before deleting the boundary divisors. -/
theorem ResidueTower.lift_constituent {H : ℕ → DifferentialProperty.{u,v} K}
    (tower : ResidueTower H q Y F) (hG : G.Simple) (h : G.IsSubquotientOf F)
    (exclude : ∀ j < q, ∀ {V : Type v} [AddCommGroup V] [Module K V]
      (R : Connection K V), H j R → ¬ G.IsSubquotientOf R) : G.IsSubquotientOf Y := by
  induction tower with
  | initial => exact h
  | step M N R i r hi hr hex hq hR _ ih =>
    exact ih ((hG.of_exact h i r hi hr hex).resolve_right
      (exclude _ (Nat.sub_lt hq (by decide)) R hR))

end Residue

section Geometric
local notation "K" => RatFunc ℚ
attribute [local instance] rationalParameter HasDerivedCategory.standard
variable {M : Type} [AddCommGroup M] [Module K M] {D : Connection K M}

/-- Simplicity collapses a geometric filtration to a single smooth proper
de Rham cohomology group, with the actual Katz–Oda connection. -/
theorem Connection.Simple.gaussManinSubquotient (hD : D.Simple)
    (hg : GeometricConnection D) : GaussManinSubquotient D := by
  refine hD.of_iteratedExtension (P := GaussManinSubquotient) ?_ hg (.refl D)
  intro U V _ _ _ _ A B hA hB
  obtain ⟨X, p, hs, hp, q, hq⟩ := hA
  exact ⟨X, p, hs, hp, q, hB.trans hq⟩

open ProjectivePolynomialChart

/-- Horizontal subquotients of degree-`j` de Rham cohomology of smooth
separated schemes of finite type over the rational function field. -/
def SmoothDegree (j : ℕ) {M : Type} [AddCommGroup M] [Module K M]
    (D : Connection K M) : Prop :=
  ∃ (X : Scheme.{0}) (p : X ⟶ Spec (.of K)) (hs : Smooth p), IsSeparated p ∧
    QuasiCompact p ∧ D.IsSubquotientOf (@gaussManinConnection X p hs j)

/-- The projective version, with a closed immersion in a finite-dimensional
projective space over the parameter field. -/
def ProjectiveDegree (j : ℕ) (D : Connection K M) : Prop :=
  ∃ (X : Scheme.{0}) (p : X ⟶ Spec (.of K)) (hs : Smooth p)
    (n : ℕ) (ι : X ⟶ projectiveSpace (Option (Fin n)) K),
    IsClosedImmersion ι ∧ ι ≫ structureMap (Option (Fin n)) K = p ∧
    D.IsSubquotientOf (@gaussManinConnection X p hs j)

theorem ProjectiveDegree.smooth {q : ℕ} (h : ProjectiveDegree q D) : SmoothDegree q D := by
  obtain ⟨X, p, hs, n, ι, hι, hp, h⟩ := h
  have : IsProper p := by rw [← hp]; infer_instance
  exact ⟨X, p, hs, inferInstance, inferInstance, h⟩

variable {L : Type*} [Field L] [Differential L] [Algebra K L]
  {σ : L ≃ₐ[K] L} {q : ℕ}

/-- The input needed from local monodromy theory below degree `q`.
Every cohomology group may use its own exponent of ramification. -/
def OpenMonodromyBelow (σ : L ≃ₐ[K] L) (q : ℕ) : Prop :=
  ∀ j : ℕ, j < q → ∀ (X : Scheme.{0}) (p : X ⟶ Spec (.of K)) [Smooth p]
    [IsSeparated p] [QuasiCompact p],
    (gaussManinConnection p j).FullSolutions L ∧
      (gaussManinConnection p j).MonodromyBound σ (j+1)

/-- The long block alone, given the local monodromy bound for smooth
varieties, excludes every smaller cohomological degree. -/
theorem Connection.HasLongBlock.minimal_degree [CharZero L]
    (h : D.HasLongBlock σ q) (hb : OpenMonodromyBelow σ q)
    (j : ℕ) (hj : j < q) : ¬ SmoothDegree j D := by
  rintro ⟨X, p, hs, hsep, hqc, hD⟩
  obtain ⟨hfull, hbound⟩ := hb j hj X p
  exact h.excludes hfull hbound hj hD

/-- Objects admitting a smooth realization in some degree below `q`. -/
def BelowDegree (q : ℕ) {M : Type} [AddCommGroup M] [Module K M] (D : Connection K M) : Prop :=
  ∃ j < q, SmoothDegree j D

/-- For a simple module, even allowing arbitrary finite extensions and
horizontal subquotients of lower-degree cohomologies does not remove the
local obstruction. -/
theorem Connection.Simple.no_lower_filtration [CharZero L]
    (hD : D.Simple) (h : D.HasLongBlock σ q) (hb : OpenMonodromyBelow σ q) :
    ¬ IteratedExtension (BelowDegree q) D := by
  intro hfil
  have closed : SubquotientClosed (BelowDegree q) := by
    intro U V _ _ _ _ A B hA hB
    obtain ⟨j, hj, X, p, hs, hsep, hqc, hq⟩ := hA
    exact ⟨j, hj, X, p, hs, hsep, hqc, hB.trans hq⟩
  obtain ⟨j, hj, hreal⟩ := hD.of_iteratedExtension closed hfil (.refl D)
  exact h.minimal_degree hb j hj hreal

/-- The constituent argument for Proposition 11.3 with `q = r−2`.
Inputs are simplicity, the local block, the open monodromy bound, a period
subquotient of the complement, the first horizontal residue segment and
a finite chain of boundary residue segments starting at a smooth projective
realization. At degree zero nontriviality requires its own hypothesis.
No nonsingularity, exactness or analytic comparison for a specific
hypersurface is asserted by this lemma. -/
theorem Connection.Simple.middle_degree_of_residues [CharZero L]
    (hD : D.Simple) (block : 0 < q → D.HasLongBlock σ q)
    (hzero : q = 0 → D.HasNontrivialMonodromy σ)
    (hfix : ∀ c : L, Differential.deriv c = 0 → σ c = c)
    (hb : OpenMonodromyBelow σ q)
    {A B C P : Type} [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
    [AddCommGroup C] [Module K C] [AddCommGroup P] [Module K P]
    {T : Connection K A} {U : Connection K B} {V : Connection K C}
    {Y : Connection K P} (hT : T.IsTrivialLine) (hU : D.IsSubquotientOf U)
    (i : A →ₗ[K] B) (r : B →ₗ[K] C) (hi : T.Horizontal U i) (hr : U.Horizontal V r)
    (hex : LinearMap.range i = LinearMap.ker r)
    (tower : ResidueTower SmoothDegree q Y V) (hY : ProjectiveDegree q Y) :
    D.IsSubquotientOf Y ∧ ProjectiveDegree q D ∧ IsLeast {j | SmoothDegree j D} q := by
  have hturn : D.HasNontrivialMonodromy σ :=
    (Nat.eq_zero_or_pos q).elim hzero (fun hq => (block hq).nontrivial hq)
  have hV := hD.of_residue hU i r hi hr hex hT hfix hturn
  have hP : D.IsSubquotientOf Y := by
    apply tower.lift_constituent hD hV
    intro j hj W _ _ R hR hDR
    obtain ⟨X, p, hs, hsep, hqc, hR⟩ := hR
    exact (block (Nat.zero_lt_of_lt hj)).minimal_degree hb j hj ⟨X, p, hs, hsep, hqc, hDR.trans hR⟩
  obtain ⟨X, p, hs, n, ι, hι, hp, hY⟩ := hY
  have hproj : ProjectiveDegree q D := ⟨X, p, hs, n, ι, hι, hp, hP.trans hY⟩
  exact ⟨hP, hproj, hproj.smooth, fun j hj =>
    le_of_not_gt (fun hlt => (block (Nat.zero_lt_of_lt hlt)).minimal_degree hb j hlt hj)⟩

end Geometric
end
end BinomialPowerSums.PeriodSubquotient

namespace BinomialPowerSums.PeriodSubquotient.Connection
open scoped Differential
noncomputable section

variable {K L V : Type*} [Field K] [Differential K] [Field L] [Differential L]
  [Algebra K L] [AddCommGroup V] [Module K V]
  {D : Connection K V} {S : Submodule K V}

/-- On a proper stable subspace there is a nonzero horizontal functional
vanishing identically. This is the separation argument needed to descend
irreducibility from a space of scalar solutions. -/
theorem FullSolutions.vanishing (hD : D.FullSolutions L) (hS : D.Stable S)
    (hprop : S ≠ ⊤) : ∃ g : V →ₗ[K] L, D.IsSolution g ∧ g ≠ 0 ∧ g.comp S.subtype = 0 := by
  by_contra hn
  let v := fun g : {g : V →ₗ[K] L // D.IsSolution g} => g.val.comp S.subtype
  obtain ⟨ι, b, _, hsp, hli⟩ := exists_linearIndependent' L v
  let u : ι → V →ₗ[K] L := fun i => (b i).val
  have hu : ∀ i, D.IsSolution (u i) := fun i => (b i).property
  have hspan : {g : V →ₗ[K] L | D.IsSolution g} ⊆
      (Submodule.span L (Set.range u) : Set (V →ₗ[K] L)) := by
    intro g hg
    change D.IsSolution g at hg
    have hv : (D.restrict S hS).IsSolution (g.comp S.subtype) := fun x => hg x.val
    have hm : g.comp S.subtype ∈ Submodule.span L (Set.range (v ∘ b)) := by
      rw [hsp]
      exact Submodule.subset_span ⟨⟨g,hg⟩, rfl⟩
    obtain ⟨g', hg', he, hm'⟩ := extend_in_span hS u hu hli hv hm
    suffices g - g' = 0 by rwa [sub_eq_zero.mp this]
    by_contra hne
    refine hn ⟨g - g', ?_, hne, ?_⟩
    · intro x
      simp only [LinearMap.sub_apply, map_sub, hg x, hg' x]
    · rw [LinearMap.sub_comp, he, sub_self]
  obtain ⟨x, hx⟩ : ∃ x, x ∉ S := by
    by_contra! hall
    exact hprop (top_unique (fun x _ => hall x))
  obtain ⟨g, hg, hx'⟩ := (0 : S →ₗ[K] L).exists_extend_of_notMem hx 1
  have hm : g ∈ Submodule.span L (Set.range u) := Submodule.span_le.mpr hspan (hD g)
  obtain ⟨a, ha⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hm
  change ∑ i ∈ a.support, a i • u i = g at ha
  have hz : ∑ i ∈ a.support, a i • (v ∘ b) i = 0 := by
    ext y
    have hy := DFunLike.congr_fun hg y
    rw [← ha] at hy
    simp only [LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply] at hy ⊢
    exact hy
  have hzero : g = 0 := by
    rw [← ha]
    exact Finset.sum_eq_zero fun i hi => by
      rw [linearIndependent_iff'.mp hli a.support a hz i hi, zero_smul]
  exact zero_ne_one ((congrArg (fun f : V →ₗ[K] L => f x) hzero.symm).trans hx')

/-- Each nonzero solution generates all solutions by continuation along
the turns in `Γ` and taking linear combinations in `L`. Irreducibility
over the constants implies this weaker span condition. -/
def OrbitSpans (D : Connection K V) (Γ : Set (L ≃ₐ[K] L)) : Prop :=
  ∀ f : V →ₗ[K] L, D.IsSolution f → f ≠ 0 → ∀ g : V →ₗ[K] L, D.IsSolution g →
    g ∈ Submodule.span L {h | ∃ σ ∈ Γ, h = σ.toLinearMap.comp f}

/-- An irreducibility test using analytic continuation on scalar solutions.
The argument only needs the orbit span condition, so the continuation
operators need not be supplied with an explicit group presentation. -/
theorem FullSolutions.simple_of_orbit [Nontrivial V] (hD : D.FullSolutions L)
    {Γ : Set (L ≃ₐ[K] L)} (hΓ : D.OrbitSpans Γ) : D.Simple := by
  refine ⟨inferInstance, fun S hS => ?_⟩
  by_cases ht : S = ⊤
  · exact Or.inr ht
  left
  obtain ⟨f, hf, hne, hz⟩ := hD.vanishing hS ht
  by_contra hb
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hb
  have hfx : f x = 0 := DFunLike.congr_fun hz ⟨x, hx⟩
  let T := LinearMap.ker (LinearMap.applyₗ' (R := K) (M₂ := L) L x)
  have hT : Submodule.span L {h | ∃ σ ∈ Γ, h = σ.toLinearMap.comp f} ≤ T := by
    apply Submodule.span_le.mpr
    rintro _ ⟨σ, _, rfl⟩
    change σ (f x) = 0
    rw [hfx, map_zero]
  obtain ⟨g, _, hg⟩ := (0 : (⊥ : Submodule K V) →ₗ[K] L).exists_extend_of_notMem
    (show x ∉ (⊥ : Submodule K V) from hx0) 1
  have hgt : g ∈ T := by
    apply hT
    exact Submodule.span_le.mpr (fun a ha => hΓ f hf hne a ha) (hD g)
  exact zero_ne_one ((show g x = 0 from hgt).symm.trans hg)

end
end BinomialPowerSums.PeriodSubquotient.Connection

/-! ## Frobenius solutions of scalar operators

A solution polynomial in a normalized logarithm of exact degree `q`
exhibits a unipotent block of length at least `q+1`. The calculation
takes place in the solution field. Coefficients need only be single
valued, and can have arbitrary dependence on the parameter.
-/

namespace BinomialPowerSums.PeriodSubquotient
open Function Finset
section Frobenius
variable {K L : Type*} [Field K] [Field L] [Algebra K L] {σ : L ≃ₐ[K] L} {t : L}

private theorem variation_mul_log (ht : σ t = t + 1) (x : L) (n : ℕ) :
    (variation σ)^[n+1] (t * x) =
      t * (variation σ)^[n+1] x + (n+1 : L) * σ ((variation σ)^[n] x) := by
  induction n with
  | zero =>
    change σ (t * x) - t * x = t * (σ x - x) + ((↑(0 : ℕ) : L) + 1) * σ x
    rw [map_mul, ht, Nat.cast_zero]
    ring
  | succ n ih =>
    rw [iterate_succ_apply' _ (n+1) (t*x), ih, iterate_succ_apply' _ (n+1) x,
      iterate_succ_apply' _ n x]
    simp only [variation, map_mul, map_add, map_sub, ht, map_one, map_natCast, Nat.cast_succ]
    ring

private theorem variation_log_power (ht : σ t = t + 1) (n : ℕ) :
    (variation σ)^[n] (t ^ n) = (n.factorial : L) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', variation_mul_log ht, iterate_succ_apply', ih]
    simp [variation, Nat.factorial_succ]

private theorem variation_fixed_mul {a : L} (ha : σ a = a) (x : L) (n : ℕ) :
    (variation σ)^[n] (a * x) = a * (variation σ)^[n] x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply', ih, iterate_succ_apply']
    simp only [variation, map_mul, ha, mul_sub]

private theorem variation_sum (σ : L ≃ₐ[K] L) (s : Finset ℕ) (f : ℕ → L) (n : ℕ) :
    (variation σ)^[n] (∑ i ∈ s, f i) = ∑ i ∈ s, (variation σ)^[n] (f i) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply', ih]
    simp only [iterate_succ_apply', variation, map_sum, sum_sub_distrib]

/-- The top variation of a polynomial in the normalized logarithm `t`. -/
theorem variation_log_series (ht : σ t = t + 1) (c : ℕ → L) (q : ℕ)
    (hc : ∀ i ≤ q, σ (c i) = c i) :
    (variation σ)^[q] (∑ i ∈ range (q+1), c i * t ^ i) = c q * q.factorial := by
  rw [variation_sum, sum_eq_single q]
  · rw [variation_fixed_mul (hc q le_rfl), variation_log_power ht]
  · intro i hi hne
    have hle := Nat.le_of_lt_succ (mem_range.mp hi)
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt (lt_of_le_of_ne hle hne))
    rw [variation_fixed_mul (hc i hle), hk, add_comm (i+1) k, iterate_add_apply,
      iterate_succ_apply', variation_log_power ht i]
    have hz : variation σ (i.factorial : L) = 0 := by simp [variation]
    rw [hz, iterate_fixed (variation_zero _), mul_zero]
  · simp

end Frobenius
end BinomialPowerSums.PeriodSubquotient

namespace BinomialPowerSums.DifferentialBound
open PeriodSubquotient RelativePeriodAlgebra HarmonicPeriods DifferentialEquation
open scoped Differential
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] rationalParameter
noncomputable section
local notation "K" => RatFunc ℚ
local notation "Op" => ℕ →₀ K

variable {L : Type*} [Field L] [Differential L] [Algebra K L] [DifferentialAlgebra K L]

private def solutionConnection (L : Type*) [Field L] [Differential L] [Algebra K L]
    [DifferentialAlgebra K L] : Connection K L where
  deriv := Differential.deriv.toAddMonoidHom
  leibniz a x := by
    change (a • x)′ = a′ • x + a • x′
    rw [Algebra.smul_def, Derivation.leibniz, deriv_algebraMap]
    simp [Algebra.smul_def, mul_comm, add_comm]

/-- Scalar solutions induce horizontal functionals on `D/DM`, taking
the class of the identity to the given solution. -/
theorem solution_on_scalarOperatorConnection {M : Op} {x : L}
    (hx : Finsupp.linearCombination K (fun i => (Differential.deriv^[i]) x) M = 0) :
    ∃ f, (scalarOperatorConnection M).IsSolution f ∧
      f (Submodule.Quotient.mk (Finsupp.single 0 (1 : K))) = x := by
  let D := solutionConnection L
  let g := classJetMap D x
  have hg : operatorConnection.Horizontal D g := fun P => (classJetMap_deriv D x P).symm
  have hk : (differentialRightProduct M).range ≤ LinearMap.ker g := by
    change (classJetMap operatorConnection M).range ≤ _
    rw [classJetMap_range]
    apply Submodule.span_le.mpr
    rintro _ ⟨n, rfl⟩
    induction n with
    | zero => exact hx
    | succ n ih =>
      change (operatorConnection.deriv^[n+1]) M ∈ LinearMap.ker g
      rw [Function.iterate_succ_apply']
      exact hg.ker_stable _ ih
  refine ⟨(differentialRightProduct M).range.liftQ g hk, ?_, ?_⟩
  · intro y
    obtain ⟨P, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    exact classJetMap_deriv D x P
  · rw [Submodule.liftQ_apply]
    simp [g, classJetMap]

/-- A local scalar solution of exact logarithmic degree `q` supplies the
block required to rule out realizations in degrees less than `q`. -/
theorem scalarOperatorConnection_long_block [CharZero L] {σ : L ≃ₐ[K] L}
    {t : L} (ht : σ t = t + 1) {M : Op} (c : ℕ → L) (q : ℕ)
    (hc : ∀ i ≤ q, σ (c i) = c i) (hne : c q ≠ 0)
    (h : Finsupp.linearCombination K
      (fun i => (Differential.deriv^[i]) (∑ j ∈ Finset.range (q+1), c j * t ^ j)) M = 0) :
    (scalarOperatorConnection M).HasLongBlock σ q := by
  obtain ⟨f, hf, he⟩ := solution_on_scalarOperatorConnection h
  refine ⟨f, hf, Submodule.Quotient.mk (Finsupp.single 0 (1 : K)), ?_, ?_⟩
  · rw [he, Function.iterate_succ_apply', variation_log_series ht c q hc]
    simp [variation, hc q le_rfl]
  · rw [he, variation_log_series ht c q hc]
    exact mul_ne_zero hne (Nat.cast_ne_zero.mpr (Nat.factorial_pos q).ne')

/-- A period comparison for an individual class in the complement gives
the precise horizontal subquotient required by the first residue segment. -/
theorem scalarOperatorConnection_period_subquotient {μ : ℕ} {f : Series}
    (hμ : IsLeast {n | HasRationalOrderAtMost n f} μ) {M : Fin (μ+1) → K}
    (hM : RationalOperatorAnnihilates M f) (hl : M (Fin.last μ) ≠ 0)
    {V : Type} [AddCommGroup V] [Module K V] {D : Connection K V} {v : V}
    (H : HasLaurentJetQuotient D v f) :
    (scalarOperatorConnection (differentialCoefficients M)).IsSubquotientOf D := by
  obtain ⟨π, hπ, hhor, _⟩ := minimalOperator_period_quotient hμ hM hl H
  exact ⟨D.cyclic v, fun _ hx => D.cyclic_stable v hx, π, hhor, hπ⟩

end
end BinomialPowerSums.DifferentialBound

/-! ## The common exponent-two seed

Here the model is finite étale. We give a projective embedding over
the parameter field and use the affine description of degree-zero
de Rham cohomology as the kernel of the universal differential. The
minimal scalar module is a horizontal subquotient of precisely this
kernel, with its lifted derivative.
-/

namespace BinomialPowerSums.CentralBinomialGeometry

open PeriodSubquotient RelativeTopDeRham ProjectivePolynomialChart
open AlgebraicGeometry CategoryTheory DifferentialBound HarmonicPeriods RelativePeriodAlgebra
open scoped PowerSeries LaurentSeries Polynomial RatFunc HahnSeries
attribute [local instance] rationalParameter
attribute [local instance 2000] Ring.toIntAlgebra
noncomputable section

attribute [local instance 2500] algBaseExpansion algBaseCover

set_option backward.isDefEq.respectTransparency false in
/-- The finite étale model of the common exponent-two seed embeds as
a closed subscheme of a projective space over the parameter field. -/
theorem cover_projective :
    ∃ (n : ℕ) (ι : Spec (.of cover) ⟶ ambient (Fin n) Base), IsClosedImmersion ι ∧
      ι ≫ structureMap (Option (Fin n)) Base =
        Spec.map (CommRingCat.ofHom (algebraMap Base cover)) := by
  obtain ⟨n, f, hf⟩ := (Algebra.FiniteType.iff_quotient_mvPolynomial''
    (R := Base) (S := cover)).mp inferInstance
  let e := Spec.map (CommRingCat.ofHom f.toRingHom)
  have he : IsClosedImmersion e := IsClosedImmersion.spec_of_surjective _ hf
  let ι := e ≫ affineInclusion (Fin n) Base
  have hι : ι ≫ structureMap (Option (Fin n)) Base =
      Spec.map (CommRingCat.ofHom (algebraMap Base cover)) := by
    rw [show ι = e ≫ affineInclusion (Fin n) Base from rfl, Category.assoc, affineInclusion_over]
    unfold e
    rw [← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    exact RingHom.ext f.commutes
  have hproper : IsProper (ι ≫ structureMap (Option (Fin n)) Base) := by
    rw [hι]
    exact cover_smooth_proper.2.2
  have hp : IsProper ι := IsProper.of_comp ι (structureMap (Option (Fin n)) Base)
  have himm : IsImmersion ι := by unfold ι; infer_instance
  exact ⟨n, ι, IsClosedImmersion.of_isPreimmersion _ ι.isClosedMap.isClosed_range, hι⟩

/-- A horizontal period map taking a single class to the series gives a
horizontal subquotient realizing the module of its least scalar equation. -/
theorem minimal_module_of_period {f : PowerSeries ℚ} {μ : ℕ}
    (hμ : IsLeast {n | HasRationalOrderAtMost n f} μ)
    {M : Fin (μ+1) → Base} (hM : RationalOperatorAnnihilates M f)
    (hl : M (Fin.last μ) ≠ 0)
    {V : Type} [AddCommGroup V] [Module Base V] {D : Connection Base V}
    (e : V →ₗ[Base] Expansion) (hhor : D.Horizontal expansionConnection e)
    (a : V) (ha : e a = HahnSeries.ofPowerSeries ℤ ℚ f) :
    (scalarOperatorConnection (differentialCoefficients M)).IsSubquotientOf D := by
  have hq : (formalDerivativeConnection f).IsSubquotientOf D := by
    have hcyc := cyclic_map D expansionConnection e hhor a
    rw [ha] at hcyc
    let S := D.cyclic a
    have hr : S.map e = (formalJetMap f).range :=
      hcyc.trans (formalJetMap_range_eq_cyclic f).symm
    let π := (e.comp S.subtype).codRestrict (formalJetMap f).range (fun x => by
      rw [← hr]
      exact ⟨x, x.property, rfl⟩)
    refine ⟨S, fun _ hx => D.cyclic_stable a hx, π,
      fun x => Subtype.ext (hhor x.val), ?_⟩
    intro y
    obtain ⟨x, hx, he⟩ := hr.ge y.property
    exact ⟨⟨x,hx⟩, Subtype.ext he⟩
  apply Connection.IsSubquotientOf.trans _ hq
  let φ := minimalOperatorEquiv hμ hM hl
  exact Connection.IsSubquotientOf.of_factor φ.toLinearMap LinearMap.id
    (minimalOperatorEquiv_horizontal hμ hM hl) (fun _ => rfl)
    (by rw [LinearMap.ker_eq_bot.mpr φ.injective]; exact bot_le) Function.surjective_id

/-- Every representative realized on this finite cover has its minimal
scalar module as a horizontal subquotient of degree-zero de Rham cohomology. -/
theorem Realized.minimal_module {u : ℕ → ℚ} (h : Realized u) {μ : ℕ}
    (hμ : IsLeast {n | HasRationalOrderAtMost n (PowerSeries.mk u)} μ)
    {M : Fin (μ+1) → Base} (hM : RationalOperatorAnnihilates M (PowerSeries.mk u))
    (hl : M (Fin.last μ) ≠ 0) :
    (scalarOperatorConnection (differentialCoefficients M)).IsSubquotientOf deRhamH0Connection := by
  obtain ⟨a, ha, _⟩ := h.deRhamH0
  exact minimal_module_of_period hμ hM hl _ deRhamH0_expansion.2 a ha

/-- The differential order of the central binomial series over ℚ(z)
is exactly one. -/
theorem seed_least_order_one : IsLeast {n | HasRationalOrderAtMost n seed} 1 := by
  constructor
  · let R : Fin 2 → Base := ![-2, 1 - 4 * RatFunc.X]
    refine ⟨R, ⟨0, by change (-2 : Base) ≠ 0; norm_num⟩, ?_⟩
    have h : algebraMap Base Expansion (1 - 4 * RatFunc.X) *
        (PowerSeries.derivative ℚ seed : Expansion) = algebraMap Base Expansion 2 * (seed : Expansion) := by
      simpa only [map_sub, map_one, map_mul, map_ofNat, RatFunc.coe_X,
        HahnSeries.ofPowerSeries_X] using congrArg (HahnSeries.ofPowerSeries ℤ ℚ) seed_differential
    rw [Fin.sum_univ_two]
    change algebraMap Base Expansion (-2) * (seed : Expansion) +
      algebraMap Base Expansion (1 - 4 * RatFunc.X) * (PowerSeries.derivative ℚ seed : Expansion) = 0
    rw [h, map_neg, neg_mul, neg_add_cancel]
  · intro n hn
    by_contra! h
    have hn0 : n = 0 := by omega
    subst n
    obtain ⟨R, ⟨i,hi⟩, hR⟩ := hn
    have hi0 : i = 0 := by apply Fin.ext; omega
    have hi' : R 0 ≠ 0 := hi0 ▸ hi
    rw [Fin.sum_univ_one] at hR
    have hz : (seed : Expansion) = 0 := (mul_eq_zero.mp hR).resolve_left
      ((map_ne_zero_iff _ (algebraMap Base Expansion).injective).mpr hi')
    have hseed : seed = 0 := HahnSeries.ofPowerSeries_injective (Γ := ℤ)
      (hz.trans (map_zero (HahnSeries.ofPowerSeries ℤ ℚ)).symm)
    have hh := seed_quadratic
    simp [hseed] at hh

/-- Both signs at `r = 2` have the same minimal operator of order one
and the same realization in degree zero on the projective finite cover. -/
theorem two_minimal_operator_realization :
    ∃ M : Fin (1+1) → Base, M (Fin.last 1) = 1 ∧
      (∀ f ∈ ({PowerSeries.mk (fun i => (ordinary 2 i : ℚ)),
          PowerSeries.mk (fun i => (alternating 2 i : ℚ))} : Set (PowerSeries ℚ)),
        IsLeast {n | HasRationalOrderAtMost n f} 1 ∧ RationalOperatorAnnihilates M f) ∧
      (scalarOperatorConnection (differentialCoefficients M)).Simple ∧
      (scalarOperatorConnection (differentialCoefficients M)).IsSubquotientOf deRhamH0Connection := by
  obtain ⟨M, ⟨hl, hm⟩, _⟩ := existsUnique_monic_of_least seed_least_order_one
  have h : Realized (fun i => (i.centralBinom : ℚ)) :=
    central_geometric_origin 0 _ (fun i _ => by exact_mod_cast Nat.succ_mul_centralBinom_succ i)
  have hn : M (Fin.last 1) ≠ 0 := by rw [hl]; exact one_ne_zero
  refine ⟨M, hl, ?_, Connection.simple_of_finrank_one _
    (finrank_minimalOperatorQuotient seed_least_order_one hm hn),
    h.minimal_module seed_least_order_one hm hn⟩
  intro f hf
  have he : f = seed := by simpa [ordinary_two, alternating_two, seed] using hf
  exact he.symm ▸ And.intro seed_least_order_one hm

end
end BinomialPowerSums.CentralBinomialGeometry

/-! # The middle-degree realization of the alternating cubic seed

For a hypergeometric sequence whose first-order recurrence has coefficient
`n^d` at the current term, no pole of the backward ratio at a nonpositive
integer, and no vanishing terms, every Euler equation has its initial
polynomial divisible by `X^d`. This gives the exact differential order of
Dixon's alternating cubes. The corresponding rank-two minimal module is
a horizontal subquotient of degree one in the two-chart Čech–de Rham
complex of the smooth projective cubic.
-/

namespace BinomialPowerSums.DifferentialBound
open Polynomial Finset
noncomputable section

variable {d : ℕ} {u : ℕ → ℚ} {Q : ℚ[X]}
  (hstep : ∀ n : ℕ, 0 < n → Q.eval (n : ℚ) * u (n-1) = (n : ℚ)^d * u n)
  (hreg : ∀ j : ℕ, Q.eval (-(j : ℚ)) ≠ 0)
include hstep hreg

private theorem backward_ratio (i : ℕ) (hi : 0 < i) :
    ∃ A B : ℚ[X], B.eval 0 ≠ 0 ∧ ∀ n : ℕ, i ≤ n →
      B.eval (n : ℚ) * u (n-i) = (n : ℚ)^d * A.eval (n : ℚ) * u n := by
  induction i, hi using Nat.le_induction with
  | base =>
    refine ⟨1, Q, by simpa using hreg 0, fun n hn => ?_⟩
    rw [eval_one, mul_one]
    exact hstep n hn
  | succ i _ ih =>
    obtain ⟨A, B, hb, h⟩ := ih
    refine ⟨A * (X - C (i : ℚ))^d, B * Q.comp (X - C (i : ℚ)), ?_, fun n hn => ?_⟩
    · simpa only [eval_mul, eval_comp, eval_sub, eval_X, eval_C, zero_sub] using
        mul_ne_zero hb (hreg i)
    have h' := hstep (n-i) (by omega)
    rw [Nat.cast_sub (by omega : i ≤ n), Nat.sub_sub] at h'
    simp only [eval_mul, eval_pow, eval_comp, eval_sub, eval_X, eval_C]
    rw [mul_assoc, h']
    linear_combination ((n : ℚ) - i)^d * h n (by omega)

/-- The entire pole-free tail of an Euler equation is divisible by
`n^d` after division by the current term and clearing denominators. -/
private theorem backward_tail {m : ℕ} (P : Fin (m+1) → ℚ[X])
    (s : Finset (Fin (m+1))) (hs : ∀ i ∈ s, i ≠ 0) :
    ∃ A B : ℚ[X], B.eval 0 ≠ 0 ∧ ∀ n : ℕ, m ≤ n →
      B.eval (n : ℚ) * (∑ i ∈ s, (P i).eval (n : ℚ) * u (n-i.val)) =
        (n : ℚ)^d * A.eval (n : ℚ) * u n := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, 1, by simp, fun n _ => by simp⟩
  | @insert i s hi ih =>
    obtain ⟨A,B,hB,ht⟩ := ih (fun j hj => hs j (mem_insert_of_mem hj))
    have hip : 0 < i.val := Nat.pos_of_ne_zero (fun he => hs i (mem_insert_self _ _) (Fin.ext he))
    obtain ⟨R,S,hS,hr⟩ := backward_ratio hstep hreg i.val hip
    refine ⟨B * P i * R + S * A, B * S, ?_, fun n hn => ?_⟩
    · rw [eval_mul]
      exact mul_ne_zero hB hS
    simp only [sum_insert hi, eval_add, eval_mul]
    linear_combination B.eval (n : ℚ) * (P i).eval (n : ℚ) * hr n (by omega) +
      S.eval (n : ℚ) * ht n hn

/-- A lower bound on the multiplicity of the zero indicial root of
every equation annihilating this hypergeometric sequence. -/
theorem EulerEquation.indicial_pow_of_ratio (hu : ∀ n, u n ≠ 0)
    {m : ℕ} {P : Fin (m+1) → ℚ[X]} (he : EulerEquation P u) : X^d ∣ P 0 := by
  obtain ⟨A,B,hB,ht⟩ := backward_tail hstep hreg P (univ.erase 0)
    (fun i hi => (mem_erase.mp hi).1)
  let F := B * P 0 + X^d * A
  have hz (n : ℕ) (hn : m ≤ n) : F.eval (n : ℚ) = 0 := by
    have hsum : ∑ i, (P i).eval (n : ℚ) * u (n-i.val) = 0 := by
      refine (sum_congr rfl ?_).trans (he n)
      intro i _
      rw [if_pos (show i.val ≤ n by omega)]
    rw [← add_sum_erase _ _ (mem_univ 0 : (0 : Fin (m+1)) ∈ univ), Fin.val_zero, Nat.sub_zero] at hsum
    simp only [F, eval_add, eval_mul, eval_pow, eval_X]
    apply mul_right_cancel₀ (hu n)
    rw [zero_mul]
    linear_combination B.eval (n : ℚ) * hsum - ht n hn
  have hF : F = 0 := by
    refine F.eq_zero_of_natDegree_lt_card_of_eval_eq_zero
      (f := fun i : Fin (F.natDegree + 1) => ((m + i.val : ℕ) : ℚ))
      (fun i j heq => Fin.ext (Nat.add_left_cancel (Nat.cast_injective heq)))
      (fun i => hz _ (by omega)) (by simp)
  have hd : (X : ℚ[X]) ^ d ∣ B * P 0 :=
    ⟨-A, by rw [mul_neg]; exact eq_neg_of_add_eq_zero_left hF⟩
  apply prime_X.pow_dvd_of_dvd_mul_left d _ hd
  intro h
  exact hB (eval_eq_zero_of_dvd_of_eval_eq_zero h (by simp))

end
end BinomialPowerSums.DifferentialBound

namespace BinomialPowerSums.DixonElliptic

open DifferentialBound PeriodSubquotient RelativePeriodAlgebra
open scoped PowerSeries LaurentSeries HahnSeries RatFunc Polynomial
attribute [local instance] rationalParameter
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance 2500] CentralBinomialGeometry.algBaseExpansion

noncomputable section
local notation "k" => RatFunc ℚ
local notation "E" => LaurentSeries ℚ

/-- The order-two Picard–Fuchs equation for the period on the cubic
has no nonzero lower-order rational equation for its Taylor solution. -/
theorem least_rational_order_two :
    IsLeast {d | HasRationalOrderAtMost d (PowerSeries.mk fun n => (alternating 3 n : ℚ))} 2 := by
  let u := fun n => (alternating 3 n : ℚ)
  let f := PowerSeries.mk u
  constructor
  · let a : k := 1 - 54 * RatFunc.X
    let b : k := RatFunc.X * (1 - 27 * RatFunc.X)
    let R : Fin 3 → k := ![-6, a, b]
    refine ⟨R, ⟨0, by change (-6 : k) ≠ 0; norm_num⟩, ?_⟩
    have hpf := periodKernel_picardFuchs
    rw [diagonal_periodKernel] at hpf
    have h : algebraMap k E b *
        (PowerSeries.derivative ℚ (PowerSeries.derivative ℚ f) : E) +
        algebraMap k E a * (PowerSeries.derivative ℚ f : E) - 6 * (f : E) = 0 := by
      simpa only [picardFuchs, a, b, f, u, map_mul, map_add, map_sub, map_zero, map_one,
        map_ofNat, RatFunc.coe_X, HahnSeries.ofPowerSeries_X] using
        congrArg (HahnSeries.ofPowerSeries ℤ ℚ) hpf
    rw [Fin.sum_univ_three]
    change algebraMap k E (-6) * (f : E) + algebraMap k E a * (PowerSeries.derivative ℚ f : E)
      + algebraMap k E b * (PowerSeries.derivative ℚ (PowerSeries.derivative ℚ f) : E) = 0
    rw [map_neg, map_ofNat]
    linear_combination h
  · intro d hd
    obtain ⟨m, P, hP, hdeg, he⟩ := eulerEquation_of_rational_order hd
    let Q : ℚ[X] := 3 * (3 * Polynomial.X - 2) * (3 * Polynomial.X - 1)
    have hs : ∀ n : ℕ, 0 < n → Q.eval (n : ℚ) * u (n-1) = (n : ℚ)^2 * u n := by
      rintro (_|n) hn
      · omega
      have h : ((n : ℚ)+1)^2 * (alternating 3 (n+1) : ℚ) =
          3*(3*(n : ℚ)+1)*(3*(n : ℚ)+2) * (alternating 3 n : ℚ) := by
        exact_mod_cast alternating_three_step n
      simp only [Q, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_ofNat, Polynomial.eval_one, Nat.cast_succ, Nat.add_sub_cancel, u]
      linear_combination -h
    have hreg : ∀ i : ℕ, Q.eval (-(i : ℚ)) ≠ 0 := by
      intro i
      simp only [Q, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_ofNat, Polynomial.eval_one]
      exact mul_ne_zero (mul_ne_zero (by norm_num) (by linarith)) (by linarith)
    have hu : ∀ n, u n ≠ 0 := fun n => by
      unfold u
      exact_mod_cast (alternating_three_pos n).ne'
    have hdvd := EulerEquation.indicial_pow_of_ratio hs hreg hu he
    have hle := (Polynomial.natDegree_le_of_dvd hdvd hP).trans (hdeg 0)
    simpa using hle

/-- The common annihilator of least order is monic of order two, and
its rank-two scalar module occurs inside the degree-one Čech–de Rham
cohomology of the actual projective cubic. -/
theorem ProperCech.minimal_module :
    ∃ M : Fin (2+1) → k, M (Fin.last 2) = 1 ∧
      RationalOperatorAnnihilates M (PowerSeries.mk fun n => (alternating 3 n : ℚ)) ∧
      Module.finrank k ((ℕ →₀ k) ⧸ (differentialRightProduct (differentialCoefficients M)).range) = 2 ∧
      (scalarOperatorConnection (differentialCoefficients M)).IsSubquotientOf
        ProperCech.connection := by
  obtain ⟨M, ⟨hl, hm⟩, _⟩ := existsUnique_monic_of_least least_rational_order_two
  have hn : M (Fin.last 2) ≠ 0 := by rw [hl]; exact one_ne_zero
  exact ⟨M, hl, hm, finrank_minimalOperatorQuotient least_rational_order_two hm hn,
    CentralBinomialGeometry.minimal_module_of_period least_rational_order_two hm hn
      ProperCech.period ProperCech.period_horizontal ProperCech.invariantClass
      ProperCech.period_invariantClass⟩

end
end BinomialPowerSums.DixonElliptic
