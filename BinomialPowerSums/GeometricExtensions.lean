import BinomialPowerSums.SmoothProperConnections

/-! # Geometric differential modules as iterated extensions

A subquotient is a horizontal quotient of an invariant subspace. Given
a short exact sequence, a subquotient of its middle term inherits a short
exact sequence whose two outer terms are subquotients of the original
outer terms. Consequently finite extensions of subquotients of individual
smooth proper Gauss–Manin modules form a Serre class. This identifies the
universal Serre condition with an explicit finite construction.
-/

namespace BinomialPowerSums.PeriodSubquotient
open AlgebraicGeometry CategoryTheory ParameterCotangent RelativePeriodAlgebra
noncomputable section

universe u v

section Abstract
variable {K : Type u} [Field K] [Differential K]
  {A B C X : Type v} [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
  [AddCommGroup C] [Module K C] [AddCommGroup X] [Module K X]

/-- A subquotient of a differential module is the target of a horizontal
surjection from a stable subspace with its restricted connection. -/
def Connection.IsSubquotientOf (E : Connection K B) (D : Connection K A) : Prop :=
  ∃ (S : Submodule K A) (hS : D.Stable S) (p : S →ₗ[K] B),
    (D.restrict S hS).Horizontal E p ∧ Function.Surjective p

namespace Connection.IsSubquotientOf
variable {D : Connection K A} {E : Connection K B} {F : Connection K C} {G : Connection K X}

/-- A horizontal surjection that factors through a horizontal map exhibits
its target as a quotient of the image of that map. -/
theorem of_factor (f : A →ₗ[K] B) (g : A →ₗ[K] C) (hf : D.Horizontal E f)
    (hg : D.Horizontal F g) (hk : LinearMap.ker f ≤ LinearMap.ker g)
    (hs : Function.Surjective g) : F.IsSubquotientOf E := by
  let e := f.quotKerEquivRange
  let p := ((LinearMap.ker f).liftQ g hk).comp e.symm.toLinearMap
  have fac (x : A) : p (f.rangeRestrict x) = g x := by
    change ((LinearMap.ker f).liftQ g hk) (e.symm (e (Submodule.Quotient.mk x))) = _
    rw [e.symm_apply_apply, Submodule.liftQ_apply]
  refine ⟨f.range, hf.range_stable, p, ?_, ?_⟩
  · intro y
    obtain ⟨x,rfl⟩ := f.surjective_rangeRestrict y
    have h : (E.restrict _ hf.range_stable).deriv (f.rangeRestrict x) =
        f.rangeRestrict (D.deriv x) := Subtype.ext (hf x).symm
    rw [h, fac, fac, hg]
  · intro y
    obtain ⟨x,rfl⟩ := hs y
    exact ⟨f.rangeRestrict x, fac x⟩

theorem of_surjective (f : A →ₗ[K] B) (hf : D.Horizontal E f) (hs : Function.Surjective f) :
    E.IsSubquotientOf D := by
  refine ⟨⊤, fun _ _ => Submodule.mem_top, f.comp (⊤ : Submodule K A).subtype,
    fun x => hf x, ?_⟩
  intro y
  obtain ⟨x,rfl⟩ := hs y
  exact ⟨⟨x, Submodule.mem_top⟩, rfl⟩

theorem refl (D : Connection K A) : D.IsSubquotientOf D :=
  of_surjective LinearMap.id (fun _ => rfl) Function.surjective_id

theorem trans (hFE : F.IsSubquotientOf E) (hED : E.IsSubquotientOf D) :
    F.IsSubquotientOf D := by
  obtain ⟨S,hS,p,hp,hs⟩ := hED
  obtain ⟨T,hT,q,hq,ht⟩ := hFE
  let U := T.comap p
  have hU : (D.restrict S hS).Stable U := hp.comap_stable hT
  let f := S.subtype.comp U.subtype
  let r := (p.comp U.subtype).codRestrict T (fun x => x.property)
  have hr : ((D.restrict S hS).restrict U hU).Horizontal (E.restrict T hT) r :=
    fun x => Subtype.ext (hp x)
  have hsur : Function.Surjective r := by
    intro y
    obtain ⟨x,hx⟩ := hs y.val
    exact ⟨⟨x, show p x ∈ T from hx.symm ▸ y.property⟩, Subtype.ext hx⟩
  have hinj : Function.Injective f := S.injective_subtype.comp U.injective_subtype
  refine of_factor (D := (D.restrict S hS).restrict U hU) f (q.comp r) (fun _ => rfl)
    (fun x => (congrArg q (hr x)).trans (hq _)) ?_ (ht.comp hsur)
  rw [LinearMap.ker_eq_bot.mpr hinj]
  exact bot_le

/-- Intersect the subspace presenting the subquotient with the left
term, then take its image in the subquotient. The residual quotient
receives a surjection from a subspace of the right term. -/
theorem induced (h : G.IsSubquotientOf E) (i : A →ₗ[K] B) (q : B →ₗ[K] C)
    (hi : D.Horizontal E i) (hq : E.Horizontal F q)
    (hex : LinearMap.range i = LinearMap.ker q) :
    ∃ (L : Submodule K X) (hL : G.Stable L),
      (G.restrict L hL).IsSubquotientOf D ∧ (G.quotient L hL).IsSubquotientOf F := by
  obtain ⟨S,hS,p,hp,hs⟩ := h
  let U := S.comap i
  have hU : D.Stable U := hi.comap_stable hS
  let a := (i.comp U.subtype).codRestrict S (fun x => x.property)
  have ha : (D.restrict U hU).Horizontal (E.restrict S hS) a := fun x => Subtype.ext (hi x)
  let l := p.comp a
  have hl : (D.restrict U hU).Horizontal G l := fun x => (congrArg p (ha x)).trans (hp _)
  let L := l.range
  have hL : G.Stable L := hl.range_stable
  refine ⟨L,hL,⟨U,hU,l.rangeRestrict,fun x => Subtype.ext (hl x),l.surjective_rangeRestrict⟩,?_⟩
  refine of_factor (D := E.restrict S hS) (q.comp S.subtype) (L.mkQ.comp p)
    (fun x => hq x) (fun x => congrArg L.mkQ (hp x)) ?_ (L.mkQ_surjective.comp hs)
  intro x hx
  have hm : x.val ∈ i.range := by rw [hex]; exact hx
  obtain ⟨v,hv⟩ := hm
  apply (Submodule.Quotient.mk_eq_zero L).mpr
  exact ⟨⟨v,show i v ∈ S from hv.symm ▸ x.property⟩,congrArg p (Subtype.ext hv)⟩

end Connection.IsSubquotientOf

/-- Finite trees of short exact sequences. The leaves are the zero module
and modules satisfying the given predicate. -/
inductive IteratedExtension (P : DifferentialProperty.{u,v} K) :
    ∀ {M : Type v} [AddCommGroup M] [Module K M], Connection K M → Prop where
  | zero {M : Type v} [AddCommGroup M] [Module K M] (D : Connection K M)
      (h : Subsingleton M) : IteratedExtension @P D
  | single {M : Type v} [AddCommGroup M] [Module K M] (D : Connection K M)
      (h : P D) : IteratedExtension @P D
  | step {U V W : Type v} [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
      [AddCommGroup W] [Module K W] (D : Connection K U) (E : Connection K V)
      (F : Connection K W) (i : U →ₗ[K] V) (q : V →ₗ[K] W)
      (hi : D.Horizontal E i) (hq : E.Horizontal F q)
      (hinj : Function.Injective i) (hsur : Function.Surjective q)
      (hex : LinearMap.range i = LinearMap.ker q)
      (left : IteratedExtension @P D) (right : IteratedExtension @P F) : IteratedExtension @P E

/-- Closure under a single horizontal subquotient. -/
def SubquotientClosed (P : DifferentialProperty.{u,v} K) : Prop :=
  ∀ {U V : Type v} [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
    {D : Connection K U} {E : Connection K V}, P D → E.IsSubquotientOf D → P E

variable {P Q : DifferentialProperty.{u,v} K}

/-- Finite extensions preserve closure under subquotients. -/
theorem IteratedExtension.subquotientClosed (hP : SubquotientClosed P) :
    SubquotientClosed (IteratedExtension P) := by
  intro U V _ _ _ _ D E h hE
  induction h generalizing V with
  | zero D hD =>
    obtain ⟨S,_,p,_,hs⟩ := hE
    apply IteratedExtension.zero
    exact ⟨fun x y => by
      obtain ⟨v,rfl⟩ := hs x
      obtain ⟨w,rfl⟩ := hs y
      exact congrArg p (Subtype.ext (hD.elim _ _))⟩
  | single D hD => exact .single E (hP hD hE)
  | step D M F i q hi hq _ _ hex _ _ ih₁ ih₂ =>
    obtain ⟨L,hL,h₁,h₂⟩ := hE.induced i q hi hq hex
    exact .step (E.restrict L hL) E (E.quotient L hL) L.subtype L.mkQ
      (E.horizontal_restrict L hL) (E.horizontal_quotient L hL) L.injective_subtype
      L.mkQ_surjective (by simp) (ih₁ h₁) (ih₂ h₂)

/-- Taking all finite extensions of a subquotient-closed class produces
a Serre class. -/
theorem IteratedExtension.serreClosed (hP : SubquotientClosed P) :
    SerreClosed (IteratedExtension P) where
  zero := IteratedExtension.zero
  equiv _ _ e he h := subquotientClosed hP h (.of_surjective e.toLinearMap he e.surjective)
  sub _ S hS h :=
    subquotientClosed hP h ⟨S,hS,LinearMap.id,fun _ => rfl,Function.surjective_id⟩
  quot D S hS h :=
    subquotientClosed hP h (.of_surjective S.mkQ (D.horizontal_quotient S hS) S.mkQ_surjective)
  ext := IteratedExtension.step

/-- Any Serre property true of the generators holds on their finite extensions. -/
theorem IteratedExtension.property {D : Connection K A} (h : IteratedExtension P D)
    (hQ : SerreClosed Q) (hp : ∀ {V : Type v} [AddCommGroup V] [Module K V]
      (E : Connection K V), P E → Q E) : Q D := by
  induction h with
  | zero E hE => exact hQ.zero E hE
  | single E hE => exact hp E hE
  | step _ _ _ i q hi hq hinj hsur hex _ _ ih₁ ih₂ =>
    exact hQ.ext _ _ _ i q hi hq hinj hsur hex ih₁ ih₂

end Abstract

section Geometric

local notation "K" => RatFunc ℚ
attribute [local instance] rationalParameter HasDerivedCategory.standard
variable {M : Type} [AddCommGroup M] [Module K M]

/-- A horizontal subquotient of one smooth proper Gauss–Manin module
over the rational function field. -/
def GaussManinSubquotient (D : Connection K M) : Prop :=
  ∃ (X : Scheme.{0}) (p : X ⟶ Spec (.of K)) (hs : Smooth p), IsProper p ∧
    ∃ q : ℤ, D.IsSubquotientOf (@gaussManinConnection X p hs q)

/-- An iterated extension of subquotients of smooth proper Gauss–Manin modules. -/
def GeometricConnection (D : Connection K M) : Prop :=
  IteratedExtension GaussManinSubquotient D

theorem serreClosed_geometricConnection : SerreClosed GeometricConnection := by
  apply IteratedExtension.serreClosed
  intro U V _ _ _ _ D E hD hE
  obtain ⟨X,p,hs,hp,q,h⟩ := hD
  exact ⟨X,p,hs,hp,q,hE.trans h⟩

theorem containsSmoothProper_geometricConnection : ContainsSmoothProper GeometricConnection := by
  intro X p hs hp q
  exact IteratedExtension.single _ ⟨X,p,hs,hp,q,.refl _⟩

/-- The universal Serre condition is equivalent to the finite extension
description of geometric origin. Each subquotient in this construction
comes from a single degree of a single smooth proper scheme. -/
theorem geometricConnection_iff (D : Connection K M) :
    GeometricConnection D ↔ ∀ P : DifferentialProperty.{0,0} K, SerreClosed P →
      ContainsSmoothProper P → P D := by
  constructor
  · intro h P hP hg
    refine IteratedExtension.property (P := GaussManinSubquotient) h hP ?_
    intro V _ _ E hE
    obtain ⟨X,p,hs,hp,q,S,hS,f,hf,hsur⟩ := hE
    exact hP.of_horizontal_surjective _ E f hf hsur (hP.sub _ S hS (hg X p q))
  · intro h
    exact h _ serreClosed_geometricConnection containsSmoothProper_geometricConnection

end Geometric
end
end BinomialPowerSums.PeriodSubquotient
