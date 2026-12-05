import BinomialPowerSums.PeriodSubquotient

/-! # Cohomology and finite filtrations of differential modules

A differential on a complex over a differential field that commutes with the
connection preserves cycles and boundaries. The quotient of cycles by
boundaries therefore has an induced connection. In a finite horizontal
filtration each graded piece gives a short exact sequence of differential
modules. These two constructions are the linear algebra used in passing
from one page of a spectral sequence to the next, and from its associated
graded object to its filtered abutment.
-/

namespace BinomialPowerSums.PeriodSubquotient

open scoped Differential

variable {K U V W : Type*} [Field K] [Differential K]
  [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

/-- A subspace preserved by the connection. -/
def Connection.Stable (D : Connection K V) (S : Submodule K V) : Prop :=
  ∀ x ∈ S, D.deriv x ∈ S

/-- A linear map commuting with differentiation. -/
def Connection.Horizontal (D : Connection K V) (E : Connection K W)
    (f : V →ₗ[K] W) : Prop :=
  ∀ x, f (D.deriv x) = E.deriv (f x)

/-- Restriction of a connection to an invariant subspace. -/
def Connection.restrict (D : Connection K V) (S : Submodule K V) (hS : D.Stable S) :
    Connection K S where
  deriv := {
    toFun := fun x => ⟨D.deriv x, hS x x.property⟩
    map_zero' := Subtype.ext D.deriv.map_zero
    map_add' := fun x y => Subtype.ext (D.deriv.map_add x y) }
  leibniz := fun a x => Subtype.ext (D.leibniz a x)

/-- Descent of a connection to the quotient by an invariant subspace. -/
def Connection.quotient (D : Connection K V) (S : Submodule K V) (hS : D.Stable S) :
    Connection K (V ⧸ S) where
  deriv := QuotientAddGroup.lift S.toAddSubgroup (S.mkQ.toAddMonoidHom.comp D.deriv)
    (fun x hx => (Submodule.Quotient.mk_eq_zero S).mpr (hS x hx))
  leibniz := by
    rintro a ⟨x⟩
    change S.mkQ (D.deriv (a • x)) = a′ • S.mkQ x + a • S.mkQ (D.deriv x)
    rw [D.leibniz, map_add, map_smul, map_smul]

theorem Connection.horizontal_restrict (D : Connection K V) (S : Submodule K V)
    (hS : D.Stable S) : (D.restrict S hS).Horizontal D S.subtype :=
  fun _ => rfl

theorem Connection.horizontal_quotient (D : Connection K V) (S : Submodule K V)
    (hS : D.Stable S) : D.Horizontal (D.quotient S hS) S.mkQ :=
  fun _ => rfl

theorem Connection.Horizontal.ker_stable {D : Connection K V} {E : Connection K W}
    {f : V →ₗ[K] W} (hf : D.Horizontal E f) : D.Stable (LinearMap.ker f) := by
  intro x hx
  rw [LinearMap.mem_ker] at hx ⊢
  rw [hf x, hx, map_zero]

theorem Connection.Horizontal.range_stable {D : Connection K V} {E : Connection K W}
    {f : V →ₗ[K] W} (hf : D.Horizontal E f) : E.Stable (LinearMap.range f) := by
  rintro y ⟨x, rfl⟩
  exact ⟨D.deriv x, hf x⟩

theorem Connection.Horizontal.comap_stable {D : Connection K V} {E : Connection K W}
    {f : V →ₗ[K] W} (hf : D.Horizontal E f) {S : Submodule K W} (hS : E.Stable S) :
    D.Stable (S.comap f) := by
  intro x hx
  change f (D.deriv x) ∈ S
  rw [hf x]
  exact hS _ hx

/-- Boundaries regarded as a subspace of cycles at the middle of a complex. -/
def boundariesInCycles (i : U →ₗ[K] V) (d : V →ₗ[K] W) :
    Submodule K (LinearMap.ker d) :=
  (LinearMap.range i).comap (LinearMap.ker d).subtype

/-- The induced connection on the quotient of cycles by boundaries. -/
def cohomologyConnection (C : Connection K U) (D : Connection K V)
    (E : Connection K W) (i : U →ₗ[K] V) (d : V →ₗ[K] W)
    (hi : C.Horizontal D i) (hd : D.Horizontal E d) :
    Connection K ((LinearMap.ker d) ⧸ boundariesInCycles i d) :=
  (D.restrict _ hd.ker_stable).quotient _
    ((D.horizontal_restrict _ hd.ker_stable).comap_stable hi.range_stable)

/-- In a horizontal complex the quotient of cycles by boundaries inherits
a connection. The kernel of the class map consists exactly of boundaries,
and every incoming boundary is a cycle with zero class. -/
theorem horizontal_cohomology (C : Connection K U) (D : Connection K V)
    (E : Connection K W) (i : U →ₗ[K] V) (d : V →ₗ[K] W)
    (hi : C.Horizontal D i) (hd : D.Horizontal E d) (hdi : d.comp i = 0) :
    ∃ H : Connection K ((LinearMap.ker d) ⧸ boundariesInCycles i d),
      (D.restrict _ hd.ker_stable).Horizontal H (boundariesInCycles i d).mkQ ∧
      (∀ z : LinearMap.ker d, (boundariesInCycles i d).mkQ z = 0 ↔
        ∃ x, i x = (z : V)) ∧
      ∀ x : U, ∃ z : LinearMap.ker d, (z : V) = i x ∧
        (boundariesInCycles i d).mkQ z = 0 := by
  refine ⟨cohomologyConnection C D E i d hi hd, fun _ => rfl, ?_, ?_⟩
  · intro z
    exact Submodule.Quotient.mk_eq_zero _
  · intro x
    have hx : i x ∈ LinearMap.ker d := LinearMap.congr_fun hdi x
    exact ⟨⟨i x, hx⟩, rfl, (Submodule.Quotient.mk_eq_zero _).mpr ⟨x, rfl⟩⟩

/-- The filtration layer for an inclusion of subspaces, inside its upper term. -/
abbrev filtrationLayer (S T : Submodule K V) := T ⧸ S.comap T.subtype

/-- The connection on a layer of a horizontal filtration. -/
def layerConnection (D : Connection K V) (S T : Submodule K V)
    (hS : D.Stable S) (hT : D.Stable T) : Connection K (filtrationLayer S T) :=
  (D.restrict T hT).quotient _ ((D.horizontal_restrict T hT).comap_stable hS)

/-- Each adjacent pair in a horizontal filtration is a short exact sequence
of differential modules, with the indicated quotient as its third term. -/
theorem filtration_layer_exact (D : Connection K V) (S T : Submodule K V)
    (h : S ≤ T) (hS : D.Stable S) (hT : D.Stable T) :
    (D.restrict S hS).Horizontal (D.restrict T hT) (Submodule.inclusion h) ∧
    (D.restrict T hT).Horizontal (layerConnection D S T hS hT) (S.comap T.subtype).mkQ ∧
    Function.Injective (Submodule.inclusion h) ∧ Function.Surjective (S.comap T.subtype).mkQ ∧
    LinearMap.range (Submodule.inclusion h) = LinearMap.ker (S.comap T.subtype).mkQ := by
  refine ⟨fun _ => rfl, fun _ => rfl, Submodule.inclusion_injective h,
    (S.comap T.subtype).mkQ_surjective, ?_⟩
  rw [Submodule.ker_mkQ]
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact y.property
  · intro hx
    exact ⟨⟨x, hx⟩, Subtype.ext rfl⟩

universe u v

/-- A property of differential modules over a fixed differential field. -/
abbrev DifferentialProperty (K : Type u) [Field K] [Differential K] :=
  ∀ {M : Type v} [AddCommGroup M] [Module K M], Connection K M → Prop

/-- Closure under horizontal short exact sequences. -/
def ExtensionClosed {K : Type u} [Field K] [Differential K]
    (P : DifferentialProperty.{u,v} K) : Prop :=
  ∀ {A B C : Type v} [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
    [AddCommGroup C] [Module K C] (DA : Connection K A) (DB : Connection K B)
    (DC : Connection K C) (i : A →ₗ[K] B) (q : B →ₗ[K] C),
    DA.Horizontal DB i → DB.Horizontal DC q → Function.Injective i →
    Function.Surjective q → LinearMap.range i = LinearMap.ker q → P DA → P DC → P DB

/-- Finite dévissage. A property containing zero modules and closed under
horizontal extensions passes from the graded pieces to the filtered module. -/
theorem finite_filtration_devissage {K : Type u} [Field K] [Differential K]
    {M : Type v} [AddCommGroup M] [Module K M] (D : Connection K M)
    (P : DifferentialProperty.{u,v} K)
    (hzero : ∀ {A : Type v} [AddCommGroup A] [Module K A] (DA : Connection K A),
      Subsingleton A → P DA) (hext : ExtensionClosed P)
    (F : ℕ → Submodule K M) (hinc : Monotone F) (hF : ∀ k, D.Stable (F k)) (n : ℕ)
    (hstart : F 0 = ⊥) (hstop : F n = ⊤)
    (hgr : ∀ k < n, P (layerConnection D (F k) (F (k+1)) (hF k) (hF (k+1)))) : P D := by
  have hstep (k : ℕ) (hk : k ≤ n) : P (D.restrict (F k) (hF k)) := by
    induction k with
    | zero =>
      exact hzero _ (by rw [hstart]; infer_instance)
    | succ k ih =>
      have hlt : k < n := hk
      obtain ⟨hi, hq, hinj, hsurj, hexact⟩ :=
        filtration_layer_exact D (F k) (F (k+1)) (hinc (Nat.le_succ k)) (hF k) (hF (k+1))
      exact hext _ _ _ _ _ hi hq hinj hsurj hexact (ih hlt.le) (hgr k hlt)
  have hseq : LinearMap.range (F n).subtype = LinearMap.ker (F n).mkQ := by simp
  exact hext _ _ _ _ _ (D.horizontal_restrict _ (hF n)) (D.horizontal_quotient _ (hF n))
    (F n).injective_subtype (F n).mkQ_surjective hseq (hstep n le_rfl)
    (hzero _ (by rw [hstop]; infer_instance))

/-- The closure properties needed to pass through a spectral sequence. -/
structure SerreClosed {K : Type u} [Field K] [Differential K]
    (P : DifferentialProperty.{u,v} K) : Prop where
  zero : ∀ {A : Type v} [AddCommGroup A] [Module K A] (D : Connection K A),
    Subsingleton A → P D
  equiv : ∀ {A B : Type v} [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
    (D : Connection K A) (E : Connection K B) (f : A ≃ₗ[K] B),
    D.Horizontal E f.toLinearMap → P D → P E
  sub : ∀ {A : Type v} [AddCommGroup A] [Module K A] (D : Connection K A)
    (S : Submodule K A) (hS : D.Stable S), P D → P (D.restrict S hS)
  quot : ∀ {A : Type v} [AddCommGroup A] [Module K A] (D : Connection K A)
    (S : Submodule K A) (hS : D.Stable S), P D → P (D.quotient S hS)
  ext : ExtensionClosed P

/-- The first isomorphism theorem is horizontal on the quotient and image
connections induced by a horizontal map. -/
theorem Connection.Horizontal.quotKerEquivRange {D : Connection K V} {E : Connection K W}
    {f : V →ₗ[K] W} (hf : D.Horizontal E f) :
    (D.quotient (LinearMap.ker f) hf.ker_stable).Horizontal
      (E.restrict (LinearMap.range f) hf.range_stable) f.quotKerEquivRange.toLinearMap := by
  rintro ⟨x⟩
  exact Subtype.ext (hf x)

/-- Any three consecutive terms of a horizontal long exact sequence suffice:
if the outer terms belong to a Serre class, so does the middle term. This
applies in particular at the relative term of the long exact sequence of a
pair. -/
theorem SerreClosed.of_exact {K : Type u} [Field K] [Differential K]
    {P : DifferentialProperty.{u,v} K} (hP : SerreClosed P)
    {A B C : Type v} [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
    [AddCommGroup C] [Module K C] (DA : Connection K A) (DB : Connection K B)
    (DC : Connection K C) (i : A →ₗ[K] B) (q : B →ₗ[K] C)
    (hi : DA.Horizontal DB i) (hq : DB.Horizontal DC q) (hexact : LinearMap.range i = LinearMap.ker q)
    (hA : P DA) (hC : P DC) : P DB := by
  have hleft : P (DB.restrict _ hi.range_stable) :=
    hP.equiv _ _ _ hi.quotKerEquivRange (hP.quot _ _ _ hA)
  have hright : P (DC.restrict _ hq.range_stable) := hP.sub _ _ _ hC
  apply hP.ext (DB.restrict _ hi.range_stable) DB (DC.restrict _ hq.range_stable)
    (LinearMap.range i).subtype q.rangeRestrict
    (DB.horizontal_restrict _ hi.range_stable) (fun x => Subtype.ext (hq x))
    (LinearMap.range i).injective_subtype _ _ hleft hright
  · rintro ⟨y, x, hx⟩
    exact ⟨x, Subtype.ext hx⟩
  · simpa only [Submodule.range_subtype, LinearMap.ker_rangeRestrict] using hexact

/-- Collections of strata generate a class by taking subquotients and extensions.
The intersection definition also gives its universal property. -/
def GeneratedBy {K : Type u} [Field K] [Differential K]
    (strata : DifferentialProperty.{u,v} K) {A : Type v} [AddCommGroup A] [Module K A]
    (D : Connection K A) : Prop :=
  ∀ (P : DifferentialProperty.{u,v} K), SerreClosed P →
    (∀ {B : Type v} [AddCommGroup B] [Module K B] (E : Connection K B), strata E → P E) → P D

/-- The Serre class generated by the given strata is closed under the indicated operations. -/
theorem serreClosed_generatedBy {K : Type u} [Field K] [Differential K]
    (strata : DifferentialProperty.{u,v} K) : SerreClosed (GeneratedBy strata) where
  zero D h _ hP _ := hP.zero D h
  equiv D E f hf h _ hP hs := hP.equiv D E f hf (h _ hP hs)
  sub D S hS h _ hP hs := hP.sub D S hS (h _ hP hs)
  quot D S hS h _ hP hs := hP.quot D S hS (h _ hP hs)
  ext := by
    intro A B C _ _ _ _ _ _ DA DB DC i q hi hq hinj hsurj hexact hA hC P hP hs
    exact hP.ext DA DB DC i q hi hq hinj hsurj hexact (hA P hP hs) (hC P hP hs)

universe w

/-- Data of successive pages used in dévissage. At each position, the two
adjacent differentials compose to zero. An isomorphism identifies the
cohomology of that complex with the next term, respecting the connections.
Page zero designates the first page to which the criterion is applied. -/
structure HorizontalPages (K : Type u) [Field K] [Differential K] (I : Type w) where
  term : ℕ → I → Type v
  [group : ∀ r i, AddCommGroup (term r i)]
  [module : ∀ r i, Module K (term r i)]
  connection : ∀ r i, Connection K (term r i)
  prev : ℕ → I → I
  next : ℕ → I → I
  arrow : ∀ r i j, term r i →ₗ[K] term r j
  horizontal : ∀ r i j, (connection r i).Horizontal (connection r j) (arrow r i j)
  complex : ∀ r i, (arrow r i (next r i)).comp (arrow r (prev r i) i) = 0
  comparison : ∀ r i, ((LinearMap.ker (arrow r i (next r i))) ⧸
    boundariesInCycles (arrow r (prev r i) i) (arrow r i (next r i))) ≃ₗ[K] term (r+1) i
  comparison_horizontal : ∀ r i,
    (cohomologyConnection _ _ _ _ _ (horizontal r (prev r i) i) (horizontal r i (next r i))).Horizontal
      (connection (r+1) i) (comparison r i).toLinearMap

attribute [instance] HorizontalPages.group HorizontalPages.module

/-- Subquotient stability carries a class of modules from the first page
through all the cohomology pages. -/
theorem HorizontalPages.property_on_page {K : Type u} [Field K] [Differential K]
    {I : Type w} (pages : HorizontalPages.{u,v,w} K I)
    {P : DifferentialProperty.{u,v} K} (hP : SerreClosed P)
    (hfirst : ∀ i, P (pages.connection 0 i)) (r : ℕ) (i : I) : P (pages.connection r i) := by
  induction r generalizing i with
  | zero => exact hfirst i
  | succ r ih =>
    apply hP.equiv _ _ _ (pages.comparison_horizontal r i)
    apply hP.quot
    exact hP.sub _ _ _ (ih i)

/-- Passage from the first page to a finitely filtered abutment. Different
filtration degrees may stabilize on different pages. The comparison of each
graded piece with a page term must be a horizontal linear isomorphism. -/
theorem HorizontalPages.property_on_abutment {K : Type u} [Field K] [Differential K]
    {I : Type w} (pages : HorizontalPages.{u,v,w} K I)
    {P : DifferentialProperty.{u,v} K} (hP : SerreClosed P)
    (hfirst : ∀ i, P (pages.connection 0 i))
    {M : Type v} [AddCommGroup M] [Module K M] (D : Connection K M)
    (F : ℕ → Submodule K M) (hinc : Monotone F) (hF : ∀ k, D.Stable (F k)) (n : ℕ)
    (hstart : F 0 = ⊥) (hstop : F n = ⊤)
    (hgraded : ∀ k < n, ∃ (r : ℕ) (i : I)
      (e : pages.term r i ≃ₗ[K] filtrationLayer (F k) (F (k+1))),
      (pages.connection r i).Horizontal (layerConnection D _ _ (hF k) (hF (k+1))) e.toLinearMap) :
    P D := by
  apply finite_filtration_devissage D P hP.zero hP.ext F hinc hF n hstart hstop
  intro k hk
  obtain ⟨r, i, e, he⟩ := hgraded k hk
  exact hP.equiv _ _ e he (pages.property_on_page hP hfirst r i)

end BinomialPowerSums.PeriodSubquotient
