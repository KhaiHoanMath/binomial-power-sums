import BinomialPowerSums.IteratedLogComparison

/-! # Residues on every intersection of a split coordinate divisor

On a product chart one may separate the coefficient of dlog(t) at t=0
from the portion divisible by t. The latter is a regular dt term. Repeating
this separation gives one summand for each subset of the coordinate
components. Its forms are regular along the surviving coordinates and its
differential acquires a minus sign for each residue operation.
-/

namespace BinomialPowerSums.ProductLogResidue.Iterated.Strata
open CategoryTheory PeriodSubquotient
noncomputable section
universe u v
variable {K : Type u} [Field K] [Differential K]
set_option backward.isDefEq.respectTransparency false

private def regularLinearD (C : CoeffComplex.{u,v} K) (j : ℤ) :
    Forms C.forms j →ₗ[K] Forms C.forms (j+1) where
  toFun := regularD C.forms C.d j
  map_add' a b := by
    apply inclusion_injective (K:=K) C.forms
    rw [map_add, inclusion_differential, inclusion_differential, inclusion_differential, map_add]
    exact (Laurent.logLinearD C.forms C.d j).map_add _ _
  map_smul' r a := by
    apply inclusion_injective (K:=K) C.forms
    rw [map_smul, inclusion_differential, inclusion_differential, map_smul]
    exact (Laurent.logLinearD C.forms C.d j).map_smul _ _

/-- Adjoin one polynomial normal coordinate in the regular (dt) frame. -/
def regular (C : CoeffComplex.{u,v} K) : CoeffComplex.{u,v} K where
  X j := ModuleCat.of K (Forms C.forms j)
  d := regularLinearD C
  sq := regularD_sq C.forms C.d C.sq
  nabla := parameterConnection C.forms C.nabla
  hd j a := by
    apply Prod.ext
    · ext n
      exact C.hd (j+1) (a.1 n)
    · ext n
      change (n+1) • (C.nabla (j+1)).deriv (a.1 (n+1)) - C.d j ((C.nabla j).deriv (a.2 n)) =
        (C.nabla (j+1)).deriv ((n+1) • a.1 (n+1) - C.d j (a.2 n))
      rw [map_sub, map_nsmul, C.hd j]

/-- Removing a leftmost logarithmic differential changes the sign of d. -/
def residueComplex (C : CoeffComplex.{u,v} K) : CoeffComplex.{u,v} K where
  X := C.X
  d j := -(C.d j)
  sq j a := by change -(C.d (j+1) (-(C.d j a))) = 0; simp [C.sq]
  nabla := C.nabla
  hd j a := by change -(C.d j ((C.nabla j).deriv a)) = (C.nabla (j+1)).deriv (-(C.d j a)); rw [map_neg, C.hd j]

/-- A component choice for m ordered coordinate hyperplanes. In the sum
index, the left branch retains the outer coordinate, the right takes its residue. -/
def Index : ℕ → Type
  | 0 => PUnit
  | m+1 => Index m ⊕ Index m

instance finiteIndex : ∀ m, Fintype (Index m)
  | 0 => inferInstanceAs (Fintype PUnit)
  | m+1 => letI := finiteIndex m; inferInstanceAs (Fintype (Index m ⊕ Index m))

/-- Number of residues in the component choice. -/
def codimension : (m : ℕ) → Index m → ℕ
  | 0, _ => 0
  | m+1, .inl s => codimension m s
  | m+1, .inr s => codimension m s + 1

/-- The regular-form complex of the selected coordinate intersection, with
the sign on exterior differentiation from its ordered normal directions. -/
def stratum (C : CoeffComplex.{u,v} K) : (m : ℕ) → Index m → CoeffComplex.{u,v} K
  | 0, _ => C
  | m+1, .inl s => regular (stratum C m s)
  | m+1, .inr s => residueComplex (stratum C m s)

private def singleSplitRaw (M N : Type v) [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N] :
    (Coeff M × Coeff N) ≃ₗ[K] ((Coeff M × Coeff N) × N) where
  toFun w := ((w.1,tail w.2),w.2 0)
  invFun z := (z.1.1,shift z.1.2 + Finsupp.single 0 z.2)
  left_inv w := by
    refine Prod.ext ?_ ?_
    · rfl
    · ext n
      change (shift (tail w.2) + Finsupp.single 0 (w.2 0) : Coeff N) n = w.2 n
      cases n with
      | zero => rw [Finsupp.add_apply, shift_zero, zero_add, Finsupp.single_eq_same]
      | succ n => rw [Finsupp.add_apply, shift_succ, tail_coeff, Finsupp.single_eq_of_ne (Nat.succ_ne_zero n), add_zero]
  right_inv z := by
    apply Prod.ext
    · refine Prod.ext ?_ ?_
      · rfl
      · ext n
        change (shift z.1.2 + Finsupp.single 0 z.2 : Coeff N) (n+1) = z.1.2 n
        rw [Finsupp.add_apply, shift_succ, Finsupp.single_eq_of_ne (Nat.succ_ne_zero n), add_zero]
    · change (shift z.1.2 + Finsupp.single 0 z.2 : Coeff N) 0 = z.2
      rw [Finsupp.add_apply, shift_zero, zero_add, Finsupp.single_eq_same]
  map_add' x y := by
    apply Prod.ext
    · refine Prod.ext ?_ ?_
      · rfl
      · ext n
        rfl
    · rfl
  map_smul' k x := by
    apply Prod.ext
    · refine Prod.ext ?_ ?_
      · rfl
      · ext n
        rfl
    · rfl

private def singleSplit (C : CoeffComplex.{u,v} K) (j : ℤ) :
    C.log.X j ≃ₗ[K] ((regular C).X j × (residueComplex C).X j) :=
  singleSplitRaw (C.forms (j+1)) (C.forms j)

private def polyPi {I : Type*} [Fintype I] (A : I → Type v) [∀ i, AddCommGroup (A i)]
    [∀ i, Module K (A i)] : Coeff ((i : I) → A i) ≃ₗ[K] ((i : I) → Coeff (A i)) := by
  classical
  let f : Coeff ((i : I) → A i) →ₗ[K] ((i : I) → Coeff (A i)) :=
    LinearMap.pi fun i => Finsupp.mapRange.linearMap (LinearMap.proj i)
  apply LinearEquiv.ofBijective f
  constructor
  · intro a b h
    ext n i
    exact DFunLike.congr_fun (congrFun h i) n
  · intro w
    let S := Finset.univ.biUnion fun i => (w i).support
    let a : Coeff ((i : I) → A i) := Finsupp.onFinset S (fun n i => w i n) (by
      intro n h
      by_contra hn
      apply h
      funext i
      exact Finsupp.notMem_support_iff.mp (fun ht => hn (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,ht⟩)))
    exact ⟨a,funext fun i => Finsupp.ext fun n => rfl⟩

private def piPairs {I : Type*} (A B : I → Type*) [∀ i, AddCommGroup (A i)]
    [∀ i, AddCommGroup (B i)] [∀ i, Module K (A i)] [∀ i, Module K (B i)] :
    (((i : I) → A i) × ((i : I) → B i)) ≃ₗ[K] ((i : I) → A i × B i) where
  toFun z i := (z.1 i,z.2 i)
  invFun w := (fun i => (w i).1,fun i => (w i).2)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def pairSum {I J : Type*} (A : I ⊕ J → Type*) [∀ i, AddCommGroup (A i)]
    [∀ i, Module K (A i)] : (((i : I) → A (.inl i)) × ((i : J) → A (.inr i))) ≃ₗ[K]
      ((i : I ⊕ J) → A i) where
  toFun z i := match i with | .inl i => z.1 i | .inr j => z.2 j
  invFun w := (fun i => w (.inl i), fun j => w (.inr j))
  left_inv _ := rfl
  right_inv w := funext fun i => by cases i <;> rfl
  map_add' a b := funext fun i => by cases i <;> rfl
  map_smul' k a := funext fun i => by cases i <;> rfl

/-- Unique expansion in regular forms on all coordinate intersections. The
right-hand side is a finite product, hence also the direct sum over strata. -/
def expand (C : CoeffComplex.{u,v} K) : (m : ℕ) → (j : ℤ) → (C.logChart m).X j ≃ₗ[K]
    ((s : Index m) → (stratum C m s).X j)
  | 0, j =>
    { toFun := fun a _ => a
      invFun := fun a => a PUnit.unit
      left_inv := fun _ => rfl
      right_inv := fun a => funext fun s => by cases s; rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  | m+1, j => by
    let a := (Finsupp.mapRange.linearEquiv (α := ℕ) (expand C m (j+1))).trans
      (polyPi (K:=K) (fun s => (stratum C m s).forms (j+1)))
    let b := (Finsupp.mapRange.linearEquiv (α := ℕ) (expand C m j)).trans
      (polyPi (K:=K) (fun s => (stratum C m s).forms j))
    let e := (a.prodCongr b).trans (piPairs _ _)
    exact (singleSplit (C.logChart m) j).trans ((e.prodCongr (expand C m j)).trans
      (pairSum (K:=K) (fun s : Index m ⊕ Index m => (stratum C (m+1) s).forms j)))

@[simp] theorem expand_keep_tangent (C : CoeffComplex.{u,v} K) (m : ℕ) (j : ℤ)
    (a : (C.logChart (m+1)).X j) (s : Index m) (n : ℕ) :
    (expand C (m+1) j a (.inl s)).1 n = expand C m (j+1) (a.1 n) s := rfl

@[simp] theorem expand_keep_normal (C : CoeffComplex.{u,v} K) (m : ℕ) (j : ℤ)
    (a : (C.logChart (m+1)).X j) (s : Index m) (n : ℕ) :
    (expand C (m+1) j a (.inl s)).2 n = expand C m j (a.2 (n+1)) s := rfl

@[simp] theorem expand_residue (C : CoeffComplex.{u,v} K) (m : ℕ) (j : ℤ)
    (a : (C.logChart (m+1)).X j) (s : Index m) :
    expand C (m+1) j a (.inr s) = expand C m j (a.2 0) s := rfl

/-- The regular stratum differentials, with the sign for a leftmost
normal differential, are exactly the components of the logarithmic differential. -/
theorem expand_d (C : CoeffComplex.{u,v} K) (m : ℕ) (j : ℤ)
    (a : (C.logChart m).X j) (s : Index m) :
    expand C m (j+1) ((C.logChart m).d j a) s =
      (stratum C m s).d j (expand C m j a s) := by
  induction m generalizing j with
  | zero => rfl
  | succ m ih =>
    cases s with
    | inl s =>
      apply Prod.ext
      · ext n
        exact ih (j+1) (a.1 n) s
      · ext n
        change expand C m (j+1) ((n+1) • a.1 (n+1) - (C.logChart m).d j (a.2 (n+1))) s =
          (n+1) • expand C m (j+1) (a.1 (n+1)) s - (stratum C m s).d j (expand C m j (a.2 (n+1)) s)
        rw [map_sub, map_nsmul]
        exact congrArg (_ - ·) (ih j _ s)
    | inr s =>
      change expand C m (j+1) (0 • a.1 0 - (C.logChart m).d j (a.2 0)) s =
        -(stratum C m s).d j (expand C m j (a.2 0) s)
      simp only [zero_nsmul, zero_sub, map_neg, Pi.neg_apply, ih]

/-- All iterated residues commute with the parameter connection fixing the
split coordinates. -/
theorem expand_horizontal (C : CoeffComplex.{u,v} K) (m : ℕ) (j : ℤ)
    (a : (C.logChart m).X j) (s : Index m) :
    expand C m j (((C.logChart m).nabla j).deriv a) s =
      ((stratum C m s).nabla j).deriv (expand C m j a s) := by
  induction m generalizing j with
  | zero => rfl
  | succ m ih =>
    cases s with
    | inl s =>
      apply Prod.ext
      · ext n; exact ih (j+1) (a.1 n) s
      · ext n; exact ih j (a.2 (n+1)) s
    | inr s => exact ih j (a.2 0) s

/-- Count genuine normal poles in the polynomial coefficient expansion. A
positive power multiplying dlog(t) supplies a regular dt, while its constant
coefficient costs one unit of the residue weight. -/
def poleBound (C : CoeffComplex.{u,v} K) :
    (m : ℕ) → ℤ → (j : ℤ) → (C.logChart m).X j → Prop
  | 0, w, _, a => w < 0 → a = 0
  | m+1, w, j, a =>
      (∀ n, poleBound C m w (j+1) (a.1 n)) ∧
      (∀ n, poleBound C m w j (a.2 (n+1))) ∧ poleBound C m (w-1) j (a.2 0)

/-- The coefficient pole bound is equivalent to vanishing of all residue
components of larger codimension. -/
theorem poleBound_iff (C : CoeffComplex.{u,v} K) (m : ℕ) (w j : ℤ)
    (a : (C.logChart m).X j) :
    poleBound C m w j a ↔ ∀ s : Index m, w < (codimension m s : ℤ) → expand C m j a s = 0 := by
  induction m generalizing w j with
  | zero =>
    change (w < 0 → a = 0) ↔ ∀ s : PUnit, w < (0 : ℕ) → a = 0
    exact ⟨fun h _ => h, fun h => h PUnit.unit⟩
  | succ m ih =>
    constructor
    · rintro ⟨ht,hn,hr⟩ (s | s) hs
      · apply Prod.ext
        · ext n; exact (ih _ _ _).mp (ht n) s hs
        · ext n; exact (ih _ _ _).mp (hn n) s hs
      · apply (ih _ _ _).mp hr s
        change w < ((codimension m s+1 : ℕ) : ℤ) at hs
        omega
    · intro h
      refine ⟨fun n => (ih _ _ _).mpr (fun s hs => ?_),
        fun n => (ih _ _ _).mpr (fun s hs => ?_), (ih _ _ _).mpr (fun s hs => ?_)⟩
      · exact congrArg (fun z : (stratum C (m+1) (.inl s)).X j => z.1 n) (h (.inl s) hs)
      · exact congrArg (fun z : (stratum C (m+1) (.inl s)).X j => z.2 n) (h (.inl s) hs)
      · apply h (.inr s)
        change w < ((codimension m s + 1 : ℕ) : ℤ)
        omega

/-- The pole-weight filtration of the split logarithmic complex. -/
def weight (C : CoeffComplex.{u,v} K) (m : ℕ) (w j : ℤ) :
    Submodule K ((C.logChart m).X j) where
  carrier := {a | ∀ s, w < (codimension m s : ℤ) → expand C m j a s = 0}
  zero_mem' := by intro s _; rw [map_zero]; rfl
  add_mem' := by
    intro a b ha hb s hs
    rw [map_add, Pi.add_apply, ha s hs, hb s hs, add_zero]
  smul_mem' := by
    intro k a ha s hs
    rw [map_smul, Pi.smul_apply, ha s hs, smul_zero]

theorem mem_weight_iff (C : CoeffComplex.{u,v} K) (m : ℕ) (w j : ℤ)
    (a : (C.logChart m).X j) : a ∈ weight C m w j ↔ poleBound C m w j a :=
  (poleBound_iff C m w j a).symm

theorem weight_mono (C : CoeffComplex.{u,v} K) (m : ℕ) {w v : ℤ} (h : w ≤ v) (j : ℤ) :
    weight C m w j ≤ weight C m v j := fun _ ha s hs => ha s (lt_of_le_of_lt h hs)

theorem weight_d (C : CoeffComplex.{u,v} K) (m : ℕ) (w j : ℤ)
    {a : (C.logChart m).X j} (ha : a ∈ weight C m w j) :
    (C.logChart m).d j a ∈ weight C m w (j+1) := by
  intro s hs
  rw [expand_d, ha s hs, map_zero]

theorem weight_horizontal (C : CoeffComplex.{u,v} K) (m : ℕ) (w j : ℤ)
    {a : (C.logChart m).X j} (ha : a ∈ weight C m w j) :
    ((C.logChart m).nabla j).deriv a ∈ weight C m w j := by
  intro s hs
  rw [expand_horizontal, ha s hs, map_zero]

/-- Intersections of the designated codimension. -/
abbrev Level (m : ℕ) (w : ℕ) := {s : Index m // codimension m s = w}

/-- The target of all iterated residues of a given order. -/
abbrev LevelForms (C : CoeffComplex.{u,v} K) (m w : ℕ) (j : ℤ) :=
  (s : Level m w) → (stratum C m s.1).forms j

def residueMap (C : CoeffComplex.{u,v} K) (m w : ℕ) (j : ℤ) :
    weight C m w j →ₗ[K] LevelForms C m w j :=
  LinearMap.pi fun s => ((LinearMap.proj s.val).comp (expand C m j).toLinearMap).comp
    (weight C m w j).subtype

theorem residueMap_surjective (C : CoeffComplex.{u,v} K) (m w : ℕ) (j : ℤ) :
    Function.Surjective (residueMap C m w j) := by
  classical
  intro a
  let b (s : Index m) : (stratum C m s).X j := if h : codimension m s = w then a ⟨s,h⟩ else 0
  let x := (expand C m j).symm b
  have e : expand C m j x = b := (expand C m j).apply_symm_apply b
  refine ⟨⟨x, fun s hs => ?_⟩, ?_⟩
  · rw [e]
    exact dif_neg (by omega)
  · funext s
    change expand C m j x s.1 = _
    rw [e]
    exact dif_pos s.2

theorem residueMap_kernel (C : CoeffComplex.{u,v} K) (m w : ℕ) (j : ℤ) :
    (residueMap C m w j).ker =
      (weight C m ((w:ℤ)-1) j).comap (weight C m w j).subtype := by
  ext a
  constructor
  · intro hz s hs
    by_cases h : codimension m s = w
    · exact congrFun hz ⟨s,h⟩
    · exact a.2 s (by omega)
  · intro h
    funext s
    exact h s.1 (by have := s.2; omega)

/-- The quotient of successive pole weights on this split chart. -/
abbrev Graded (C : CoeffComplex.{u,v} K) (m w : ℕ) (j : ℤ) :=
  (weight C m w j) ⧸ (weight C m ((w:ℤ)-1) j).comap (weight C m w j).subtype

/-- Iterated residues identify the weight-w graded piece with the finite
sum of regular forms on the coordinate intersections of codimension w. -/
def gradedResidueEquiv (C : CoeffComplex.{u,v} K) (m w : ℕ) (j : ℤ) :
    Graded C m w j ≃ₗ[K] LevelForms C m w j :=
  (Submodule.quotEquivOfEq _ _ (residueMap_kernel C m w j).symm).trans
    ((residueMap C m w j).quotKerEquivOfSurjective (residueMap_surjective C m w j))

@[simp] theorem gradedResidueEquiv_mk (C : CoeffComplex.{u,v} K) (m w : ℕ) (j : ℤ)
    (a : weight C m (w:ℤ) j) (s : Level m w) :
    gradedResidueEquiv C m w j (Submodule.Quotient.mk a) s = expand C m j a.1 s.1 := rfl

/-- The differential restricted to a pole-weight subspace. -/
def filteredD (C : CoeffComplex.{u,v} K) (m : ℕ) (w j : ℤ) :
    weight C m w j →ₗ[K] weight C m w (j+1) :=
  (((C.logChart m).d j).comp (weight C m w j).subtype).codRestrict _ (fun a => weight_d C m w j a.2)

/-- The differential induced by the logarithmic de Rham differential. -/
def gradedD (C : CoeffComplex.{u,v} K) (m w : ℕ) (j : ℤ) : Graded C m w j →ₗ[K] Graded C m w (j+1) :=
  ((weight C m ((w:ℤ)-1) j).comap (weight C m w j).subtype).mapQ _
    (filteredD C m w j) (fun _ ha => weight_d C m ((w:ℤ)-1) j ha)

/-- On the quotient, the differential on each residue component is the
signed regular differential of that stratum. -/
theorem gradedResidueEquiv_d (C : CoeffComplex.{u,v} K) (m w : ℕ) (j : ℤ)
    (a : Graded C m w j) (s : Level m w) :
    gradedResidueEquiv C m w (j+1) (gradedD C m w j a) s =
      (stratum C m s.1).d j (gradedResidueEquiv C m w j a s) := by
  obtain ⟨b,rfl⟩ := Submodule.Quotient.mk_surjective _ a
  exact expand_d C m j b.1 s.1

/-- Connection induced by parameter differentiation on the weight quotient. -/
def gradedConnection (C : CoeffComplex.{u,v} K) (m w : ℕ) (j : ℤ) : Connection K (Graded C m w j) :=
  let D := ((C.logChart m).nabla j).restrict (weight C m w j)
    (fun _ h => weight_horizontal C m w j h)
  D.quotient _ (fun _ h => weight_horizontal C m ((w:ℤ)-1) j h)

theorem gradedResidueEquiv_horizontal (C : CoeffComplex.{u,v} K) (m w : ℕ) (j : ℤ)
    (a : Graded C m w j) (s : Level m w) :
    gradedResidueEquiv C m w j ((gradedConnection C m w j).deriv a) s =
      ((stratum C m s.1).nabla j).deriv (gradedResidueEquiv C m w j a s) := by
  obtain ⟨b,rfl⟩ := Submodule.Quotient.mk_surjective _ a
  exact expand_horizontal C m j b.1 s.1

/-- The ordinary polynomial de Rham complex in t additional coordinates. -/
def regularChart (C : CoeffComplex.{u,v} K) : ℕ → CoeffComplex.{u,v} K
  | 0 => C
  | m+1 => regular (regularChart C m)

/-- Number of coordinates on the intersection that remain free. -/
def freeCount : (m : ℕ) → Index m → ℕ
  | 0, _ => 0
  | m+1, .inl s => freeCount m s+1
  | m+1, .inr s => freeCount m s

theorem freeCount_add_codimension (m : ℕ) (s : Index m) :
    freeCount m s + codimension m s = m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    cases s with
    | inl s => change (freeCount m s+1)+codimension m s=m+1; have := ih s; omega
    | inr s => change freeCount m s+(codimension m s+1)=m+1; have := ih s; omega

private def signEquiv (K : Type u) [Field K] (M : Type v) [AddCommGroup M] [Module K M] :
    ℕ → M ≃ₗ[K] M
  | 0 => LinearEquiv.refl K _
  | w+1 => (signEquiv K M w).trans (LinearEquiv.neg K)

omit [Differential K] in
private theorem signEquiv_apply (M : Type v) [AddCommGroup M] [Module K M] (w : ℕ) (x : M) :
    signEquiv K M w x = (-1:ℤ)^w • x := by
  induction w with
  | zero => simp [signEquiv]
  | succ w ih =>
    change -(signEquiv K M w x) = _
    rw [ih, pow_succ, mul_neg_one, neg_smul]

/-- Order the residue differentials first. Moving them past an unremoved
normal one-form gives the sign in the second coefficient of the regular branch. -/
def normalize (C : CoeffComplex.{u,v} K) : (m : ℕ) → (s : Index m) → (j : ℤ) →
    (stratum C m s).X j ≃ₗ[K] (regularChart C (freeCount m s)).X j
  | 0, _, _ => LinearEquiv.refl K _
  | m+1, .inr s, j => normalize C m s j
  | m+1, .inl s, j =>
    (Finsupp.mapRange.linearEquiv (α:=ℕ) (normalize C m s (j+1))).prodCongr
      (Finsupp.mapRange.linearEquiv ((normalize C m s j).trans (signEquiv K _ (codimension m s))))

private theorem normalize_tangent (C : CoeffComplex.{u,v} K) (m : ℕ) (s : Index m) (j : ℤ)
    (a : (stratum C (m+1) (.inl s)).X j) (n : ℕ) :
    (normalize C (m+1) (.inl s) j a).1 n = normalize C m s (j+1) (a.1 n) := rfl

private theorem normalize_normal (C : CoeffComplex.{u,v} K) (m : ℕ) (s : Index m) (j : ℤ)
    (a : (stratum C (m+1) (.inl s)).X j) (n : ℕ) :
    (normalize C (m+1) (.inl s) j a).2 n = (-1:ℤ)^(codimension m s) • normalize C m s j (a.2 n) :=
  signEquiv_apply _ _ _

/-- The differential on a codimension-w intersection is (-1)^w times its
usual regular de Rham differential after ordering all residue factors first. -/
theorem normalize_d (C : CoeffComplex.{u,v} K) (m : ℕ) (s : Index m) (j : ℤ)
    (a : (stratum C m s).X j) :
    normalize C m s (j+1) ((stratum C m s).d j a) =
      (-1:ℤ)^(codimension m s) • (regularChart C (freeCount m s)).d j (normalize C m s j a) := by
  induction m generalizing j with
  | zero => change C.d j a = (-1:ℤ)^0 • C.d j a; rw [pow_zero, one_smul]
  | succ m ih =>
    cases s with
    | inr s =>
      change normalize C m s (j+1) (- (stratum C m s).d j a) =
        (-1:ℤ)^(codimension m s+1) • (regularChart C (freeCount m s)).d j (normalize C m s j a)
      rw [map_neg, ih, pow_succ, mul_neg_one, neg_smul]
    | inl s =>
      apply Prod.ext
      · ext n
        rw [normalize_tangent]
        exact ih s (j+1) (a.1 n)
      · ext n
        rw [normalize_normal]
        let k : ℤ := (-1)^(codimension m s)
        change k • normalize C m s (j+1)
          ((n+1) • a.1 (n+1) - (stratum C m s).d j (a.2 n)) =
          k • ((n+1) • (normalize C (m+1) (.inl s) j a).1 (n+1) -
            (regularChart C (freeCount m s)).d j ((normalize C (m+1) (.inl s) j a).2 n))
        rw [map_sub, map_nsmul, ih, normalize_tangent, normalize_normal, map_zsmul]

theorem normalize_horizontal (C : CoeffComplex.{u,v} K) (m : ℕ) (s : Index m) (j : ℤ)
    (a : (stratum C m s).X j) :
    normalize C m s j (((stratum C m s).nabla j).deriv a) =
      ((regularChart C (freeCount m s)).nabla j).deriv (normalize C m s j a) := by
  induction m generalizing j with
  | zero => rfl
  | succ m ih =>
    cases s with
    | inr s => exact ih s j a
    | inl s =>
      apply Prod.ext
      · ext n; exact ih s (j+1) (a.1 n)
      · ext n
        rw [normalize_normal]
        change (-1:ℤ)^codimension m s • normalize C m s j (((stratum C m s).nabla j).deriv (a.2 n)) =
          ((regularChart C (freeCount m s)).nabla j).deriv ((normalize C (m+1) (.inl s) j a).2 n)
        rw [ih, normalize_normal, map_zsmul]

/-- Poincaré residue on the split chart, with the target in its ordinary
regular-coordinate frame. -/
def iteratedResidue (C : CoeffComplex.{u,v} K) (m w : ℕ) (j : ℤ) : Graded C m w j ≃ₗ[K]
    ((s : Level m w) → (regularChart C (freeCount m s.1)).forms j) :=
  (gradedResidueEquiv C m w j).trans (LinearEquiv.piCongrRight (fun s => normalize C m s.1 j))

theorem iteratedResidue_d (C : CoeffComplex.{u,v} K) (m w : ℕ) (j : ℤ)
    (a : Graded C m w j) (s : Level m w) :
    iteratedResidue C m w (j+1) (gradedD C m w j a) s =
      (-1:ℤ)^w • (regularChart C (freeCount m s.1)).d j (iteratedResidue C m w j a s) := by
  change normalize _ _ _ _ (gradedResidueEquiv _ _ _ _ _ _) = _
  rw [gradedResidueEquiv_d, normalize_d, s.2]
  rfl

theorem iteratedResidue_horizontal (C : CoeffComplex.{u,v} K) (m w : ℕ) (j : ℤ)
    (a : Graded C m w j) (s : Level m w) :
    iteratedResidue C m w j ((gradedConnection C m w j).deriv a) s =
      ((regularChart C (freeCount m s.1)).nabla j).deriv (iteratedResidue C m w j a s) := by
  change normalize _ _ _ _ (gradedResidueEquiv _ _ _ _ _ _) = _
  rw [gradedResidueEquiv_horizontal, normalize_horizontal]
  rfl

end
end BinomialPowerSums.ProductLogResidue.Iterated.Strata
