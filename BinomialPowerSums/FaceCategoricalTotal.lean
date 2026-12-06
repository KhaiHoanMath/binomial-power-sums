import BinomialPowerSums.FaceCohomologyConnection
import BinomialPowerSums.ModuleCatQuasiIsoCriteria
import Mathlib.Algebra.Homology.QuasiIso

/-! # Finite diagonals and the categorical closed-face total

The bidegrees on a fixed diagonal form a finite coproduct in the category
of vector spaces. We construct the comparison by its summand inclusions.
On bidegree `(p, q)` the categorical total differential is the horizontal
differential plus `(-1)^p` times the vertical differential. This identifies
the two complexes and their inclusions of relative forms. Since the augmented
closed-face rows are exact, inclusion gives a quasi-isomorphism from the
relative de Rham complex to this categorical total.
-/

namespace BinomialPowerSums.FaceStratumCech

open CategoryTheory RelativeTopDeRham

noncomputable section
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

variable {K : Type*} [Field K] {t c : ℕ} (B : MvPolynomial (Index t c) K)
variable {T : Type*} [AddCommGroup T] [Module K T]

private def descDiagonal (N : ℕ) (m : ∀ p q, p + q = N → Cochain B p q →ₗ[K] T) :
    (n q : ℕ) → n + q = N → FaceDiag B n q →ₗ[K] T
  | 0, q, h => m 0 q h
  | n + 1, q, h => (m (n + 1) q h).coprod (descDiagonal N m n (q + 1) (by omega))

private def summand : (n q p j : ℕ) → p + j = n + q → q ≤ j → Cochain B p j →ₗ[K] FaceDiag B n q
  | 0, q, p, j, h, hj => by
    have he : p = 0 := by omega
    have he' : j = q := by omega
    subst p j
    exact LinearMap.id
  | n + 1, q, p, j, h, hj => if he : j = q then by
      have he' : p = n + 1 := by omega
      subst p j
      exact LinearMap.inl K _ _
    else (LinearMap.inr K _ _).comp (summand n (q + 1) p j (by omega) (by omega))

private theorem descDiagonal_summand (N : ℕ) (m : ∀ p q, p + q = N → Cochain B p q →ₗ[K] T)
    (n q : ℕ) (hn : n + q = N) (p j : ℕ) (h : p + j = n + q) (hj : q ≤ j) (x : Cochain B p j) :
    descDiagonal B N m n q hn (summand B n q p j h hj x) = m p j (h.trans hn) x := by
  induction n generalizing q with
  | zero =>
    have he : p = 0 := by omega
    have he' : j = q := by omega
    subst p j
    rfl
  | succ n ih =>
    by_cases e : j = q
    · have he : p = n + 1 := by omega
      subst p j
      simp only [descDiagonal, summand]
      change m (n + 1) q hn x + descDiagonal B N m n (q + 1) _ 0 = _
      rw [map_zero, add_zero]
    · simp only [descDiagonal, summand, dif_neg e]
      change m (n + 1) q hn 0 + descDiagonal B N m n (q + 1) _ (summand B n (q + 1) p j _ _ x) = _
      rw [map_zero, zero_add]
      exact ih (q + 1) (by omega) (by omega) (by omega)

private theorem summand_ext (n q : ℕ) (f g : FaceDiag B n q →ₗ[K] T)
    (h : ∀ p j (e : p + j = n + q) (hj : q ≤ j) (x : Cochain B p j),
      f (summand B n q p j e hj x) = g (summand B n q p j e hj x)) : f = g := by
  induction n generalizing q with
  | zero => exact LinearMap.ext (h 0 q rfl (le_refl _))
  | succ n ih =>
    have ht : f.comp (LinearMap.inr K _ _) = g.comp (LinearMap.inr K _ _) := by
      apply ih (q + 1)
      intro p j e hj x
      have h' := h p j (by omega) (by omega) x
      simp only [summand, dif_neg (show j ≠ q by omega)] at h'
      exact h'
    have hh (x : Cochain B (n + 1) q) : f (x, 0) = g (x, 0) := by
      have he := h (n + 1) q rfl (le_refl _) x
      simp only [summand] at he
      exact he
    apply LinearMap.ext
    rintro ⟨x, y⟩
    have hy := LinearMap.congr_fun ht y
    change f (0, y) = g (0, y) at hy
    rw [show (x, y) = (x, 0) + (0, y) by simp, map_add, map_add, hh, hy]

private abbrev S := ComplexShape.up ℕ

private def toCat (n q N : ℕ) (hn : n + q = N) : FaceDiag B n q →ₗ[K] (total B).X N :=
  descDiagonal B N (fun p j h => (HomologicalComplex₂.ιTotal (doubleComplex B) S p j N h).hom) n q hn

private theorem toCat_summand (n q N : ℕ) (hn : n + q = N) (p j : ℕ)
    (h : p + j = n + q) (hj : q ≤ j) (x : Cochain B p j) :
    toCat B n q N hn (summand B n q p j h hj x) = HomologicalComplex₂.ιTotal (doubleComplex B) S p j N (h.trans hn) x :=
  descDiagonal_summand B N (fun p j h => (HomologicalComplex₂.ιTotal (doubleComplex B) S p j N h).hom)
    n q hn p j h hj x

private def fromCat (n : ℕ) : (total B).X n ⟶ ModuleCat.of K (FaceDiag B n 0) :=
  HomologicalComplex₂.totalDesc (doubleComplex B) (fun p j h =>
    ModuleCat.ofHom (summand B n 0 p j (h.trans (Nat.add_zero n).symm) (Nat.zero_le _)))

private theorem fromCat_ι (n p j : ℕ) (h : p + j = n) (x : Cochain B p j) :
    fromCat B n (HomologicalComplex₂.ιTotal (doubleComplex B) S p j n h x) =
      summand B n 0 p j (h.trans (Nat.add_zero n).symm) (Nat.zero_le _) x :=
  congrArg (fun f : ModuleCat.of K (Cochain B p j) ⟶ ModuleCat.of K (FaceDiag B n 0) => f x)
    (HomologicalComplex₂.ι_totalDesc (doubleComplex B) _ p j h)

/-- The degreewise linear equivalence between the coproduct total and its
finite product of bidegree summands. -/
private def diagObjectIso (n : ℕ) : ModuleCat.of K (FaceDiag B n 0) ≅ (total B).X n where
  hom := ModuleCat.ofHom (toCat B n 0 n (Nat.add_zero n))
  inv := fromCat B n
  hom_inv_id := by
    apply ModuleCat.hom_ext
    apply summand_ext B n 0
    intro p j h hj x
    change fromCat B n (toCat B n 0 n _ (summand B n 0 p j h hj x)) = _
    rw [toCat_summand, fromCat_ι]
    rfl
  inv_hom_id := by
    apply HomologicalComplex₂.total.hom_ext
    intro p j h
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change toCat B n 0 n _ (fromCat B n (HomologicalComplex₂.ιTotal (doubleComplex B) S p j n h x)) = _
    rw [fromCat_ι, toCat_summand]
    rfl

private abbrev summandToTotal (p j N : ℕ) (h : p + j = N) :
    ModuleCat.of K (Cochain B p j) ⟶ (total B).X N :=
  HomologicalComplex₂.ιTotal (doubleComplex B) S p j N h

private theorem d_summandToTotal (p j N : ℕ) (h : p + j = N) (x : Cochain B p j) :
    (total B).d N (N + 1) (summandToTotal B p j N h x) =
      summandToTotal B (p + 1) j (N + 1) (by omega) (δ B p j x) +
        summandToTotal B p (j + 1) (N + 1) (by omega) (((-1 : ℤ)^p) • vert B p j x) := by
  let C := doubleComplex B
  have hc : summandToTotal B p j N h ≫ (total B).d N (N + 1) =
      (C.d p (p + 1)).f j ≫ summandToTotal B (p + 1) j (N + 1) (by omega) +
        ((-1 : ℤˣ)^p) • ((C.X p).d j (j + 1) ≫ summandToTotal B p (j + 1) (N + 1) (by omega)) := by
    change HomologicalComplex₂.ιTotal C S p j N h ≫
      (HomologicalComplex₂.D₁ C S N (N + 1) + HomologicalComplex₂.D₂ C S N (N + 1)) = _
    rw [Preadditive.comp_add, HomologicalComplex₂.ι_D₁, HomologicalComplex₂.ι_D₂,
      HomologicalComplex₂.d₁_eq C S (i₁' := p + 1) rfl j (N + 1) (by change p + 1 + j = N + 1; omega),
      HomologicalComplex₂.d₂_eq C S p (i₂' := j + 1) rfl (N + 1) (by change p + (j + 1) = N + 1; omega)]
    change (1 : ℤˣ) • _ + _ = _ + _
    rw [one_smul]
    rfl
  have he := congrArg (fun g : ModuleCat.of K (Cochain B p j) ⟶ (total B).X (N + 1) => g x) hc
  rw [map_zsmul]
  change _ = _ + ((-1 : ℤ)^p) • _
  change (total B).d N (N + 1) (summandToTotal B p j N h x) =
      summandToTotal B (p + 1) j (N + 1) _ ((C.d p (p + 1)).f j x) +
      ((-1 : ℤˣ)^p) • (summandToTotal B p (j + 1) (N + 1) _ ((C.X p).d j (j + 1) x)) at he
  have hh : (C.d p (p + 1)).f j = ModuleCat.ofHom (δ B p j) := by
    simp only [C, doubleComplex, CochainComplex.of_d, columnMap]
  have hv : (C.X p).d j (j + 1) = ModuleCat.ofHom (vert B p j) := by
    simp only [C, doubleComplex, column, CochainComplex.of_d]
  rw [hh, hv] at he
  change (total B).d N (N + 1) (summandToTotal B p j N h x) =
    summandToTotal B (p + 1) j (N + 1) _ (δ B p j x) + ((-1 : ℤˣ)^p) •
    (summandToTotal B p (j + 1) (N + 1) _ (vert B p j x)) at he
  simpa only [Units.smul_def, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one] using he

private theorem toCat_top (n q N : ℕ) (hn : n + q = N) (x : Cochain B n q) :
    toCat B n q N hn (CechTotal.top (Cochain B) n q x) = summandToTotal B n q N hn x := by
  have hs : summand B n q n q rfl (le_refl _) x = CechTotal.top (Cochain B) n q x := by
    cases n
    · rfl
    · simp only [summand]; rfl
  rw [← hs]
  exact toCat_summand ..

private theorem toCat_pair (n q N : ℕ) (hn : n + 1 + q = N) (x : Cochain B (n + 1) q)
    (y : FaceDiag B n (q + 1)) :
    toCat B (n + 1) q N hn (x, y) = summandToTotal B (n + 1) q N hn x + toCat B n (q + 1) N (by omega) y := rfl

private theorem toCat_d (n q N : ℕ) (hn : n + q = N) (x : FaceDiag B n q) :
    toCat B (n + 1) q (N + 1) (by omega) (faceLinearD B n q x) = (total B).d N (N + 1) (toCat B n q N hn x) := by
  induction n generalizing q N with
  | zero =>
    change toCat B 1 q (N + 1) _ (δ B 0 q x, ((-1 : ℤ)^0) • vert B 0 q x) = (total B).d N (N + 1) (summandToTotal B 0 q N hn x)
    rw [toCat_pair, d_summandToTotal]
    rfl
  | succ n ih =>
    obtain ⟨x, y⟩ := x
    change toCat B (n + 2) q (N + 1) _ (δ B (n + 1) q x,
      CechTotal.top (Cochain B) (n + 1) (q + 1) (((-1 : ℤ)^(n + 1)) • vert B (n + 1) q x) +
      faceLinearD B n (q + 1) y) = _
    rw [toCat_pair, map_add, toCat_top, ih _ N (by omega), toCat_pair, map_add, d_summandToTotal]
    abel

/-- The finite signed diagonal model, bundled as a cochain complex. -/
def diagonalComplex : CochainComplex (ModuleCat K) ℕ :=
  CochainComplex.of (fun n => ModuleCat.of K (FaceDiag B n 0)) (fun n => ModuleCat.ofHom (faceLinearD B n 0))
    (fun n => by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      apply (diagObjectIso B (n + 2)).toLinearEquiv.injective
      change toCat B (n + 2) 0 (n + 2) _ (faceLinearD B (n + 1) 0 (faceLinearD B n 0 x)) = toCat B (n + 2) 0 (n + 2) _ 0
      rw [map_zero, toCat_d B (n + 1) 0 (n + 1) (Nat.add_zero _),
        toCat_d B n 0 n (Nat.add_zero _)]
      exact congrArg (fun f : (total B).X n ⟶ (total B).X (n + 2) => f (toCat B n 0 n (Nat.add_zero _) x))
        ((total B).d_comp_d n (n + 1) (n + 2)))

/-- The signed finite diagonals compute the categorical coproduct total of the
closed-face de Rham bicomplex, with each bidegree mapped by its coproduct inclusion. -/
def diagonalTotalIso : diagonalComplex B ≅ total B :=
  HomologicalComplex.Hom.isoOfComponents (diagObjectIso B) (fun i j h => by
    rcases h with rfl
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    simp only [diagonalComplex, CochainComplex.of_d]
    exact (toCat_d B i 0 i (Nat.add_zero _) x).symm)

/-- The finite comparison sends the relative form to the zeroth Čech summand.
The summand is included into the coproduct by precisely its categorical inclusion. -/
private theorem toCat_includeLast (n q : ℕ) (a : AffineRelativeForms B (lastDegree n q)) :
    toCat B n q (lastDegree n q) (by rw [lastDegree_eq]; omega) (includeLastLinear B n q a) =
      summandToTotal B 0 (lastDegree n q) (lastDegree n q) (Nat.zero_add _) (relativeToZero B (lastDegree n q) a) := by
  induction n generalizing q with
  | zero => rfl
  | succ n ih =>
    change toCat B (n + 1) q (lastDegree n (q + 1)) _ (0, includeLastLinear B n (q + 1) a) = _
    rw [toCat_pair, map_zero, zero_add, ih]
    rfl

/-- Transport a relative form along equality of exterior degrees. -/
def castForm {k l : ℕ} (h : k = l) (a : AffineRelativeForms B k) : AffineRelativeForms B l :=
  h ▸ a

private theorem toCat_include_relative (n q N : ℕ) (h : lastDegree n q = N)
    (a : AffineRelativeForms B N) :
    toCat B n q N (by rw [lastDegree_eq] at h; omega) (includeLastLinear B n q (castForm B h.symm a)) =
      summandToTotal B 0 N N (Nat.zero_add _) (relativeToZero B N a) := by
  subst N
  exact toCat_includeLast B n q a

/-- Under the canonical chain isomorphism, inclusion in the finite diagonal
is the morphism from the original relative complex to the categorical total. -/
theorem diagonalTotalIso_relative (n : ℕ) (a : AffineRelativeForms B n) :
    (diagonalTotalIso B).hom.f n (includeLastLinear B n 0
      (castForm B (by simp [lastDegree_eq]) a)) = (relativeToTotal B).f n a :=
  toCat_include_relative B n 0 n (by simp [lastDegree_eq]) a

/-! ## The quasi-isomorphism from relative forms

Reindexing the last summand leaves the relative complex unchanged up to
chain isomorphism. A positive-degree total cocycle has a relative representative,
and a relative cocycle that bounds in the total already bounds in the relative
complex. In degree zero the comparison identifies the two kernels directly.
-/

private def lastComplex : CochainComplex (ModuleCat K) ℕ :=
  CochainComplex.of (fun n => ModuleCat.of K (AffineRelativeForms B (lastDegree n 0)))
    (fun n => ModuleCat.ofHom (lastD B n 0)) (fun n => by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      have sq (k q : ℕ) (a : AffineRelativeForms B (lastDegree k q)) :
          lastD B (k + 1) q (lastD B k q a) = 0 := by
        induction k generalizing q with
        | zero => exact affineRelativeD_squared B a
        | succ k ih => exact ih (q + 1) a
      exact sq n 0)

private def lastToDiagonal : lastComplex B ⟶ diagonalComplex B :=
  CochainComplex.ofHom (fun n => ModuleCat.ofHom (includeLastLinear B n 0)) fun n => by
    simp only [lastComplex, diagonalComplex, CochainComplex.of_d]
    exact ModuleCat.hom_ext (LinearMap.ext (faceD_includeLast B n 0))

private theorem lastComplex_d (n : ℕ) : (lastComplex B).d n (n + 1) =
    ModuleCat.ofHom (lastD B n 0) := by
  simp only [lastComplex, CochainComplex.of_d]

private theorem diagonalComplex_d (n : ℕ) : (diagonalComplex B).d n (n + 1) =
    ModuleCat.ofHom (faceLinearD B n 0) := by
  simp only [diagonalComplex, CochainComplex.of_d]

private theorem lastToDiagonal_quasi : QuasiIso (lastToDiagonal B) := by
  constructor
  intro n
  cases n with
  | zero =>
    rw [CochainComplex.quasiIsoAt₀_iff]
    apply BinomialPowerSums.moduleCat_quasiIso_of_cycles
    · intro a _ b hb
      change (diagonalComplex B).d 0 0 b = includeLastLinear B 0 0 a at hb
      rw [(diagonalComplex B).shape 0 0 (by decide)] at hb
      have hf : relativeToZero B 0 a = 0 := hb.symm
      have ea : a = 0 := augH_zero_injective B 0 <| by
        change relativeToZero B 0 a = relativeToZero B 0 0
        rw [hf, map_zero]
      exact ⟨0, by simp [ea]⟩
    · intro z hz
      change (diagonalComplex B).d 0 1 z = 0 at hz
      rw [diagonalComplex_d B 0] at hz
      have e := (relativeFaceDegreeZeroEquiv B 0).surjective ⟨z, hz⟩
      obtain ⟨a, ha⟩ := e
      refine ⟨a.1, ?_, 0, ?_⟩
      · change (lastComplex B).d 0 1 a.1 = 0
        rw [lastComplex_d B 0]
        exact a.2
      · have hh : includeLastLinear B 0 0 a.1 = z := congrArg Subtype.val ha
        rw [map_zero, zero_add]
        exact hh
  | succ n =>
    rw [quasiIsoAt_iff' _ n (n + 1) ((n + 1) + 1) (by simp) (by simp)]
    apply BinomialPowerSums.moduleCat_quasiIso_of_cycles
    · intro a ha b hb
      change (lastComplex B).d (n + 1) ((n + 1) + 1) a = 0 at ha
      change (diagonalComplex B).d n (n + 1) b = includeLastLinear B (n + 1) 0 a at hb
      change ∃ u, (lastComplex B).d n (n + 1) u = a
      rw [lastComplex_d] at ha ⊢
      rw [diagonalComplex_d] at hb
      exact faceD_reflects_boundary B n 0 a ha b hb
    · intro z hz
      change (diagonalComplex B).d (n + 1) ((n + 1) + 1) z = 0 at hz
      rw [diagonalComplex_d] at hz
      obtain ⟨a, ha, b, hb⟩ := faceD_relative_representative B n 0 z hz
      refine ⟨a, ?_, b, ?_⟩
      · change (lastComplex B).d (n + 1) ((n + 1) + 1) a = 0
        rw [lastComplex_d]
        exact ha
      · simp only [HomologicalComplex.shortComplexFunctor']
        rw [diagonalComplex_d B n]
        exact hb

private def relativeLastEquiv {n q m : ℕ} (h : lastDegree n q = m) :
    ModuleCat.of K (AffineRelativeForms B m) ≅ ModuleCat.of K (AffineRelativeForms B (lastDegree n q)) :=
  eqToIso (congrArg (fun k => ModuleCat.of K (AffineRelativeForms B k)) h.symm)

private theorem relativeLastEquiv_comm (n q m : ℕ) (h : lastDegree n q = m) :
    (relativeLastEquiv B h).hom ≫ ModuleCat.ofHom (lastD B n q) =
      ModuleCat.ofHom (affineRelativeD B m) ≫
        (relativeLastEquiv B (n := n + 1) (q := q) (m := m + 1)
          (by rw [lastDegree_eq] at h ⊢; omega)).hom := by
  induction n generalizing q m with
  | zero => change q = m at h; subst m; rfl
  | succ n ih => exact ih (q + 1) m h

private def relativeLastIso : relativeComplex B ≅ lastComplex B :=
  HomologicalComplex.Hom.isoOfComponents (fun n => relativeLastEquiv B
    (n := n) (q := 0) (m := n) (by simp [lastDegree_eq])) (fun i j h => by
      rcases h with rfl
      simp only [relativeComplex, lastComplex, CochainComplex.of_d]
      exact relativeLastEquiv_comm B i 0 i (by simp [lastDegree_eq]))

private theorem relativeLastEquiv_apply (n q m : ℕ) (h : lastDegree n q = m)
    (a : AffineRelativeForms B m) : (relativeLastEquiv B h).hom a = castForm B h.symm a := by
  subst m
  rfl

/-- The affine relative de Rham complex maps quasi-isomorphically to the
categorical closed-face Čech–de Rham total. -/
theorem relativeToTotal_quasiIso : QuasiIso (relativeToTotal B) := by
  have eqmap : (relativeLastIso B).hom ≫ lastToDiagonal B ≫ (diagonalTotalIso B).hom =
      relativeToTotal B := by
    apply HomologicalComplex.hom_ext
    intro n
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    change (diagonalTotalIso B).hom.f n (includeLastLinear B n 0 ((relativeLastEquiv B (n := n) (q := 0) (m := n) (by simp [lastDegree_eq])).hom a)) = _
    rw [relativeLastEquiv_apply]
    exact diagonalTotalIso_relative B n a
  let := lastToDiagonal_quasi B
  rw [← eqmap]
  infer_instance

end
end BinomialPowerSums.FaceStratumCech
