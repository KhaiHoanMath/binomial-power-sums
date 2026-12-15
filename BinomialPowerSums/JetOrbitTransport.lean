import BinomialPowerSums.JetOrbitDepth

/-!
# Changing realizations of relative jet independence

The coefficient family and the tuple of interest can be realized in two
different fields. If both have the same images in a common extension,
the generated coefficient fields have the same image there, so relative
algebraic independence is equivalent. Neither index set needs to be
finite and the coefficient family may contain repetitions.
-/

namespace BinomialPowerSums.CompanionJets

open IntermediateField Set
noncomputable section

variable {K E F T ι κ : Type} [Field K] [Field E] [Field F] [Field T]
  [Algebra K E] [Algebra K F] [Algebra K T]

/-- Simultaneous transport of a coefficient field and a tuple. -/
theorem independent_map_iff (φ : E →ₐ[K] T) (A : IntermediateField K E) (z : κ → E) :
    AlgebraicIndependent A z ↔ AlgebraicIndependent (A.map φ) (φ ∘ z) :=
  (algebraicIndependent_ringHom_iff_of_comp_eq (A.equivMap φ) φ φ.injective rfl).symm

/-- Transport with the coefficient field specified by its generators. -/
theorem independent_adjoin_map_iff (φ : E →ₐ[K] T) (x : ι → E) (z : κ → E) :
    AlgebraicIndependent (adjoin K (range x)) z ↔
      AlgebraicIndependent (adjoin K (range (φ ∘ x))) (φ ∘ z) := by
  rw [independent_map_iff φ,adjoin_map,← Set.range_comp]

/-- Compare arbitrary realizations by matching the two collections in a
common ambient field. The field homomorphisms are automatically injective. -/
theorem independent_adjoin_transport (φ : E →ₐ[K] T) (ψ : F →ₐ[K] T)
    (x : ι → E) (y : ι → F) (z : κ → E) (w : κ → F)
    (hxy : ∀ i, φ (x i) = ψ (y i)) (hzw : ∀ i, φ (z i) = ψ (w i)) :
    AlgebraicIndependent (adjoin K (range x)) z ↔
      AlgebraicIndependent (adjoin K (range y)) w := by
  have hx : φ ∘ x = ψ ∘ y := funext hxy
  have hz : φ ∘ z = ψ ∘ w := funext hzw
  rw [independent_adjoin_map_iff φ,independent_adjoin_map_iff ψ,hx,hz]

/-- Transport along an inclusion of the images of the coefficient fields.
Independence descends from the larger coefficient field. -/
theorem independent_of_map_le (φ : E →ₐ[K] T) (ψ : F →ₐ[K] T)
    {A : IntermediateField K E} {B : IntermediateField K F}
    (h : A.map φ ≤ B.map ψ) (z : κ → E) (w : κ → F)
    (hzw : ∀ i, φ (z i) = ψ (w i)) (hw : AlgebraicIndependent B w) :
    AlgebraicIndependent A z := by
  have hz : φ ∘ z = ψ ∘ w := funext hzw
  rw [independent_map_iff φ,hz]
  let j := IntermediateField.inclusion h
  exact AlgebraicIndependent.of_ringHom_of_comp_eq j (RingHom.id T)
    ((independent_map_iff ψ B w).mp hw) j.injective rfl

private theorem previous_image_eq (φ : E →ₐ[K] T) (ψ : F →ₐ[K] T)
    (x : ι → ℕ → E) (y : ι → ℕ → F) (ord : ι → ℕ) (j : ι)
    (hx : ∀ i, ord i < ord j → ∀ k, φ (x i k) = ψ (y i k)) :
    (previous K x ord j).map φ = (previous K y ord j).map ψ := by
  rw [previous,previous,adjoin_map,adjoin_map]
  congr 1
  ext a
  constructor
  · rintro ⟨_,⟨i,hi,k,rfl⟩,rfl⟩
    exact ⟨_,⟨i,hi,k,rfl⟩,(hx i hi k).symm⟩
  · rintro ⟨_,⟨i,hi,k,rfl⟩,rfl⟩
    exact ⟨_,⟨i,hi,k,rfl⟩,hx i hi k⟩

/-- Matching all earlier rows identifies relative independence even when
the two realizations of the jet sequences live in different fields. -/
theorem independent_previous_transport (φ : E →ₐ[K] T) (ψ : F →ₐ[K] T)
    (x : ι → ℕ → E) (y : ι → ℕ → F) (ord : ι → ℕ) (j : ι)
    (hx : ∀ i, ord i < ord j → ∀ k, φ (x i k) = ψ (y i k))
    (z : κ → E) (w : κ → F) (hzw : ∀ i, φ (z i) = ψ (w i)) :
    AlgebraicIndependent (previous K x ord j) z ↔ AlgebraicIndependent (previous K y ord j) w := by
  have hprev := previous_image_eq φ ψ x y ord j hx
  have hz : φ ∘ z = ψ ∘ w := funext hzw
  rw [independent_map_iff φ,independent_map_iff ψ,hprev,hz]

section Depth

open scoped RatFunc LaurentSeries
local notation "A" => RatFunc ℂ
local notation "L" => LaurentSeries ℂ
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {t : Set Label} {ord : CompanionIndex t → ℕ} {i : CompanionIndex t}

/-- To bound a contribution from above one may work over any subfield
of the actual predecessor field. Additional rows only preserve the bound. -/
theorem relativeDepth_le_of_partial_dependence {s : ℕ}
    {B : IntermediateField A L} (hB : B ≤ previous A derivatives ord i)
    (h : ¬ AlgebraicIndependent B (fun j : Fin (s+1) => derivatives i j.val)) :
    relativeDepth ord i ≤ s := by
  by_contra! hl
  have hi := (le_relativeDepth_iff ord i (s+1)).mp hl
  let j := IntermediateField.inclusion hB
  exact h (AlgebraicIndependent.of_ringHom_of_comp_eq j (RingHom.id L) hi j.injective rfl)

/-- The relative degree decreases when the set of predecessor derivatives
is enlarged. The two label sets and their enumerations need not agree. -/
theorem relativeDepth_antitone {u : Set Label} (o : CompanionIndex u → ℕ) (j : CompanionIndex u)
    (he : derivatives i = derivatives j)
    (hp : previous A derivatives ord i ≤ previous A derivatives o j) :
    relativeDepth o j ≤ relativeDepth ord i := by
  have hi := (le_relativeDepth_iff o j _).mp le_rfl
  apply (le_relativeDepth_iff ord i _).mpr
  rw [he]
  let f := IntermediateField.inclusion hp
  exact AlgebraicIndependent.of_ringHom_of_comp_eq f (RingHom.id L) hi f.injective rfl

end Depth

private theorem element_transport (φ : E →ₐ[K] T) (ψ : F →ₐ[K] T)
    {A : IntermediateField K E} {B : IntermediateField K F}
    (h : A.map φ ≤ B.map ψ) (z : κ → E) (w : κ → F)
    (hzw : ∀ i, φ (z i) = ψ (w i)) (a : E) (ha : a ∈ adjoin A (range z)) :
    ∃ b ∈ adjoin B (range w), φ a = ψ b := by
  induction ha using IntermediateField.adjoin_induction with
  | mem a ha =>
    obtain ⟨i,rfl⟩ := ha
    exact ⟨w i,subset_adjoin _ _ (mem_range_self i),hzw i⟩
  | algebraMap a =>
    obtain ⟨b,hb,he⟩ := h (show φ a.val ∈ A.map φ from ⟨a.val,a.prop,rfl⟩)
    exact ⟨b,(adjoin B (range w)).algebraMap_mem ⟨b,hb⟩,he.symm⟩
  | inv _ _ ha =>
    obtain ⟨b,hb,he⟩ := ha
    exact ⟨_,(adjoin B (range w)).inv_mem hb,by rw [map_inv₀,he,map_inv₀]⟩
  | add _ _ _ _ ha ha' =>
    obtain ⟨b,hb,he⟩ := ha
    obtain ⟨c,hc,hf⟩ := ha'
    exact ⟨_,(adjoin B (range w)).add_mem hb hc,by rw [map_add,he,hf,map_add]⟩
  | mul _ _ _ _ ha ha' =>
    obtain ⟨b,hb,he⟩ := ha
    obtain ⟨c,hc,hf⟩ := ha'
    exact ⟨_,(adjoin B (range w)).mul_mem hb hc,by rw [map_mul,he,hf,map_mul]⟩

private theorem trdeg_transport_le (φ : E →ₐ[K] T) (ψ : F →ₐ[K] T)
    {A : IntermediateField K E} {B : IntermediateField K F}
    (h : A.map φ = B.map ψ) (z : κ → E) (w : κ → F)
    (hzw : ∀ i, φ (z i) = ψ (w i)) :
    Algebra.trdeg A (adjoin A (range z)) ≤ Algebra.trdeg B (adjoin B (range w)) := by
  unfold Algebra.trdeg
  apply ciSup_le'
  intro i
  let U := adjoin A (range z)
  let V := adjoin B (range w)
  let a (j : i.1) := U.val j.val
  have hi : AlgebraicIndependent A a := i.2.map' U.val.injective
  have hm (j : i.1) : ∃ b : V, ψ b.val = φ (a j) := by
    obtain ⟨b,hb,he⟩ := element_transport φ ψ h.le z w hzw (a j) j.val.prop
    exact ⟨⟨b,hb⟩,he.symm⟩
  choose b hb using hm
  have hb' : AlgebraicIndependent B b :=
    AlgebraicIndependent.of_comp V.val (independent_of_map_le ψ φ h.ge (V.val ∘ b) a hb hi)
  exact hb'.cardinalMk_le_trdeg

/-- Relative transcendence degrees agree for the matching generators,
including when a predecessor field has infinite transcendence degree. -/
theorem trdeg_adjoin_transport (φ : E →ₐ[K] T) (ψ : F →ₐ[K] T)
    (x : ι → E) (y : ι → F) (z : κ → E) (w : κ → F)
    (hxy : ∀ i, φ (x i) = ψ (y i)) (hzw : ∀ i, φ (z i) = ψ (w i)) :
    let A := adjoin K (range x)
    let B := adjoin K (range y)
    Algebra.trdeg A (adjoin A (range z)) = Algebra.trdeg B (adjoin B (range w)) := by
  intro A B
  have he : A.map φ = B.map ψ := by
    have hx : φ ∘ x = ψ ∘ y := funext hxy
    unfold A B
    rw [adjoin_map,adjoin_map,← Set.range_comp,← Set.range_comp,hx]
  exact (trdeg_transport_le φ ψ he z w hzw).antisymm
    (trdeg_transport_le ψ φ he.symm w z (fun i => (hzw i).symm))

/-- Evaluate a successive relative degree in either of two realizations
of the derivative sequences. Rows strictly later than j are irrelevant. -/
theorem trdeg_previous_transport (φ : E →ₐ[K] T) (ψ : F →ₐ[K] T)
    (x : ι → ℕ → E) (y : ι → ℕ → F) (ord : ι → ℕ) (j : ι)
    (hx : ∀ i, ord i ≤ ord j → ∀ k, φ (x i k) = ψ (y i k)) :
    let A := previous K x ord j
    let B := previous K y ord j
    Algebra.trdeg A (adjoin A (range (x j))) = Algebra.trdeg B (adjoin B (range (y j))) := by
  intro A B
  have he : A.map φ = B.map ψ := previous_image_eq φ ψ x y ord j (fun i h => hx i h.le)
  exact (trdeg_transport_le φ ψ he (x j) (y j) (hx j le_rfl)).antisymm
    (trdeg_transport_le ψ φ he.symm (y j) (x j) (fun k => (hx j le_rfl k).symm))

open scoped RatFunc LaurentSeries

/-- A relative transcendence degree computed on the realization of
the companion rows is exactly their Laurent-series increment. -/
theorem relativeDepth_transport {t : Set Label} {U V : Type} [Field U] [Field V]
    [Algebra (RatFunc ℂ) U] [Algebra (RatFunc ℂ) V]
    (φ : LaurentSeries ℂ →ₐ[RatFunc ℂ] V) (ψ : U →ₐ[RatFunc ℂ] V)
    (y : CompanionIndex t → ℕ → U) (ord : CompanionIndex t → ℕ) (j : CompanionIndex t)
    (hx : ∀ i, ord i ≤ ord j → ∀ k, φ (derivatives i k) = ψ (y i k)) :
    let A := previous (RatFunc ℂ) y ord j
    Algebra.trdeg A (adjoin A (range (y j))) = ↑(relativeDepth ord j) :=
  (trdeg_previous_transport φ ψ derivatives y ord j hx).symm.trans
    (relativeDepth_increments ord j)

end
end BinomialPowerSums.CompanionJets
