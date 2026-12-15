import BinomialPowerSums.ComparisonPositiveLaurent

/-! # Simultaneous removal of principal parts in one Čech degree

In a fixed total degree write V for cocycles and B for coboundaries.
The subgroup F consists of cocycles already logarithmic in earlier
Čech degrees. The local input here is coefficientwise integrality,
the cocycle equation modulo logarithmic forms and the possibility
of inserting an integral lower-degree cochain and taking its boundary.
No primitive for a given cocycle is part of this input.
-/

namespace BinomialPowerSums.AffineComparison.Logarithmic

open ProductLogResidue ProductLogResidue.Laurent
noncomputable section
local notation "QK" => RatFunc ℚ
attribute [local instance 2000] Ring.toIntAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

/-- A row of Laurent expansions. The components need not have the
same tangential module. They may index separate charts. -/
structure Layer (V : Type) [AddCommGroup V] (p N : ℕ)
    (I B F : AddSubgroup V) where
  idx : Type
  Ω : idx → ℤ → Type
  [add : ∀ i q, AddCommGroup (Ω i q)]
  [module : ∀ i q, Module QK (Ω i q)]
  d : ∀ i q, Ω i q →ₗ[QK] Ω i (q+1)
  L : ∀ i q, IntegralGroup p (Ω i q)
  q : ℤ
  pr : ∀ i, V →+ LForms (Ω i) (q+1)
  integral : ∀ x ∈ I, ∀ i, Bounded (Ω i) (L i) N (q+1) (pr i x)
  closed : ∀ x ∈ F, ∀ i, Log (Ω i) (q+1+1) (openD (Ω i) (d i) (q+1) (pr i x))
  boundary : ∀ w : ∀ i, LForms (Ω i) q, (∀ i, Bounded (Ω i) (L i) N q (w i)) →
    ∃ b ∈ B, b ∈ I ∧ b ∈ F ∧ ∀ i, pr i b = openD (Ω i) (d i) q (w i)

attribute [local instance] Layer.add Layer.module

variable {p N : ℕ} {V : Type} [AddCommGroup V] {I B F : AddSubgroup V}
    (R : Layer V p N I B F)

/-- Require logarithmicity in this row as well. -/
def Layer.next : AddSubgroup V where
  carrier := {x | x ∈ F ∧ ∀ i, Log (R.Ω i) (R.q+1) (R.pr i x)}
  zero_mem' := ⟨F.zero_mem,fun i => by rw [map_zero]; exact ⟨0,map_zero _⟩⟩
  add_mem' := by
    rintro a b ⟨ha,ha'⟩ ⟨hb,hb'⟩
    refine ⟨F.add_mem ha hb,fun i => ?_⟩
    obtain ⟨u,hu⟩ := ha' i
    obtain ⟨v,hv⟩ := hb' i
    exact ⟨u+v,by rw [map_add,map_add,hu,hv]⟩
  neg_mem' := by
    rintro a ⟨ha,ha'⟩
    refine ⟨F.neg_mem ha,fun i => ?_⟩
    obtain ⟨u,hu⟩ := ha' i
    exact ⟨-u,by rw [map_neg,map_neg,hu]⟩

/-- Every component is handled with the same single factor p. -/
theorem Layer.reduce (hp : p.Prime) (hN : N < p^2) {x : V} (hx : x ∈ I) (hf : x ∈ F) :
    ∃ y ∈ I, y ∈ R.next ∧ p • x - y ∈ B := by
  let w (i : R.idx) := p • homotopy (K := QK) (R.Ω i) R.q (R.pr i x)
  have hw (i) : Bounded (R.Ω i) (R.L i) N R.q (w i) :=
    bounded_homotopy _ _ hp hN _ _ (R.integral x hx i)
  obtain ⟨b,hb,hi,hf',he⟩ := R.boundary w hw
  refine ⟨p • x - b,I.sub_mem (I.nsmul_mem hx p) hi,
    ⟨F.sub_mem (F.nsmul_mem hf p) hf',fun i => ?_⟩,by rw [sub_sub_cancel]; exact hb⟩
  rw [map_sub,map_nsmul,he i]
  exact strip _ _ _ _ (R.closed x hf i) p

/-- The last Čech degree, where its vertical forms are functions. -/
theorem Layer.last (h : ∀ i, Subsingleton (R.Ω i (R.q+1))) : F ≤ R.next :=
  fun x hx => ⟨hx,fun i => strip_zero _ _ _ _ (h i) (R.closed x hx i)⟩

end
end BinomialPowerSums.AffineComparison.Logarithmic
