import BinomialPowerSums.ComparisonPositiveLayer

/-! # From local Laurent homotopies to a global denominator bound

For total degree d the Čech filtration has d+1 layers. The last layer
has vertical degree zero, so only d factors of p are needed. The result
is an integral logarithmic cocycle representing p^d times the original
class. Different charts need no compatible choice of primitives.
-/

namespace BinomialPowerSums.AffineComparison.Logarithmic

open ProductLogResidue ProductLogResidue.Laurent
noncomputable section
local notation "QK" => RatFunc ℚ
attribute [local instance 2000] Ring.toIntAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

attribute [local instance] Layer.add Layer.module

/-- Successive rows of a logarithmic comparison in total degree d.
I is the subgroup of bounded integral cocycles, B the coboundaries,
G the logarithmic cocycles. The pole cutoff N is uniform over all rows. -/
structure Rows (V : Type) [AddCommGroup V] (p N d : ℕ) (I B G : AddSubgroup V) where
  F : ℕ → AddSubgroup V
  initial : F 0 = ⊤
  layer : ∀ j ≤ d, Layer V p N I B (F j)
  step : ∀ j (hj : j ≤ d), (layer j hj).next ≤ F (j+1)
  last : ∀ i, Subsingleton ((layer d le_rfl).Ω i ((layer d le_rfl).q + 1))
  final : F (d+1) ≤ G

variable {p N d : ℕ} {V : Type} [AddCommGroup V] {I B G : AddSubgroup V}
    (R : Rows V p N d I B G)

include R in
/-- All corrections are integral coboundaries whenever the starting
form and all insertions are integral. -/
theorem Rows.reduce (hp : p.Prime) (hN : N < p^2) {x : V} (hx : x ∈ I) :
    ∃ y ∈ I, y ∈ G ∧ p^d • x - y ∈ B := by
  have hh (j : ℕ) (hj : j ≤ d) : ∃ y ∈ I, y ∈ R.F j ∧ p^j • x - y ∈ B := by
    induction j with
    | zero =>
      refine ⟨x,hx,?_,?_⟩
      · rw [R.initial]; trivial
      · rw [pow_zero,one_smul,sub_self]; exact B.zero_mem
    | succ j ih =>
      have hj' : j ≤ d := (Nat.le_succ _).trans hj
      obtain ⟨y,hi,hf,hb⟩ := ih hj'
      obtain ⟨z,hi',hf',hb'⟩ := (R.layer j hj').reduce hp hN hi hf
      refine ⟨z,hi',R.step j hj' hf',?_⟩
      have h := B.add_mem (B.nsmul_mem hb p) hb'
      rwa [smul_sub,sub_add_sub_cancel,← mul_smul,← pow_succ'] at h
  obtain ⟨y,hi,hf,hb⟩ := hh d le_rfl
  exact ⟨y,hi,R.final (R.step d le_rfl ((R.layer d le_rfl).last R.last hf)),hb⟩

end
end BinomialPowerSums.AffineComparison.Logarithmic
