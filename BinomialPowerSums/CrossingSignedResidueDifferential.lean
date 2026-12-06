import BinomialPowerSums.CrossingResidueOrderedFace
import BinomialPowerSums.CrossingResidueCochainCoordinates

/-! # The signed differential on each fixed residue face

The complement of the marked positions inherits its original order.
The de Rham derivative in the surviving positions acquires the residue
shift (-1)^w after the w logarithmic factors move to the front. -/

namespace BinomialPowerSums.CrossingResidue
noncomputable section
open Equiv ProductLogResidue.SplitLaurent RelativeTopDeRham KaehlerDifferential
open scoped Classical ExteriorAlgebra

/-- Match each unmarked slot to its increasing index in the survivor block. -/
def unmarkedEquiv {w q:ℕ} (T : Finset (Fin (w+q))) (hT : T.card=w) : Fin q ≃ {i : Fin (w+q) // i∉T} :=
  Equiv.ofBijective (fun j => ⟨normalFirst T hT (Fin.natAdd w j),normalFirst_right T hT j⟩) (by
    constructor
    · intro i j h
      have h' := (normalFirst T hT).injective (congrArg Subtype.val h)
      exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val h'))
    · intro i
      obtain ⟨j,hj⟩ := (normalFirst_survives T hT).1 i.2
      exact ⟨j,Subtype.ext hj⟩)

private theorem sign_action {M : Type*} [AddCommGroup M] (n:ℕ) (x:M) :
    ((-1:ℤˣ)^n) • x = (-1:ℤ)^n • x := by simp [Units.smul_def]

private theorem signed_term {M N : Type*} [AddCommGroup M] [AddCommGroup N] (f : M →+ N)
    (x : M) {w q:ℕ} (T : SlotFamily (w+(q+1)) w) (ℓ : Fin (q+1)) :
    let k := unmarkedEquiv T.1 T.2.2 ℓ
    let U := omitMarked k.1 T k.2
    Perm.sign (normalFirst T.1 T.2.2) • ((-1:ℤ)^k.1.val • f x) =
      (-1:ℤ)^w • ((-1:ℤ)^ℓ.val • f (Perm.sign (normalFirst U.1 U.2.2) • x)) := by
  let k := unmarkedEquiv T.1 T.2.2 ℓ
  let U := omitMarked k.1 T k.2
  have hsign := normalFirst_differential_sign T.1 U.1 T.2.2 U.2.2 k.1 ℓ rfl (mem_omitMarked k.1 T k.2)
  have hf : f (Perm.sign (normalFirst U.1 U.2.2) • x) = Perm.sign (normalFirst U.1 U.2.2) • f x := by
    simp [Units.smul_def]
  change Perm.sign (normalFirst T.1 T.2.2) • ((-1:ℤ)^k.1.val • f x) = _
  rw [← sign_action,← mul_smul,hsign,hf]
  simp only [mul_smul,sign_action]

/-- The signed lift of the residue differential is the signed sum of the
surviving derivatives, with the ordinary cohomological shift of the face. -/
theorem signed_residueCoefficientD {K A : Type*} [Field K] [CommRing A] [Algebra K A] {d w q:ℕ}
    (b : Module.Basis (Fin d) A Ω[A⁄K])
    (c : (s : Fin (w+q) ↪o Fin d) → SlotFamily (w+q) w → A)
    (s : Fin (w+(q+1)) ↪o Fin d) (T : SlotFamily (w+(q+1)) w) :
    Perm.sign (normalFirst T.1 T.2.2) • residueCoefficientD b c s T = (-1:ℤ)^w •
      ∑ ℓ : Fin (q+1), let k := unmarkedEquiv T.1 T.2.2 ℓ
                       let U := omitMarked k.1 T k.2
                       (-1:ℤ)^ℓ.val • frameDerivative b (s k.1)
                         (Perm.sign (normalFirst U.1 U.2.2) • c (omitDirection s k.1) U) := by
  let f (k : {i : Fin (w+(q+1)) // i∉T.1}) := (-1:ℤ)^k.1.val • frameDerivative b (s k.1)
    (c (omitDirection s k.1) (omitMarked k.1 T k.2))
  change Perm.sign (normalFirst T.1 T.2.2) • (∑ k,f k) = _
  rw [← (unmarkedEquiv T.1 T.2.2).sum_comp f,Finset.smul_sum,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro ℓ _
  exact signed_term (frameDerivative b (s (unmarkedEquiv T.1 T.2.2 ℓ).1)).toAddMonoidHom _ T ℓ

end
end BinomialPowerSums.CrossingResidue
