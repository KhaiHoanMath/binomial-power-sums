import BinomialPowerSums.JetOrbitField

/-!
# The homogeneous jet lengths from the seed Galois representation

For a j-dimensional space of earlier columns the new initial string
has length n−j for odd r, and n−j−1 for even r in the stable range.
-/

namespace BinomialPowerSums.SeedGalois

open Module TensorChains SeedJordan UnipotentOrbit
open FifthComplex (K)
open scoped Differential RatFunc
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] FifthComplex.parameter
attribute [local instance] Frame.baseAlgebra Frame.inclusionAlgebra Frame.baseTower
  Frame.differential Frame.differentialAlgebra Frame.constantAlgebra Frame.constantTower
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {n r : ℕ} {E : Type} [Field E] [Algebra K E] [Algebra ℂ E]
  [Differential E] [IsScalarTower ℂ K E] [DifferentialAlgebra K E] {B : Frame n E}
  {h : Fin r → ℕ} {χ : Fin r → ℂ}

open OrthogonalClosure OrthogonalClosure.Specialization

open JetOrbit
set_option backward.isDefEq.respectTransparency.types false

/-- Length of the prescribed homogeneous jet block after j columns. -/
def blockLength (n r j : ℕ) := n - j - (if Even r then 1 else 0)

theorem GaloisProperties.classical_relative (hb : GaloisProperties B h χ)
    (hg : ClassicalImage r B) (W : Submodule ℂ (Fin n → ℂ))
    {v : Fin n → K} {x : Fin n → ℂ} (hx : x ∉ W) (hne : B.value v x ≠ 0)
    (hs : Even r → 2 * (finrank ℂ W + 1) < n) :
    AlgebraicIndependent (B.earlier W)
      (fun i : Fin (blockLength n r (finrank ℂ W)) =>
        Differential.deriv^[i.val] (B.closed.value v x)) := by
  let : CharZero B.Extension := charZero_of_injective_algebraMap (algebraMap ℂ B.Extension).injective
  obtain ⟨F,hf,hg⟩ := hg
  let d := blockLength n r (finrank ℂ W)
  let f := B.observations d v
  have he (i : Fin d) (w : Fin n → ℂ) :
      f i w = Differential.deriv^[i.val] (B.closed.value v w) :=
    B.closed.value_iterate v w i.val
  have hw : finrank ℂ W ≤ n := by simpa using W.finrank_le
  have hi := (hb.evaluation hne).inj
  have hl := B.lift_stabilizer hg W v d x
  simp_rw [← he]
  rcases Nat.even_or_odd r with h₀ | h₀
  · have hl' := hs h₀
    apply JetOrbit.orthogonal F W f _ B.closed.constants hi he hf.perfect
      (hf.symmetric h₀) hx hl
    · simp only [finrank_pi,Fintype.card_fin,d,blockLength,if_pos h₀]
      omega
    · simpa using hl'
  · apply JetOrbit.symplectic F W f _ B.closed.constants hi he hf.perfect
      (hf.alternating h₀) hx hl
    simp only [finrank_pi,Fintype.card_fin,d,blockLength,if_neg (Nat.not_even_iff_odd.mpr h₀)]
    omega

theorem GaloisProperties.classical_initial (hb : GaloisProperties B h χ)
    (hg : ClassicalImage r B) {v : Fin n → K} {x : Fin n → ℂ} (hne : B.value v x ≠ 0)
    (hs : Even r → 2 < n) :
    AlgebraicIndependent K
      (fun i : Fin (blockLength n r 0) => Differential.deriv^[i.val] (B.value v x)) := by
  have hx : x ∉ (⊥ : Submodule ℂ (Fin n → ℂ)) :=
    fun h => hne (by rw [show x = 0 from h,map_zero])
  have ha := hb.classical_relative hg ⊥ hx hne (fun he => by simpa using hs he)
  rw [finrank_bot] at ha
  have hi := (ha.restrictScalars (algebraMap K (B.earlier ⊥)).injective).map'
    (f := B.field.val) B.field.val.injective
  convert hi using 1
  funext i
  change _ = B.field.val (Differential.deriv^[i.val] (B.closed.value v x))
  rw [← B.value_iterate,← B.closed.value_iterate,B.closed_value]
  rfl

end
end BinomialPowerSums.SeedGalois
