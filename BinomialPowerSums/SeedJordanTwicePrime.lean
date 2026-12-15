import BinomialPowerSums.SeedJordanSummands
import BinomialPowerSums.SeedGaloisSubgroup
import BinomialPowerSums.SeedGaloisOrigin

/-!
# Alternating exponents twice a prime

When the alternating exponent is `2p` for a prime `p`, the degree is
`p²`. Every proper divisor is at most `p`. The long block at zero thus
excludes a proper summand stable under the unipotents.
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

/-- A sufficient condition using only the nilpotence index of the
square of a local element and the proper divisors of the dimension. -/
theorem GaloisProperties.unipotents_of_small_divisors {h : Fin r → ℕ} {χ : Fin r → ℂ}
    (hb : GaloisProperties B h χ) (hd : ∀ d, d ∣ n → d < n → d ≤ r-2)
    (hs : ∀ A : Matrix (Fin n) (Fin n) ℂ, MatrixBlocks A h χ →
        (A^2-1)^(r-1) = 0 ∧ (A^2-1)^(r-2) ≠ 0) :
    UnipotentOrbit.Irreducible B.image := by
  by_contra hred
  obtain ⟨W,_,_,_,_,hdv,hl,hk⟩ := proper_summand _ hb.group_irreducible hred
  rw [finrank_pi,Fintype.card_fin] at hdv hl
  obtain ⟨σ,hσ⟩ := hb.local_element
  obtain ⟨hz,hne⟩ := hs _ hσ
  let u := B.closed.linearAction (σ^2)
  have he : (u.toLinearMap - 1 : End ℂ (Fin n → ℂ)) =
      Matrix.toLinAlgEquiv' (B.closed.actionMatrix σ ^ 2 - 1) := by
    rw [map_sub,map_one]
    congr 1
    change Matrix.toLinAlgEquiv' (B.closed.actionMatrix (σ^2)) = _
    rw [pow_two,B.closed.actionMatrix_mul,pow_two]
  have hu : Unipotent u := ⟨r-1,by rw [he,← map_pow,hz,map_zero]⟩
  have ht := hk u ⟨σ^2,rfl⟩ hu
  rw [he,← map_pow] at ht
  exact hne (pow_eq_zero_of_le (hd (finrank ℂ W) hdv hl)
    (Matrix.toLinAlgEquiv'.injective (ht.trans (map_zero _).symm)))

theorem GaloisProperties.alternating_unipotents_of_divisors (hr : 2 ≤ r)
    (hb : GaloisProperties B (@alternatingHeight r) (fun j => (-1 : ℂ)^j.val))
    (hd : ∀ d, d ∣ n → d < n → d ≤ r-2) :
    UnipotentOrbit.Irreducible B.image :=
  hb.unipotents_of_small_divisors hd fun _ h => h.alternating_square_index hr

attribute [local instance] signedAlgebra signedDifferential signedDifferentialAlgebra signedTower
attribute [local instance 2300] signedModule
attribute [local instance 2301] signedSMul
set_option backward.isDefEq.respectTransparency.types false

/-- Irreducibility under the unipotents of the alternating solution
field over the original base for every exponent twice a prime. -/
theorem alternating_prime_unipotents (r : ℕ) (hr : 2 ≤ r) {p : ℕ} (hp : Nat.Prime p)
    (he : r = 2*p) : UnipotentOrbit.Irreducible (alternatingFrame r hr).image := by
  apply (alternating_galois r hr).alternating_unipotents_of_divisors hr
  intro d hd hl
  have hn : r^2/4 = p^2 := by rw [he,mul_pow]; omega
  rw [hn] at hd hl
  obtain ⟨k,hk,hdk⟩ := (Nat.dvd_prime_pow hp).mp hd
  have hp2 := hp.two_le
  interval_cases k <;> simp only [hdk,pow_zero,pow_one] at hl ⊢ <;> omega

end
end BinomialPowerSums.SeedGalois
