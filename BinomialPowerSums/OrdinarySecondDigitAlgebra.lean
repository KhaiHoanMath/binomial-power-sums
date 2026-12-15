import BinomialPowerSums.OrdinarySecondDigit
import BinomialPowerSums.CoincidentHarmonicNormalized
import BinomialPowerSums.AperyConstants

/-!
# Arithmetic of two-digit expansions

On coefficients of index below `p²`, record both the leading term and
the correction of order `p`. Multiplication satisfies the Leibniz rule
for the correction. This is a statement about whole series, so carries
across blocks are included.
-/

namespace BinomialPowerSums.Coincident.DigitTangent

open PowerSeries Finset
open scoped PowerSeries
noncomputable section

variable {p : ℕ} {f g h x y u v : ℚ⟦X⟧}

/-- The coefficients in the two-digit window are integral at `p`. -/
def Bounded (p : ℕ) (f : ℚ⟦X⟧) : Prop :=
  ∀ n, n < p^2 → padicNorm p (coeff n f) ≤ 1

/-- The coefficients in the two-digit window are divisible by `p`. -/
def Small (p : ℕ) (f : ℚ⟦X⟧) : Prop :=
  ∀ n, n < p^2 → padicNorm p (coeff n f) < 1

/-- In the two-digit window `x ≡ f + p u` modulo `p²`. -/
structure Approx (p : ℕ) (x f u : ℚ⟦X⟧) : Prop where
  base : Bounded p f
  tangent : Bounded p u
  error : Small p (C (p:ℚ)⁻¹ * (x-f) - u)

theorem Bounded.zero (p : ℕ) : Bounded p 0 := by intro n _; simp
theorem Small.zero (p : ℕ) : Small p 0 := by intro n _; simp

theorem Bounded.constant (q : ℚ) (hq : padicNorm p q ≤ 1) : Bounded p (C q) := by
  intro n _
  rw [coeff_C]
  split_ifs <;> simp [hq]

theorem Bounded.one (p : ℕ) : Bounded p 1 := by
  simpa using Bounded.constant (p:=p) 1 (by simp)

theorem Bounded.add (hp : p.Prime) (hf : Bounded p f) (hg : Bounded p g) : Bounded p (f+g) := by
  let : Fact p.Prime := ⟨hp⟩
  intro n hn
  rw [map_add]
  exact padicNorm.nonarchimedean.trans (max_le (hf n hn) (hg n hn))

theorem Small.add (hp : p.Prime) (hf : Small p f) (hg : Small p g) : Small p (f+g) := by
  let : Fact p.Prime := ⟨hp⟩
  intro n hn
  rw [map_add]
  exact padicNorm.nonarchimedean.trans_lt (max_lt (hf n hn) (hg n hn))

theorem Small.sub (hp : p.Prime) (hf : Small p f) (hg : Small p g) : Small p (f-g) := by
  let : Fact p.Prime := ⟨hp⟩
  intro n hn
  rw [map_sub]
  exact padicNorm.sub.trans_lt (max_lt (hf n hn) (hg n hn))

theorem Small.bounded (hf : Small p f) : Bounded p f := fun n hn ↦ (hf n hn).le

theorem Bounded.mul (hp : p.Prime) (hf : Bounded p f) (hg : Bounded p g) : Bounded p (f*g) := by
  let : Fact p.Prime := ⟨hp⟩
  intro n hn
  rw [coeff_mul]
  apply padicNorm.sum_le' _ zero_le_one
  rintro ⟨i,j⟩ hij
  have he : i+j = n := mem_antidiagonal.mp hij
  rw [padicNorm.mul]
  exact mul_le_one₀ (hf i (by omega)) (padicNorm.nonneg _) (hg j (by omega))

theorem Small.mul (hp : p.Prime) (hf : Small p f) (hg : Bounded p g) : Small p (f*g) := by
  let : Fact p.Prime := ⟨hp⟩
  intro n hn
  rw [coeff_mul]
  apply padicNorm.sum_lt' _ zero_lt_one
  rintro ⟨i,j⟩ hij
  have he : i+j = n := mem_antidiagonal.mp hij
  rw [padicNorm.mul]
  exact (mul_le_of_le_one_right (padicNorm.nonneg _) (hg j (by omega))).trans_lt
    (hf i (by omega))

theorem Bounded.mul_small (hp : p.Prime) (hf : Bounded p f) (hg : Small p g) : Small p (f*g) :=
  mul_comm g f ▸ hg.mul hp hf

theorem Approx.exact (hf : Bounded p f) : Approx p f f 0 :=
  ⟨hf,Bounded.zero _,by simpa using Small.zero p⟩

theorem Approx.first (hp : p.Prime) (hx : Approx p x f u) : Small p (x-f) := by
  have he : Small p (C (p:ℚ)) := by
    intro n _
    rw [coeff_C]
    split_ifs
    · exact padicNorm.padicNorm_p_lt_one hp.one_lt
    · simp
  have h := he.mul hp (hx.error.bounded.add hp hx.tangent)
  rwa [sub_add_cancel,← mul_assoc,← map_mul,mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hp.ne_zero),
    map_one,one_mul] at h

theorem Approx.add (hp : p.Prime) (hx : Approx p x f u) (hy : Approx p y g v) :
    Approx p (x+y) (f+g) (u+v) := by
  refine ⟨hx.base.add hp hy.base,hx.tangent.add hp hy.tangent,?_⟩
  convert hx.error.add hp hy.error using 1
  ring

theorem Approx.mul (hp : p.Prime) (hx : Approx p x f u) (hy : Approx p y g v) :
    Approx p (x*y) (f*g) (u*g+f*v) := by
  refine ⟨hx.base.mul hp hy.base,(hx.tangent.mul hp hy.base).add hp
    (hx.base.mul hp hy.tangent),?_⟩
  have h := ((hx.error.mul hp hy.base).add hp (hx.base.mul_small hp hy.error)).add hp
    ((hx.error.bounded.add hp hx.tangent).mul_small hp (hy.first hp))
  convert h using 1
  ring

theorem Bounded.euler (hp : p.Prime) (hf : Bounded p f) : Bounded p (AperyConstants.euler f) := by
  let : Fact p.Prime := ⟨hp⟩
  intro n hn
  rw [AperyConstants.coeff_euler,padicNorm.mul]
  exact mul_le_one₀ (padicNorm.of_nat _) (padicNorm.nonneg _) (hf n hn)

theorem euler_mul (f g : ℚ⟦X⟧) :
    AperyConstants.euler (f*g) = AperyConstants.euler f * g + f * AperyConstants.euler g := by
  simp only [AperyConstants.euler, Derivation.leibniz, smul_eq_mul]
  ring

end
end BinomialPowerSums.Coincident.DigitTangent
