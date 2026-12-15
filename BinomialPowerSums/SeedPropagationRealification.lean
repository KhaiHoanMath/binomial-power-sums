import BinomialPowerSums.SeedPropagationOperator
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Matrix.Block

/-!
# Realification of a complex relation space

For a connection with real matrices, a complex polynomial row is the
sum of two real rows with coefficients 1 and i. Pull a stable complex
submodule back to this doubled real system. This retains both grading
and normality, including for relations with genuinely complex entries.
-/

namespace BinomialPowerSums.SeedPropagation.Realification

open Matrix Polynomial Finset
noncomputable section

variable {ι : Type*}

def dup (A : Matrix ι ι ℝ) : Matrix (ι × Bool) (ι × Bool) ℝ :=
  blockDiagonal fun _ => A

def ofR : ℝ[X] →+* ℂ[X] := Polynomial.mapRingHom Complex.ofRealHom

theorem ofR_C (a : ℝ) : ofR (C a) = C (a : ℂ) := by simp [ofR]

theorem ofR_X : ofR X = X := by simp [ofR]

def join : (ι × Bool → ℝ[X]) →+ (ι → ℂ[X]) where
  toFun p i := ofR (p (i,true)) + C Complex.I * ofR (p (i,false))
  map_zero' := by ext1; simp
  map_add' p q := by ext1; simp; ring

theorem join_apply (p : ι × Bool → ℝ[X]) (i : ι) :
    join p i = ofR (p (i,true)) + C Complex.I * ofR (p (i,false)) := rfl

theorem join_smul (a : ℝ[X]) (p : ι × Bool → ℝ[X]) :
    join (a • p) = ofR a • join p := by
  funext i
  simp only [join_apply, Pi.smul_apply, smul_eq_mul, map_mul]
  ring

def pre (N : Submodule ℂ[X] (ι → ℂ[X])) : Submodule ℝ[X] (ι × Bool → ℝ[X]) where
  carrier := {p | join p ∈ N}
  zero_mem' := by simpa only [Set.mem_ofPred_eq, map_zero] using N.zero_mem
  add_mem' {p q} hp hq := by
    change join (p+q) ∈ N
    rw [map_add]
    exact N.add_mem hp hq
  smul_mem' a p hp := by
    change join (a • p) ∈ N
    rw [join_smul]
    exact N.smul_mem _ hp

variable {A B : Matrix ι ι ℝ} {g : ι → ℕ} {r : ℕ}

theorem grading (hg : Grading g r A B) :
    Grading (fun i => g i.1) r (dup A) (dup B) := by
  refine ⟨hg.order, fun i j hij => hg.raise i.1 j.1 ?_, fun i j hij => hg.wrap i.1 j.1 ?_⟩
  · exact fun h => hij (by simp [dup, blockDiagonal_apply, h])
  · exact fun h => hij (by simp [dup, blockDiagonal_apply, h])

variable [Fintype ι]

theorem normal (h : (A+B) * (A+B)ᵀ = (A+B)ᵀ * (A+B)) :
    (dup A + dup B) * (dup A + dup B)ᵀ = (dup A + dup B)ᵀ * (dup A + dup B) := by
  have he : dup A + dup B = dup (A+B) := (blockDiagonal_add _ _).symm
  rw [he]
  simp only [dup, blockDiagonal_transpose, ← blockDiagonal_mul, h]

theorem dup_mulVec (A : Matrix ι ι ℝ) (c : ι × Bool → ℝ) (i : ι) (b : Bool) :
    (dup A *ᵥ c) (i,b) = (A *ᵥ fun j => c (j,b)) i := by
  cases b <;> simp [dup, mulVec, dotProduct, Fintype.sum_prod_type, blockDiagonal_apply']

theorem dup_connection (p : ι × Bool → ℝ[X]) (i : ι) (b : Bool) :
    connection (dup A) (dup B) p (i,b) = connection A B (fun j => p (j,b)) i := by
  cases b <;> simp [dup, connection, Fintype.sum_prod_type, blockDiagonal_apply']

theorem join_connection (p : ι × Bool → ℝ[X]) :
    join (connection (dup A) (dup B) p) =
      connection (A.map Complex.ofRealHom) (B.map Complex.ofRealHom) (join p) := by
  have hd (q : ℝ[X]) : ofR (derivative q) = derivative (ofR q) :=
    (Polynomial.derivative_map _ _).symm
  funext i
  rw [join_apply, dup_connection, dup_connection]
  simp only [connection, join_apply, map_add, map_sum, map_mul, ofR_C, ofR_X, hd,
    derivative_mul, derivative_C, Matrix.map_apply, Complex.ofRealHom_eq_coe]
  rw [mul_add (C Complex.I), Finset.mul_sum, ← add_assoc,
    add_right_comm _ (∑ _, _), add_assoc, ← sum_add_distrib]
  congr 1
  · ring
  · exact sum_congr rfl fun j _ => by ring

theorem stable {N : Submodule ℂ[X] (ι → ℂ[X])}
    (h : Stable (A.map Complex.ofRealHom) (B.map Complex.ofRealHom) N) :
    Stable (dup A) (dup B) (pre N) := by
  refine ⟨fun p hp => h.saturated _ ?_, fun p hp => ?_⟩
  · change join (X • p) ∈ N at hp
    rwa [join_smul, ofR_X] at hp
  · change join (connection (dup A) (dup B) p) ∈ N
    rw [join_connection]
    exact h.closed _ hp

end
end BinomialPowerSums.SeedPropagation.Realification
