import BinomialPowerSums.CertificateAssembly
import BinomialPowerSums.CertificateSymbolParity
import BinomialPowerSums.CertificateReflection
import BinomialPowerSums.CertificateTransfer
import BinomialPowerSums.ClearedLargestRow
import BinomialPowerSums.ForwardCertificateRows

/-! # Existence, uniqueness and exact form of minimal rational certificates

For both binomial families, every minimum-width recurrence has a genuine
two-variable rational certificate. The pole block is its exact reduced
denominator up to a unit of ℚ(n), and the numerator has the prescribed
summation-index degree and multiplicity at zero.
-/

namespace BinomialPowerSums.RationalCertificate
open Polynomial Finset Telescoping Filter
open scoped Classical
noncomputable section

/-- The explicit forward coefficients that annihilate the binomial sums
also telescope the summand over the genuine two-variable rational field. -/
theorem forward_certificate {r parity : ℕ} (_hr : 0<r) (hp : parity≤1)
    (T : ClearedCertificate r parity) :
    let ε : K := if parity=1 then 1 else -1
    let q := 2-parity
    ∃ b : F,difference ε r b=target r q (fun i => parameter (forwardShifts T i)) := by
  classical
  let ε : K := if parity=1 then 1 else -1
  let q := 2-parity
  let m := width r parity
  let L := q*m
  let A := (row+(L:K))/2
  let Q (i : Fin (m+1)) := falling A r (q*i.val)
  let S (k : ℕ) := (X+C A)^r*(X-C (1/2:K))^(certificateIndex r parity k)
  let c i := aeval A (T.shifts i)
  let d k := aeval A (T.weights k)
  let I := T.indices
  have hh := T.universal_identity A
  have hI := T.index_bound
  have href (i : Fin (m+1)) : ε^(q*i.val)=1 := by
    rcases (show parity=0 ∨ parity=1 by omega) with h|h
    · simp [ε,q,h,pow_mul]
    · simp [ε,h]
  have hsym (k : ℕ) (hk : k∈I) : ε*(-1)^certificateIndex r parity k = -1 := by
    have hj := (certificateIndex_spec hp (hI k hk)).2
    rw [neg_one_pow_eq_pow_mod_two,hj]
    rcases (show parity=0 ∨ parity=1 by omega) with h|h <;> simp [ε,h]
  obtain ⟨z,hz⟩ := assemble_difference ε r L Q S I c d (evenCenter A) A
    (evenCenter_contract A) hh (fun i => reflected_falling_difference ε L r (q*i.val) (href i))
    (fun k hk => symbol_difference ε r L _ (hsym k hk))
  have hlt (i : Fin (m+1)) : q*i.val≤L := Nat.mul_le_mul_left q (Nat.le_of_lt_succ i.isLt)
  have hrev (i : Fin (m+1)) : L-q*i.rev.val=q*i.val := by
    rw [Fin.val_rev,show m+1-(i.val+1)=m-i.val by omega]
    dsimp [L]
    rw [Nat.mul_sub,Nat.sub_sub_self (hlt i)]
  have he : differenceAt ε r L z = ∑ i : Fin (m+1),RatFunc.C (c i.rev) * emb (tailBlock r (q*i.val) L) := by
    rw [hz]
    apply Fintype.sum_equiv Fin.revPerm _ _
    intro i
    simp only [Fin.revPerm_apply,Fin.rev_rev]
    change _ * emb ((falling A r (q*i.val)).comp (X-C A)) = _ * emb (tailBlock r (q*i.rev.val) L)
    rw [forward_row_factor r L _ (hlt i),←hrev i.rev,Fin.rev_rev]
  refine ⟨rowRatio r L*z,?_⟩
  rw [forward_of_largest_row ε r q (fun i => c i.rev) he]
  congr 1
  funext i
  exact (forwardShifts_parameter T i).symm

/-- Every minimum-order ordinary recurrence has a unique rational
summation-variable certificate. Its reduced denominator is the full
binomial pole block and the coprime numerator has the exact degree and
origin multiplicity in the manuscript. -/
theorem ordinary_certificate {r : ℕ} (hr : 0<r) (P : Fin ((r+1)/2+1) → ℚ[X])
    (h0 : P 0 ≠ 0) (hl : P (Fin.last ((r+1)/2)) ≠ 0)
    (h : ∀ᶠ n : ℕ in Filter.atTop, ∑ i, (P i).eval (n:ℚ)*(ordinary r (n+i.val):ℚ)=0) :
    ∃ b : F, (∀ c, difference 1 r c=target r 1 (fun i => parameter (P i)) ↔ c=b) ∧
      Associated b.denom (block r ((r+1)/2)) ∧ ∃ A:K[X], IsCoprime A (block r ((r+1)/2)) ∧
        X^r ∣ A ∧ b=emb A/emb (block r ((r+1)/2)) ∧
        A.natDegree=r*((r+1)/2)+(if (-1:K)^r=1 then 1 else 0) := by
  classical
  obtain ⟨T⟩ := exists_clearedCertificate r 1 hr (by decide)
  obtain ⟨b,hb⟩ := forward_certificate hr (by decide) T
  have hb' : difference 1 r b = target (m:=width r 1) r 1 (fun i => parameter (forwardShifts T i)) := by
    exact hb
  have hP : RowRecurrence (fun n => (ordinary r n:ℚ)) 1 1 P := by simpa [RowRecurrence] using h
  have hQ : RowRecurrence (fun n => (ordinary r n:ℚ)) 1 1 (forwardShifts T) := by
    simpa [RowRecurrence] using ordinary_forward hr T
  obtain ⟨c,hc⟩ := transfer_certificate (f:=fun n => (ordinary r n:ℚ))
    (by simpa using ordinary_least_order r hr) one_ne_zero one_ne_zero r 1 1 P (forwardShifts T)
    hP hQ ⟨0,h0⟩ (forwardShifts_nonzero T) (b:=b) hb'
  exact ⟨c,fun d => ⟨fun he => difference_injective 1 hr (he.trans hc.symm),fun he => he ▸ hc⟩,
    ordinary_minimal hr P h0 hl h hc⟩

/-- The corresponding unique rational certificate and exact reduced form
for every normalized alternating minimal recurrence, including the lift
through double-row shifts and the alternating sign. -/
theorem alternating_certificate {r : ℕ} (hr : 2≤r) (P : Fin (r/2+1) → ℚ[X])
    (h0 : P 0 ≠ 0) (hl : P (Fin.last (r/2)) ≠ 0)
    (h : ∀ᶠ n : ℕ in Filter.atTop, ∑ i, (-1:ℚ)^i.val*(P i).eval (2*(n:ℚ))*
      (alternating r (n+i.val):ℚ)=0) :
    ∃ b : F, (∀ c, difference (-1) r c=target r 2 (fun i => parameter (P i)) ↔ c=b) ∧
      Associated b.denom (block r (2*(r/2))) ∧ ∃ A:K[X], IsCoprime A (block r (2*(r/2))) ∧
        X^r ∣ A ∧ b=emb A/emb (block r (2*(r/2))) ∧
        A.natDegree=r*(2*(r/2))+(if (-1:K)*(-1)^r=1 then 1 else 0) := by
  classical
  obtain ⟨T⟩ := exists_clearedCertificate r 0 (by omega) (by decide)
  obtain ⟨b,hb⟩ := forward_certificate (by omega) (by decide) T
  have hb' : difference (-1) r b = target (m:=width r 0) r 2 (fun i => parameter (forwardShifts T i)) := by
    exact hb
  have hQ : RowRecurrence (fun n => (alternating r n:ℚ)) (-1) 2 (forwardShifts T) :=
    alternating_forward (by omega) T
  obtain ⟨c,hc⟩ := transfer_certificate (f:=fun n => (alternating r n:ℚ))
    (by simpa using alternating_least_order hr) (ε:=-1) (q:=2) (by norm_num) (by norm_num) r 2 (-1)
    P (forwardShifts T) h hQ ⟨0,h0⟩ (forwardShifts_nonzero T) (b:=b) hb'
  exact ⟨c,fun d => ⟨fun he => difference_injective (-1) (by omega) (he.trans hc.symm),fun he => he ▸ hc⟩,
    alternating_minimal hr P h0 hl h hc⟩

/-- Starting directly with coefficients of the normalized alternating
sequence, lift each coefficient to the row parameter before taking its
summation-variable certificate. -/
theorem normalized_alternating_certificate {r : ℕ} (hr : 2≤r) (P : Fin (r/2+1) → ℚ[X])
    (h0 : P 0 ≠ 0) (hl : P (Fin.last (r/2)) ≠ 0)
    (h : ∀ᶠ n : ℕ in atTop, ∑ i,(P i).eval (n:ℚ)*(alternating r (n+i.val):ℚ)=0) :
    ∃ b : F, (∀ c, difference (-1) r c=target r 2 (fun i => parameter (alternatingLift (P i) i.val))
        ↔ c=b) ∧ Associated b.denom (block r (2*(r/2))) ∧ ∃ A:K[X],
      IsCoprime A (block r (2*(r/2))) ∧ X^r ∣ A ∧ b=emb A/emb (block r (2*(r/2))) ∧
        A.natDegree=r*(2*(r/2))+(if (-1:K)*(-1)^r=1 then 1 else 0) :=
  alternating_certificate hr _ ((alternatingLift_eq_zero ..).not.mpr h0)
    ((alternatingLift_eq_zero ..).not.mpr hl) ((alternatingLift_recurrence (f:=fun n => (alternating r n:ℚ)) P).mpr h)

end
end BinomialPowerSums.RationalCertificate
