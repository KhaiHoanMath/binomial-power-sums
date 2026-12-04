import BinomialPowerSums.CertificateFallingFactors

/-! # Assembly of an uncompressed rational summation certificate -/

namespace BinomialPowerSums.RationalCertificate
open Polynomial Finset Telescoping
noncomputable section

/-- Uncompressing a finite parity identity combines the certificates of its
symbols with the reflection corrections of its shifted rows. -/
theorem assemble_difference {m : ℕ} (ε : K) (r L : ℕ) (Q : Fin (m+1) → K[X])
    (S : ℕ → K[X]) (I : Finset ℕ) (c : Fin (m+1) → K) (d : ℕ → K)
    (E : K[X] →ₗ[K] K[X]) (A : K)
    (hE : ∀ P:K[X], E (contract 2 P)=(P+P.comp (-X)).comp (X-C A))
    (h : ∑ i,c i • contract 2 (Q i) = ∑ k∈I,d k • contract 2 (S k))
    (hQ : ∀ i,∃ z : F,differenceAt ε r L z =
      emb (((Q i).comp (-X)).comp (X-C A))-emb ((Q i).comp (X-C A)))
    (hS : ∀ k∈I, ∃ z:F,differenceAt ε r L z = emb ((S k+(S k).comp (-X)).comp (X-C A))) :
    ∃ z : F,differenceAt ε r L z = ∑ i,RatFunc.C (c i)*emb ((Q i).comp (X-C A)) := by
  classical
  choose x hx using hQ
  let y (k : ℕ) := if hk : k∈I then (hS k hk).choose else 0
  have hy k (hk : k∈I) : differenceAt ε r L (y k) =
      emb ((S k+(S k).comp (-X)).comp (X-C A)) := by
    simpa only [y,dif_pos hk] using (hS k hk).choose_spec
  have he0 := congrArg E h
  simp only [map_sum,map_smul,hE] at he0
  have he := congrArg emb he0
  simp only [map_sum,smul_eq_C_mul,map_mul,RatFunc.algebraMap_C] at he
  let C1 := ∑ k∈I,RatFunc.C (d k)*y k
  let C2 := ∑ i,RatFunc.C (c i)*x i
  refine ⟨RatFunc.C (1/2:K)*(C1-C2),?_⟩
  rw [differenceAt_K_mul,differenceAt_sub]
  have h1 : differenceAt ε r L C1 = ∑ k∈I,RatFunc.C (d k)*emb ((S k+(S k).comp (-X)).comp (X-C A)) := by
    dsimp only [C1]
    rw [differenceAt_sum]
    exact sum_congr rfl (fun k hk => by rw [differenceAt_K_mul,hy _ hk])
  have h2 : differenceAt ε r L C2 = ∑ i,RatFunc.C (c i)*
      (emb (((Q i).comp (-X)).comp (X-C A))-emb ((Q i).comp (X-C A))) := by
    dsimp only [C2]
    rw [differenceAt_sum]
    simp only [differenceAt_K_mul,hx]
  rw [h1,h2,←he]
  simp only [add_comp,map_add,mul_add,mul_sub,sum_add_distrib,sum_sub_distrib,map_div₀,map_one,map_ofNat]
  ring

end
end BinomialPowerSums.RationalCertificate
