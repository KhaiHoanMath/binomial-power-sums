import BinomialPowerSums.CartierCrossingResidueRepresentatives

/-! # The logarithmic symbol on an adapted basis

In a normal-first symbol the logarithmic factors are followed by
ordinary ambient covectors. In the sorted logarithmic basis its only
nonzero coefficient is the product of the omitted equations, times
the sign of the shuffle. -/
namespace BinomialPowerSums.CartierCrossing
noncomputable section
open KaehlerDifferential ProductLogResidue.SplitLaurent RelativeTopDeRham LogBoundary CrossingResidue
open scoped Classical ExteriorAlgebra
universe v
variable {K A S J : Type v} [Field K] [CommRing A] [CommRing S] [Algebra K A] [Algebra K S]
  [Algebra A S] [IsScalarTower K A S] {d : ℕ}
variable (p : A) [IsLocalization.Away p S] (normal : J ↪ Fin d)
variable (b : Module.Basis (Fin d) A Ω[A⁄K]) (r : J→A) (u : J→Sˣ)
variable (hr : ∀ i,algebraMap A S (r i)=(u i:S)) (hdt : ∀j,b (normal j)=D K A (r j))
local notation "B" => logBasis p normal b u
local notation "t" => chartFactor normal r

include hr hdt in
theorem map_regular_basis (i : Fin d) :
    KaehlerDifferential.map K K A S (b i)=algebraMap A S (t i) • B i := by
  by_cases h : ∃j,normal j=i
  · obtain ⟨j,rfl⟩ := h
    rw [chartFactor_normal,hr,logBasis_normal p normal b r u hr hdt,hdt,KaehlerDifferential.map_D,hr,dlog,
      ← mul_smul,(u j).mul_inv,one_smul]
  · rw [chartFactor_other normal r i h,map_one,one_smul,logBasis_other p normal b u i h]

/-- The ordered basis symbol has its marked logarithmic factors on
the left and genuine pullbacks of regular surviving covectors on the right. -/
def orderedBasisSymbol {w q:ℕ} (σ : Fin w→J) (s : Fin (w+q) ↪o Fin d) (T : SlotFamily (w+q) w) :
    ⋀[S]^(w+q) Ω[S⁄K] :=
  exteriorPower.ιMulti S (w+q) (Fin.append (fun i => dlog (K:=K) (u (σ i)))
    (fun i => KaehlerDifferential.map K K A S (b (survivorWedge s T.1 T.2.2 i).1)))

include hr hdt in
theorem orderedBasisSymbol_eq {w q:ℕ} (σ : Fin w→J) (s : Fin (w+q) ↪o Fin d) (T : SlotFamily (w+q) w)
    (hσ : ∀i,normal (σ i)=s (normalFirst T.1 T.2.2 (Fin.castAdd q i))) :
    orderedBasisSymbol b u σ s T =
      Equiv.Perm.sign (normalFirst T.1 T.2.2) •
        (algebraMap A S (monomial (fun j => t (s j)) Finset.univ T.1) •
          exteriorPower.ιMulti S (w+q) (fun j => B (s j))) := by
  let f (j : Fin (w+q)) : A := if j∈T.1 then 1 else t (s j)
  let v (j : Fin (w+q)) := algebraMap A S (f j) • B (s j)
  have hv : Fin.append (fun i => dlog (K:=K) (u (σ i)))
      (fun i => KaehlerDifferential.map K K A S (b (survivorWedge s T.1 T.2.2 i).1)) =
      v ∘ normalFirst T.1 T.2.2 := by
    funext j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simp only [Fin.append_left,Function.comp_apply,v,f,if_pos (normalFirst_left _ _ _),map_one,one_smul]
      rw [← hσ,logBasis_normal p normal b r u hr hdt]
    · simp only [Fin.append_right,Function.comp_apply,v,f,if_neg (normalFirst_right _ _ _)]
      exact map_regular_basis p normal b r u hr hdt _
  have hc : (∏ j, f j)=monomial (fun j => t (s j)) Finset.univ T.1 := by
    change (∏ j,if j∈T.1 then 1 else t (s j))=_
    rw [Finset.prod_ite,Finset.prod_const_one,one_mul,monomial,Finset.filter_notMem_eq_sdiff]
  rw [orderedBasisSymbol,hv,wedge_normalFirst]
  unfold v
  rw [AlternatingMap.map_smul_univ,← map_prod,hc]

end
end BinomialPowerSums.CartierCrossing
