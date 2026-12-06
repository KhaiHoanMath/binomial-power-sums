import BinomialPowerSums.CrossingResidueDerivative
import BinomialPowerSums.CrossingResidueCoefficients
import BinomialPowerSums.CrossingResidueShuffle

/-! # Differentiating a residue monomial after insertion of a new slot

This computes a single term of the exterior differential on a
representative in the squarefree presentation of the pole weight. -/

namespace BinomialPowerSums.CrossingResidue
noncomputable section
open CartierCrossing ProductLogResidue.SplitLaurent RelativeTopDeRham KaehlerDifferential
open scoped Classical ExteriorAlgebra
variable {n d : ℕ}

private theorem omitComplement (i : Fin (n+1)) (T : Finset (Fin n)) :
    Finset.univ \ T.map i.succAboveEmb = insert i ((Finset.univ\T).map i.succAboveEmb) := by
  ext j
  refine Fin.succAboveCases i ?_ (fun a => ?_) j
  · simp
  · have h : i.succAboveEmb a ≠ i := i.succAbove_ne a
    simp only [Finset.mem_sdiff,Finset.mem_univ,true_and,Finset.mem_insert,← Fin.coe_succAboveEmb,Finset.mem_map',h,false_or]

private theorem monomial_ambient {A : Type*} [CommRing A] (t : Fin d→A)
    (s : Fin n ↪o Fin d) (T : Finset (Fin n)) :
    monomial (fun j => t (s j)) Finset.univ T = ∏j∈(Finset.univ\T).map s.toEmbedding,t j := by
  rw [Finset.prod_map]
  rfl

variable {K A S J : Type*} [Field K] [CommRing A] [CommRing S] [Algebra K A] [Algebra K S]
  [Algebra A S] [IsScalarTower K A S]

/-- Differentiating a term in the cofactor minor inserts the new
regular factor into the squarefree monomial of the large wedge. -/
theorem derivative_omitted_monomial (p:A) [IsLocalization.Away p S] (normal : J ↪ Fin d)
    (b : Module.Basis (Fin d) A Ω[A⁄K]) (r : J→A) (u : J→Sˣ)
    (hr : ∀ j,algebraMap A S (r j)=(u j:S)) (hdt : ∀ j,b (normal j)=D K A (r j))
    (a:A) (s : Fin (n+1) ↪o Fin d) (i : Fin (n+1)) (T : Finset (Fin n)) :
    frameDerivative (logBasis p normal b u) (s i) (algebraMap A S
       (monomial (fun j => chartFactor normal r (omitDirection s i j)) Finset.univ T*a)) =
      algebraMap A S (monomial (fun j => chartFactor normal r (s j)) Finset.univ
        (T.map i.succAboveEmb)*frameDerivative b (s i) a) := by
  let L := (Finset.univ\T).map (omitDirection s i).toEmbedding
  have hL : s i∉L := by
    rintro h
    obtain ⟨j,_,he⟩ := Finset.mem_map.mp h
    exact i.succAbove_ne j (s.injective he)
  rw [monomial_ambient,monomial_ambient,differentiate_residue_coefficient normal b r hdt p u hr a (s i) L hL,
    omitComplement,Finset.map_insert,Finset.map_map]
  rfl

/-- In each ordered wedge, the ordinary de Rham differential of a lifted
residue representative is the signed sum of the derivatives of its face
coefficients. Each coefficient carries the correct complementary monomial
of the resulting exterior wedge. -/
theorem exteriorD_residue_coefficients (p:A) [IsLocalization.Away p S] (normal : J ↪ Fin d)
    (b : Module.Basis (Fin d) A Ω[A⁄K]) (r : J→A) (u : J→Sˣ)
    (hr : ∀ j,algebraMap A S (r j)=(u j:S)) (hdt : ∀ j,b (normal j)=D K A (r j))
    (w : ℕ) (c : (s : Fin n ↪o Fin d) → Stratum (Finset.univ : Finset (Fin n)) w → A)
    (x : ⋀[S]^n Ω[S⁄K]) (hx : ∀ s,formCoordinates (logBasis p normal b u) n x s =
      algebraMap A S (insertSum (fun j => chartFactor normal r (s j)) Finset.univ w (c s)))
    (s : Fin (n+1) ↪o Fin d) :
    formCoordinates (logBasis p normal b u) (n+1) (frameExteriorD (logBasis p normal b u) n x) s =
      ∑ i : Fin (n+1), (-1:ℤ)^i.val • ∑ T : Stratum (Finset.univ : Finset (Fin n)) w,
        algebraMap A S (monomial (fun j => chartFactor normal r (s j)) Finset.univ (T.1.map i.succAboveEmb) *
          frameDerivative b (s i) (c (omitDirection s i) T)) := by
  rw [frameExteriorD_coords]
  change (∑ i : Fin (n+1), (-1:ℤ)^i.val • frameDerivative (logBasis p normal b u) (s i)
    (formCoordinates (logBasis p normal b u) n x (omitDirection s i))) = _
  apply Finset.sum_congr rfl
  intro i _
  apply congrArg (((-1:ℤ)^i.val) • ·)
  rw [hx]
  change frameDerivative (logBasis p normal b u) (s i) (algebraMap A S
    (∑ T : Stratum (Finset.univ : Finset (Fin n)) w,
      monomial (fun j => chartFactor normal r (omitDirection s i j)) Finset.univ T.1 * c (omitDirection s i) T)) = _
  rw [map_sum,map_sum]
  exact Finset.sum_congr rfl (fun T _ => derivative_omitted_monomial p normal b r u hr hdt _ s i T.1)

end
end BinomialPowerSums.CrossingResidue
