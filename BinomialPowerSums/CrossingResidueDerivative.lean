import BinomialPowerSums.CartierCrossingFrame

/-! # Differentiating the complementary factors of a residue coefficient

A normal basis wedge lifted from a stratum gains precisely one
ordinary factor when it is differentiated in a new direction.
A derivative in a different coordinate kills every existing factor. -/
namespace BinomialPowerSums.CartierCrossing
noncomputable section
open KaehlerDifferential ProductLogResidue.SplitLaurent LogBoundary
open scoped Classical
variable {K A S J : Type*} [Field K] [CommRing A] [CommRing S] [Algebra K A] [Algebra K S]
  [Algebra A S] [IsScalarTower K A S] {d : ℕ}
variable (normal : J ↪ Fin d) (b : Module.Basis (Fin d) A Ω[A⁄K]) (r : J→A)
variable (hdt : ∀ i, b (normal i) = D K A (r i))

include hdt in
theorem factor_derivative_off (i j : Fin d) (h : i≠j) :
    frameDerivative b i (chartFactor normal r j)=0 := by
  by_cases hj : ∃v,normal v=j
  · obtain ⟨v,rfl⟩ := hj
    rw [chartFactor_normal]
    change b.coord i (D K A (r v))=0
    rw [← hdt,Module.Basis.coord_apply,Module.Basis.repr_self,Finsupp.single_eq_of_ne' h.symm]
  · rw [chartFactor_other normal r j hj,Derivation.map_one_eq_zero]

include hdt in
theorem complementary_product_closed (i : Fin d) (L : Finset (Fin d)) (hi : i∉L) :
    frameDerivative b i (∏ j∈L,chartFactor normal r j)=0 := by
  induction L using Finset.induction_on with
  | empty => simp
  | @insert j L hj ih =>
    rw [Finset.mem_insert] at hi
    rw [Finset.prod_insert hj,Derivation.leibniz,ih (fun h => hi (Or.inr h)),
      factor_derivative_off normal b r hdt i j (fun h => hi (Or.inl h)),smul_zero,smul_zero,add_zero]

include hdt in
/-- The dual logarithmic vector field inserts the previously omitted
coordinate factor and differentiates the lifted face coefficient. -/
theorem differentiate_residue_coefficient (p : A) [IsLocalization.Away p S] (u : J→Sˣ)
    (hr : ∀ j,algebraMap A S (r j)=(u j:S)) (a : A) (i : Fin d) (L : Finset (Fin d)) (hi : i∉L) :
    frameDerivative (logBasis p normal b u) i
        (algebraMap A S ((∏ j∈L,chartFactor normal r j)*a)) =
      algebraMap A S ((∏ j∈insert i L,chartFactor normal r j)*frameDerivative b i a) := by
  rw [frameDerivative_chart p normal b r u hr,Derivation.leibniz,complementary_product_closed normal b r hdt i L hi,
    smul_zero,add_zero,smul_eq_mul,Finset.prod_insert hi,mul_assoc]

end
end BinomialPowerSums.CartierCrossing
