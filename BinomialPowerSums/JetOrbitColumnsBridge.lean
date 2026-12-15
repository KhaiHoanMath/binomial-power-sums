import BinomialPowerSums.JetOrbitColumns
import BinomialPowerSums.JetOrbitUpper
import BinomialPowerSums.JetOrbitTransport

/-!
# Descent of the earlier-column field

The field in the stabilizer calculation equals the field generated
by all earlier scalar derivatives after embedding in the ambient
solution field. This equality transfers both independence and
dependence, including the sharp upper bound from the pairing.
-/

namespace BinomialPowerSums.SeedGalois

open Module TensorChains SeedJordan UnipotentOrbit ComplexSeed
open FifthComplex (K L)
open scoped Differential RatFunc LaurentSeries
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] FifthComplex.parameter
attribute [local instance] Frame.baseAlgebra Frame.inclusionAlgebra Frame.baseTower
  Frame.differential Frame.differentialAlgebra Frame.constantAlgebra Frame.constantTower
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 8000

section Maps
open CompanionJets

variable {F A B : Type} [Field F] [Field A] [Field B] [Algebra F A] [Algebra F B]
    {ι : Type}

theorem column_map_iff (S : IntermediateField F A) (φ : A →ₐ[F] B) (x : ι → A) :
    AlgebraicIndependent (S.map φ) (φ ∘ x) ↔ AlgebraicIndependent S x :=
  (independent_map_iff φ S x).symm

theorem previous_map (φ : A →ₐ[F] B) (y : ι → ℕ → A) (ord : ι → ℕ) (i : ι) :
    (previous F y ord i).map φ = previous F (fun j k => φ (y j k)) ord i := by
  rw [previous,previous,IntermediateField.adjoin_map]
  congr 1
  ext z
  constructor
  · rintro ⟨_,⟨j,hj,k,rfl⟩,rfl⟩
    exact ⟨j,hj,k,rfl⟩
  · rintro ⟨j,hj,k,rfl⟩
    exact ⟨_,⟨j,hj,k,rfl⟩,rfl⟩

end Maps

variable {m n r : ℕ} {E : Type} [Field E] [Algebra K E] [Algebra ℂ E]
  [Differential E] [IsScalarTower ℂ K E] [DifferentialAlgebra K E] {B : Frame n E}
  {h : Fin r → ℕ} {χ : Fin r → ℂ}

theorem Frame.closed_iterate (C : Frame n E) (v : Fin n → K) (x : Fin n → ℂ) (i : ℕ) :
    C.field.val (Differential.deriv^[i] (C.closed.value v x)) =
      Differential.deriv^[i] (C.value v x) := by
  rw [← C.closed.value_iterate,← C.value_iterate,C.closed_value]
  rfl

theorem Frame.earlier_eq_previous (C : Frame n E) (x : Fin m → Fin n → ℂ)
    (v : Fin n → K) (y : Fin m → ℕ → E)
    (hv : ∀ i k, Differential.deriv^[k] (C.value v (x i)) = y i k)
    (hw : ∀ i u, C.value u (x i) = ∑ k, u k • y i k.val) (i : Fin m) :
    (C.earlier (columnSpan x i)).map C.field.val =
      CompanionJets.previous K y Fin.val i := by
  let A := CompanionJets.previous K y Fin.val i
  have hy {j : Fin m} (hj : j.val < i.val) (k : ℕ) : y j k ∈ A :=
    IntermediateField.subset_adjoin _ _ ⟨j,hj,k,rfl⟩
  apply le_antisymm
  · rw [Frame.earlier,IntermediateField.adjoin_map]
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨_,⟨u,w,hw',rfl⟩,rfl⟩
    rw [C.closed_value]
    change C.value u w ∈ A
    unfold columnSpan at hw'
    induction hw' using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨k,rfl⟩ := hz
      rw [Function.comp_apply,hw]
      apply IntermediateField.sum_mem
      intro j _
      rw [Algebra.smul_def]
      exact A.mul_mem (A.algebraMap_mem _) (hy k.isLt _)
    | zero => rw [map_zero]; exact A.zero_mem
    | add _ _ _ _ ha hb => rw [map_add]; exact A.add_mem ha hb
    | smul a _ _ ha =>
      rw [map_smul,Algebra.smul_def,IsScalarTower.algebraMap_apply ℂ K E]
      exact A.mul_mem (A.algebraMap_mem _) ha
  · unfold CompanionJets.previous
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨j,hj,k,rfl⟩
    exact ⟨_,C.earlier_derivatives (columnSpan x i) v (columnSpan_contains hj) k,
      (C.closed_iterate v (x j) k).trans (hv j k)⟩

section Basis
variable {V : Type} [AddCommGroup V] [Module ℂ V]
    {u : ℕ → ℂ} {hm : Least u n} {hn : 0 < n} {b : Module.Basis (Fin n) ℂ V}
    {y : V →ₗ[ℂ] E} {hi : Function.Injective y}
    {hc : ∀ a : E, a′ = 0 ↔ ∃ c : ℂ,a = algebraMap ℂ E c}
    {he : ∀ w : V, ∀ R : Fin (n+1) → K, (∑ i,R i • jet u i.val) = 0 →
      (∑ i,algebraMap K E (R i) * Differential.deriv^[i.val] (y w)) = 0}

omit [IsScalarTower ℂ K E] in
theorem makeFrame_observation (w : V) (v : Fin n → K) :
    (makeFrame hm hn b y hi hc he).value v (b.equivFun w) = functional (y w) v := by
  change _ = vectorMap y hc w v
  rw [Frame.value,Fintype.linearCombination_apply]
  conv_rhs => rw [← b.sum_repr w,map_sum,Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul]
  rfl

end Basis

end
end BinomialPowerSums.SeedGalois
