import BinomialPowerSums.JetOrbitTaylor
import BinomialPowerSums.CompanionJetsTower
import BinomialPowerSums.SeedTranscendence

/-!
# Simultaneous derivative blocks of independent solution columns

For a fixed observation vector, order the independent solution columns.
The stabilizer of the preceding span supplies the next independent
block over a field containing all derivatives of every earlier column.
In particular, adjoining all the prescribed blocks at once is valid.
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
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 5000

variable {m n r : ℕ} {E : Type} [Field E] [Algebra K E] [Algebra ℂ E]
  [Differential E] [IsScalarTower ℂ K E] [DifferentialAlgebra K E] {B : Frame n E}
  {h : Fin r → ℕ} {χ : Fin r → ℂ}

open ComplexSeed SeedScalarProductRankContinuation SeedFactorialContinuation

/-- Coordinates preceding the given position, in the same order. -/
def preceding (i : Fin m) : Fin i.val → Fin m :=
  fun j => ⟨j.val,j.isLt.trans i.isLt⟩

def columnSpan (x : Fin m → Fin n → ℂ) (i : Fin m) : Submodule ℂ (Fin n → ℂ) :=
  Submodule.span ℂ (Set.range (x ∘ preceding i))

variable {x : Fin m → Fin n → ℂ}

theorem columnSpan_rank (hx : LinearIndependent ℂ x) (i : Fin m) :
    finrank ℂ (columnSpan x i) = i.val := by
  have hi : Function.Injective (preceding i) := fun _ _ he => Fin.ext (congrArg (fun k : Fin m => k.val) he)
  rw [columnSpan,finrank_span_eq_card (hx.comp _ hi),Fintype.card_fin]

theorem columnSpan_excludes (hx : LinearIndependent ℂ x) (i : Fin m) :
    x i ∉ columnSpan x i := by
  rw [columnSpan,Set.range_comp]
  apply hx.notMem_span_image
  rintro ⟨j,hj⟩
  have he : j.val = i.val := congrArg Fin.val hj
  exact j.isLt.ne he

theorem columnSpan_contains {i j : Fin m} (hj : j < i) : x j ∈ columnSpan x i :=
  Submodule.subset_span ⟨⟨j.val,hj⟩,rfl⟩

/-- The complete ordered list of prescribed homogeneous jets under the
classical image assumption. -/
theorem GaloisProperties.classical_columns (hb : GaloisProperties B h χ)
    (hg : ClassicalImage r B) (hx : LinearIndependent ℂ x)
    {v : Fin n → K} (hne : ∀ i, B.value v (x i) ≠ 0) (hs : Even r → 2 * m < n) :
    AlgebraicIndependent K (fun z : Σ i : Fin m, Fin (blockLength n r i.val) =>
      Differential.deriv^[z.2.val] (B.value v (x z.1))) := by
  let f := fun i : Fin m => fun j : Fin (blockLength n r i.val) =>
    Differential.deriv^[j.val] (B.closed.value v (x i))
  have hi (i : Fin m) : AlgebraicIndependent (B.earlier (columnSpan x i)) (f i) := by
    have ha := hb.classical_relative hg (columnSpan x i) (columnSpan_excludes hx i) (hne i)
      (fun he => by rw [columnSpan_rank hx]; have := hs he; omega)
    rw [columnSpan_rank hx] at ha
    exact ha
  have hj := CompanionJets.independent_blocks f (fun i => B.earlier (columnSpan x i))
    id Function.injective_id (fun i j hj k =>
      B.earlier_derivatives (columnSpan x i) v (columnSpan_contains hj) k.val) hi
  have hmap := hj.map' (f:=B.field.val) B.field.val.injective
  convert hmap using 1 <;> try rfl
  funext z
  change _ = B.field.val (Differential.deriv^[z.2.val] (B.closed.value v (x z.1)))
  rw [← B.value_iterate,← B.closed.value_iterate,B.closed_value]
  rfl

section Basis
variable {V : Type} [AddCommGroup V] [Module ℂ V]
    {u : ℕ → ℂ} {hm : Least u n} {hn : 0 < n} {b : Module.Basis (Fin n) ℂ V}
    {y : V →ₗ[ℂ] E} {hi : Function.Injective y}
    {hc : ∀ a : E, a′ = 0 ↔ ∃ c : ℂ,a = algebraMap ℂ E c}
    {he : ∀ w : V, ∀ R : Fin (n+1) → K, (∑ i,R i • jet u i.val) = 0 →
      (∑ i,algebraMap K E (R i) * Differential.deriv^[i.val] (y w)) = 0}

theorem makeFrame_columns (hb : GaloisProperties (makeFrame hm hn b y hi hc he) h χ)
    (hg : ClassicalImage r (makeFrame hm hn b y hi hc he)) (hs : Even r → 2 * m < n)
    (w : Fin m → V) (hw : LinearIndependent ℂ (fun i => y (w i))) :
    AlgebraicIndependent K (fun z : Σ i : Fin m, Fin (blockLength n r i.val) =>
      Differential.deriv^[z.2.val] (y (w z.1))) := by
  have hv : LinearIndependent ℂ w := LinearIndependent.of_comp y hw
  have hx := hv.map' b.equivFun.toLinearMap (LinearMap.ker_eq_bot.mpr b.equivFun.injective)
  have heq (i : Fin m) := value_first (hm:=hm) (hn:=hn) (b:=b) (y:=y)
    (hi:=hi) (hc:=hc) (he:=he) (w i)
  have ha := hb.classical_columns hg hx (v:=Pi.single ⟨0,hn⟩ 1)
    (fun i => (heq i).symm ▸ hw.ne_zero i) hs
  convert ha using 1
  funext z
  exact congrArg (Differential.deriv^[z.2.val]) (heq z.1).symm

end Basis

end
end BinomialPowerSums.SeedGalois
