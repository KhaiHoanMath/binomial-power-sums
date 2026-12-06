import BinomialPowerSums.LogBoundarySplitWeights
import BinomialPowerSums.LogBoundaryGradedHomotopy
import BinomialPowerSums.LogBoundaryCohomology

/-! # Logarithmic comparison on the punctured split product

On actual relative Kähler exterior powers, projection away from the
principal Laurent part retracts onto the intrinsic logarithmic lattice.
The Euler vector field contracts the summand of exponent e after division
by e. This gives the de Rham comparison simultaneously in all degrees. -/

namespace BinomialPowerSums.LogBoundary.SplitDivisor
noncomputable section
open KaehlerDifferential ProductLogResidue ProductLogResidue.SplitLaurent LaurentPolynomial RelativeTopDeRham
open scoped ExteriorAlgebra LaurentPolynomial Polynomial Classical
variable {K A : Type*} [Field K] [CommRing A] [Algebra K A] {d : ℕ}
local notation "L" => A[T;T⁻¹]
local notation "P" => Polynomial A
local instance : IsScalarTower A P L := IsScalarTower.of_algebraMap_eq (fun x => (Polynomial.toLaurent_C x).symm)
local instance : IsScalarTower K P L :=
  IsScalarTower.of_algebraMap_eq fun x => by
    rw [IsScalarTower.algebraMap_apply K A P, ← IsScalarTower.algebraMap_apply A P L,
      ← IsScalarTower.algebraMap_apply K A L]

private def scaleLaurent (c : ℤ → K) : L →ₗ[K] L where
  toFun f := AddMonoidAlgebra.ofCoeff (Finsupp.onFinset f.coeff.support (fun e => c e • f.coeff e) (by
    intro e he
    contrapose! he
    rw [Finsupp.notMem_support_iff.mp he,smul_zero]))
  map_add' x y := AddMonoidAlgebra.ext (Finsupp.ext fun e => smul_add (c e) (x.coeff e) (y.coeff e))
  map_smul' k x := AddMonoidAlgebra.ext (Finsupp.ext fun e => smul_comm (c e) k (x.coeff e))

private theorem scale_coeff (c : ℤ → K) (x : L) (e : ℤ) : (scaleLaurent c x).coeff e = c e • x.coeff e := rfl

private theorem scale_commutes (b : Module.Basis (Fin d) A Ω[A⁄K]) (c : ℤ → K) (i : Fin (d+1)) :
    Function.Commute (scaleLaurent c) (frameDerivative (orderedFrame b) i) := by
  intro x
  ext e
  induction i using Fin.cases with
  | zero => rw [scale_coeff,frameDerivative_normal,frameDerivative_normal,scale_coeff,smul_comm]
  | succ i =>
    rw [scale_coeff,frameDerivative_tangent,frameDerivative_tangent,scale_coeff]
    exact ((frameDerivative b i).toLinearMap.map_smul (c e) (x.coeff e)).symm

/-- Weight a form's exponent-e Laurent part by an arbitrary scalar c(e). -/
private def multiplier (b : Module.Basis (Fin d) A Ω[A⁄K]) (c : ℤ → K) (n : ℕ) :
    (⋀[L]^n Ω[L⁄K]) →ₗ[K] (⋀[L]^n Ω[L⁄K]) :=
  let f := (formCoordinates (orderedFrame b) n).restrictScalars K
  let g : CoordinateForm (d+1) n L →ₗ[K] CoordinateForm (d+1) n L :=
    LinearMap.pi (fun s => (scaleLaurent (A:=A) c).comp (LinearMap.proj s))
  f.symm.toLinearMap.comp (g.comp f.toLinearMap)

private theorem multiplier_coord (b : Module.Basis (Fin d) A Ω[A⁄K]) (c : ℤ → K) (n : ℕ)
    (x : ⋀[L]^n Ω[L⁄K]) (s : Fin n ↪o Fin (d+1)) :
    formCoordinates (orderedFrame b) n (multiplier b c n x) s = scaleLaurent c (formCoordinates (orderedFrame b) n x s) :=
  congrFun ((formCoordinates (orderedFrame b) n).apply_symm_apply
    (fun j => scaleLaurent (A:=A) c (formCoordinates (orderedFrame b) n x j))) s

private theorem multiplier_d (b : Module.Basis (Fin d) A Ω[A⁄K]) (c : ℤ → K) (n : ℕ) (x : ⋀[L]^n Ω[L⁄K]) :
    multiplier b c (n+1) (frameExteriorD (orderedFrame b) n x) =
      frameExteriorD (orderedFrame b) n (multiplier b c n x) := by
  apply (formCoordinates (orderedFrame b) (n+1)).injective
  funext s
  rw [multiplier_coord,frameExteriorD_coords,frameExteriorD_coords]
  change scaleLaurent c (∑ i, (-1:ℤ)^i.val • frameDerivative (orderedFrame b) (s i)
      (formCoordinates (orderedFrame b) n x (omitDirection s i))) =
    ∑ i, (-1:ℤ)^i.val • frameDerivative (orderedFrame b) (s i)
      (formCoordinates (orderedFrame b) n (multiplier b c n x) (omitDirection s i))
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_zsmul,scale_commutes b c (s i),multiplier_coord]

/-- Truncate the Laurent expansions in the ordered logarithmic frame. -/
def projectLog (b : Module.Basis (Fin d) A Ω[A⁄K]) (n : ℕ) :=
  multiplier b (fun e => if e < 0 then 0 else 1) n

theorem projectLog_mem (b : Module.Basis (Fin d) A Ω[A⁄K]) (n : ℕ) (x : ⋀[L]^n Ω[L⁄K]) :
    projectLog b n x ∈ weight (A:=P) (divisorEquation A) n 1 := by
  rw [logarithmic_iff b]
  intro s e he
  simp only [projectLog,multiplier_coord,scale_coeff,if_pos he,zero_smul]

theorem projectLog_fixed (b : Module.Basis (Fin d) A Ω[A⁄K]) (n : ℕ) (x : ⋀[L]^n Ω[L⁄K])
    (hx : x ∈ weight (A:=P) (divisorEquation A) n 1) : projectLog b n x = x := by
  apply (formCoordinates (orderedFrame b) n).injective
  funext s
  ext e
  rw [projectLog,multiplier_coord,scale_coeff]
  by_cases he : e < 0
  · simp [he,(logarithmic_iff b n x).mp hx s e he]
  · simp [he]

theorem projectLog_d (b : Module.Basis (Fin d) A Ω[A⁄K]) (n : ℕ) (x : ⋀[L]^n Ω[L⁄K]) :
    projectLog b (n+1) (frameExteriorD (orderedFrame b) n x) = frameExteriorD (orderedFrame b) n (projectLog b n x) :=
  multiplier_d b _ n x

private theorem frameLie_zero (b : Module.Basis (Fin d) A Ω[A⁄K]) (n : ℕ) (x : ⋀[A]^n Ω[A⁄K]) :
    frameLie b (0:Derivation K A A) n x = 0 := by
  apply (formCoordinates b n).injective
  funext s
  rw [frameLie_coeff,map_zero]
  rfl

private theorem euler_cartan (b : Module.Basis (Fin d) A Ω[A⁄K])
    (hb : ∀ i j, Function.Commute (frameDerivative b i) (frameDerivative b j))
    (n : ℕ) (x : ⋀[L]^n Ω[L⁄K]) :
    cartanAll (orderedFrame b) (frameDerivative (orderedFrame b) 0) n x =
      frameLie (orderedFrame b) (frameDerivative (orderedFrame b) 0) n x := by
  let E := frameDerivative (orderedFrame b) 0
  let hE := orderedFrame_commutes b hb
  let F := LiftAction.ofCommuting (orderedFrame b) E (hE 0)
  let Z := LiftAction.ofCommuting (orderedFrame b) (0:Derivation K L L) (fun i x => (map_zero _).symm)
  have h : ∀ z : K, E (algebraMap K L z) = (0:Derivation K L L) (algebraMap K L z) := E.map_algebraMap
  have hv : verticalDifference E (0:Derivation K L L) h = E := by
    apply Derivation.ext
    intro x
    change E x - 0 = E x
    exact sub_zero _
  have he := lift_difference hE F Z h n x
  change frameLie _ E n x - frameLie _ (0:Derivation K L L) n x = cartanAll _ _ n x at he
  rw [hv,frameLie_zero,sub_zero] at he
  exact he.symm

private def inverseNegative (e : ℤ) : K := if e<0 then (e:K)⁻¹ else 0

private theorem cartan_principal [CharZero K] (b : Module.Basis (Fin d) A Ω[A⁄K])
    (hb : ∀ i j, Function.Commute (frameDerivative b i) (frameDerivative b j))
    (n : ℕ) (x : ⋀[L]^n Ω[L⁄K]) :
    cartanAll (orderedFrame b) (frameDerivative (orderedFrame b) 0) n
      (multiplier b inverseNegative n x) = x - projectLog b n x := by
  rw [euler_cartan b hb]
  apply (formCoordinates (orderedFrame b) n).injective
  funext s
  ext e
  rw [frameLie_coeff,frameDerivative_normal,multiplier_coord,scale_coeff,map_sub]
  change _ = (formCoordinates (orderedFrame b) n x s).coeff e - (formCoordinates (orderedFrame b) n (projectLog b n x) s).coeff e
  rw [projectLog,multiplier_coord,scale_coeff,← Int.cast_smul_eq_zsmul K]
  by_cases he : e<0
  · have h : (e:K) ≠ 0 := Int.cast_ne_zero.mpr (ne_of_lt he)
    simp [inverseNegative,he,smul_smul,h]
  · simp [inverseNegative,he]

/-- Contract the principal part of a genuine exterior form using the Euler field. -/
def principalHomotopy (b : Module.Basis (Fin d) A Ω[A⁄K]) (n : ℕ) :
    (⋀[L]^(n+1) Ω[L⁄K]) →ₗ[K] (⋀[L]^n Ω[L⁄K]) :=
  ((contraction (frameDerivative (orderedFrame b) 0) n).restrictScalars K).comp (multiplier b inverseNegative (n+1))

/-- This is the full positive-degree chain homotopy on the punctured product. -/
theorem logarithmic_homotopy [CharZero K] (b : Module.Basis (Fin d) A Ω[A⁄K])
    (hb : ∀ i j, Function.Commute (frameDerivative b i) (frameDerivative b j))
    (n : ℕ) (x : ⋀[L]^(n+1) Ω[L⁄K]) :
    frameExteriorD (orderedFrame b) n (principalHomotopy b n x) +
      principalHomotopy b (n+1) (frameExteriorD (orderedFrame b) (n+1) x) = x - projectLog b (n+1) x := by
  have h := cartan_principal b hb (n+1) x
  change frameExteriorD (orderedFrame b) n (principalHomotopy b n x) +
    contraction (frameDerivative (orderedFrame b) 0) (n+1)
      (frameExteriorD (orderedFrame b) (n+1) (multiplier b inverseNegative (n+1) x)) = _ at h
  rw [← multiplier_d] at h
  exact h

/-- In degree zero there is only the homotopy of the differential. -/
theorem logarithmic_homotopy_zero [CharZero K] (b : Module.Basis (Fin d) A Ω[A⁄K])
    (hb : ∀ i j, Function.Commute (frameDerivative b i) (frameDerivative b j)) (x : ⋀[L]^0 Ω[L⁄K]) :
    principalHomotopy b 0 (frameExteriorD (orderedFrame b) 0 x) = x - projectLog b 0 x := by
  have h := cartan_principal b hb 0 x
  change contraction (frameDerivative (orderedFrame b) 0) 0 (frameExteriorD (orderedFrame b) 0 (multiplier b inverseNegative 0 x)) = _ at h
  rw [← multiplier_d] at h
  exact h

/-- Every positive-degree de Rham class has an intrinsic logarithmic
representative, with the primitive of the difference given explicitly. -/
theorem exists_logarithmic_representative [CharZero K] (b : Module.Basis (Fin d) A Ω[A⁄K])
    (hb : ∀ i j, Function.Commute (frameDerivative b i) (frameDerivative b j))
    (n : ℕ) (x : ⋀[L]^(n+1) Ω[L⁄K]) (hx : frameExteriorD (orderedFrame b) (n+1) x = 0) :
    ∃ y ∈ weight (A:=P) (divisorEquation A) (n+1) 1,
      frameExteriorD (orderedFrame b) (n+1) y = 0 ∧ ∃ z, frameExteriorD (orderedFrame b) n z = x-y := by
  refine ⟨projectLog b (n+1) x,projectLog_mem b _ _,?_,principalHomotopy b n x,?_⟩
  · rw [← projectLog_d,hx,map_zero]
  · simpa only [hx,map_zero,add_zero] using logarithmic_homotopy b hb n x

/-- A logarithmic form exact on the punctured product already has a
logarithmic primitive. -/
theorem exists_logarithmic_primitive (b : Module.Basis (Fin d) A Ω[A⁄K])
    (n : ℕ) (x : ⋀[L]^(n+1) Ω[L⁄K]) (hx : x ∈ weight (A:=P) (divisorEquation A) (n+1) 1)
    (z : ⋀[L]^n Ω[L⁄K]) (hz : frameExteriorD (orderedFrame b) n z = x) :
    ∃ y ∈ weight (A:=P) (divisorEquation A) n 1, frameExteriorD (orderedFrame b) n y = x := by
  refine ⟨projectLog b n z,projectLog_mem b _ _,?_⟩
  rw [← projectLog_d,hz,projectLog_fixed b _ _ hx]

/-- The inclusion of the logarithmic lattice induces a linear isomorphism
on positive-degree de Rham cohomology. -/
def logarithmicCohomEquiv [CharZero K] (b : Module.Basis (Fin d) A Ω[A⁄K])
    (hb : ∀ i j, Function.Commute (frameDerivative b i) (frameDerivative b j)) (n : ℕ) :
    subcomplexCohom (frameExteriorD (orderedFrame b) n) (frameExteriorD (orderedFrame b) (n+1))
      (weightSpace (A:=P) (divisorEquation A) n 1) (weightSpace (A:=P) (divisorEquation A) (n+1) 1) ≃ₗ[K]
    FaceStratumCech.LinearCohom (frameExteriorD (orderedFrame b) n) (frameExteriorD (orderedFrame b) (n+1)) :=
  inclusionCohomEquiv _ _ _ _ (exists_logarithmic_representative b hb n)
    (fun x hx _ => exists_logarithmic_primitive b n x hx)

/-- In degree zero, every closed function already belongs to the
logarithmic lattice. -/
theorem closed_function_logarithmic [CharZero K] (b : Module.Basis (Fin d) A Ω[A⁄K])
    (hb : ∀ i j, Function.Commute (frameDerivative b i) (frameDerivative b j)) (x : ⋀[L]^0 Ω[L⁄K])
    (hx : frameExteriorD (orderedFrame b) 0 x = 0) : x ∈ weight (A:=P) (divisorEquation A) 0 1 := by
  have h := logarithmic_homotopy_zero b hb x
  rw [hx,map_zero] at h
  rw [sub_eq_zero.mp h.symm]
  exact projectLog_mem b _ _

end
end BinomialPowerSums.LogBoundary.SplitDivisor
