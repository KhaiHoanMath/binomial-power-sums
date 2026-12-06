import BinomialPowerSums.CanonicalDzDifferential

/-! # The scalar commutator for the Katz–Oda sequence
Multiplication by a rational function commutes with the relative
differential. Its commutator with the absolute differential is its
ordinary derivative times insertion of dz after projection. -/

namespace BinomialPowerSums.ParameterCotangent
open UniversalExterior ProductLogResidue.SplitLaurent KaehlerDifferential RelativePeriodAlgebra
open scoped ExteriorAlgebra
noncomputable section
local notation "K" => RatFunc ℚ
variable {A : Type} [CommRing A] [Algebra ℚ A] [Algebra K A] [IsScalarTower ℚ K A]

omit [Algebra K A] [IsScalarTower ℚ K A] in
private theorem exactWedge_cons {q : ℕ} (a : A) (v : Fin q → A) :
    exactWedge ℚ (Fin.cons a v) = exteriorPower.ιMulti A (q+1)
      (Matrix.vecCons (D ℚ A a) (fun i => D ℚ A (v i))) := by
  apply congrArg (exteriorPower.ιMulti A (q+1))
  funext i
  exact Fin.cases rfl (fun _ => rfl) i

omit [IsScalarTower ℚ K A] in
private theorem project_exactWedge {q : ℕ} (v : Fin q → A) :
    baseProjection ℚ K A q (exactWedge ℚ v) = exactWedge K v := by
  simp only [baseProjection, exactWedge, exteriorPower.map_apply_ιMulti, Function.comp_def,
    map_D, Algebra.algebraMap_self_apply]

/-- The absolute differential satisfies the parameter product rule on an
arbitrary ℚ(z)-algebra, for every form and in every degree. -/
theorem absolute_d_scalar (q : ℕ) (c : K) (w : ⋀[A]^q Ω[A⁄ℚ]) :
    deRhamDifferential (A := ℚ) q (algebraMap K A c • w) =
      algebraMap K A c • deRhamDifferential (A := ℚ) q w +
      algebraMap K A (rationalParameter.deriv c) • canonicalWedgeDz q (baseProjection ℚ K A q w) := by
  let m (i : ℕ) (a : A) : (⋀[A]^i Ω[A⁄ℚ]) →+ (⋀[A]^i Ω[A⁄ℚ]) :=
    (a • LinearMap.id : (⋀[A]^i Ω[A⁄ℚ]) →ₗ[A] _).toAddMonoidHom
  let d := (deRhamDifferential (A := ℚ) (B := A) q).toAddMonoidHom
  let dzπ := ((canonicalWedgeDz (A := A) q).comp (baseProjection ℚ K A q)).toAddMonoidHom
  have h : d.comp (m q (algebraMap K A c)) =
      (m (q+1) (algebraMap K A c)).comp d +
        (m (q+1) (algebraMap K A (rationalParameter.deriv c))).comp dzπ := by
    apply ext_on_exact_generators («K» := ℚ)
    intro a v
    change deRhamDifferential q (algebraMap K A c • a • exactWedge ℚ v) =
      algebraMap K A c • deRhamDifferential q (a • exactWedge ℚ v) +
      algebraMap K A (rationalParameter.deriv c) • canonicalWedgeDz q (baseProjection ℚ K A q (a • exactWedge ℚ v))
    rw [smul_smul, d_exactWedge, d_exactWedge, map_smul, project_exactWedge, map_smul,
      canonicalWedgeDz_exactWedge, exactWedge_cons, exactWedge_cons, exactWedge_cons,
      Derivation.leibniz, absoluteD_scalar, AlternatingMap.map_vecCons_add,
      AlternatingMap.map_vecCons_smul, AlternatingMap.map_vecCons_smul, AlternatingMap.map_vecCons_smul,
      smul_comm a (algebraMap K A (rationalParameter.deriv c))]
    rfl
  exact DFunLike.congr_fun h w
end
end BinomialPowerSums.ParameterCotangent
