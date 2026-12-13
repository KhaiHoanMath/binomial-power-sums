import BinomialPowerSums.TorusResidue
import BinomialPowerSums.RelativeTopDeRham
import BinomialPowerSums.UnitCharacterDerivation
import Mathlib.Algebra.GroupWithZero.Units.Basic

/-! # Laurent characters in the actual split-torus coordinate algebra

Every regular function on the principal-open torus is a finite Laurent
sum. The map below uses the actual coordinate units of that localization.
-/

namespace BinomialPowerSums.TorusLaurentDensities
open RelativeTopDeRham RelativePeriodAlgebra TorusResidue
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {K : Type} [Field K] {d : ℕ}

abbrev PolynomialRing (K : Type) [Field K] (d : ℕ) := MvPolynomial (Index d 0) K
abbrev Ring (K : Type) [Field K] (d : ℕ) := OpenRing (1 : PolynomialRing K d)

def coordinateUnit (i : Fin d) : (Ring K d)ˣ :=
  (torus_coordinate_isUnit (1 : PolynomialRing K d) i).unit

@[simp] theorem coordinateUnit_val (i : Fin d) :
    (coordinateUnit (K := K) i : Ring K d) =
      RelativeTopDeRham.coordinate (1 : PolynomialRing K d) (.inl i) :=
  IsUnit.unit_spec _

def character (m : Fin d → ℤ) : (Ring K d)ˣ := ∏ i, coordinateUnit i ^ m i

@[simp] theorem character_zero : character (K := K) (0 : Fin d → ℤ)=1 := by
  simp [character]

theorem character_add (m l : Fin d → ℤ) :
    character (K := K) (m+l)=character m*character l := by
  simp only [character,Pi.add_apply,zpow_add,Finset.prod_mul_distrib]

def characterHom : Multiplicative (Fin d → ℤ) →* Ring K d where
  toFun m := (character (K := K) m.toAdd : Ring K d)
  map_one' := by exact congrArg Units.val (character_zero (K := K) (d := d))
  map_mul' m l := by exact congrArg Units.val (character_add (K := K) m.toAdd l.toAdd)

/-- Substitute the genuine invertible coordinate functions in a Laurent
polynomial. -/
def evaluate : Laurent K d →ₐ[K] Ring K d :=
  AddMonoidAlgebra.lift K (Ring K d) (Fin d → ℤ) characterHom

@[simp] theorem evaluate_single (m : Fin d → ℤ) (a : K) :
    evaluate (AddMonoidAlgebra.single m a) = a • (character (K := K) m : Ring K d) :=
  AddMonoidAlgebra.lift_single _ _ _

private def polynomialLift : PolynomialRing K d →ₐ[K] Laurent K d :=
  MvPolynomial.aeval (Sum.elim
    (fun i : Fin d => AddMonoidAlgebra.single (Pi.single i 1) (1:K))
    (fun i : Fin 0 => Fin.elim0 i))

private theorem evaluate_polynomialLift (p : PolynomialRing K d) :
    evaluate (polynomialLift p) = algebraMap (PolynomialRing K d) (Ring K d) p := by
  have h : evaluate.comp polynomialLift = IsScalarTower.toAlgHom K (PolynomialRing K d) (Ring K d) := by
    ext i
    cases i with
    | inl i => simp [polynomialLift,character,Pi.single_apply,RelativeTopDeRham.coordinate]
    | inr i => exact Fin.elim0 i
  exact AlgHom.congr_fun h p

private theorem character_constant_nat (n : ℕ) :
    (character (K := K) (fun _ : Fin d => (n:ℤ)) : Ring K d) =
      (algebraMap (PolynomialRing K d) (Ring K d) (polarPolynomial (1 : PolynomialRing K d)))^n := by
  simp [character,polarPolynomial,← Finset.prod_pow,RelativeTopDeRham.coordinate]

/-- Laurent characters span the actual localization; this is not a formal
Laurent model introduced in place of its coordinate algebra. -/
theorem evaluate_surjective : Function.Surjective (evaluate (K := K) (d := d)) := by
  intro a
  obtain ⟨n,p,hp⟩ := IsLocalization.Away.surj (polarPolynomial (1 : PolynomialRing K d)) a
  let m : Fin d → ℤ := fun _ => (n:ℤ)
  refine ⟨polynomialLift p * AddMonoidAlgebra.single (-m) 1, ?_⟩
  apply (IsLocalization.Away.algebraMap_isUnit (polarPolynomial (1 : PolynomialRing K d))).pow n |>.mul_right_inj.mp
  rw [mul_comm _ a,hp,map_mul,evaluate_polynomialLift,evaluate_single,one_smul]
  rw [← character_constant_nat n]
  change (character (K := K) m : Ring K d) * (algebraMap _ _ p * (character (K := K) (-m) : Ring K d))=_
  rw [mul_left_comm,← Units.val_mul,← character_add,add_neg_cancel,character_zero,Units.val_one,mul_one]

private def logDerivative (i : Fin d) : Derivation K (Ring K d) (Ring K d) :=
  (coordinateUnit (K := K) i : Ring K d) • fiberDerivative (polarPolynomial (1 : PolynomialRing K d)) (.inl i)

private theorem logDerivative_coordinate (i j : Fin d) :
    logDerivative i (coordinateUnit (K := K) j : Ring K d)=
      (if i=j then 1 else 0)*(coordinateUnit (K := K) j : Ring K d) := by
  classical
  by_cases h : i=j
  · subst j
    simp [logDerivative,RelativeTopDeRham.coordinate,Algebra.smul_def]
  · simp [logDerivative,RelativeTopDeRham.coordinate,h]

/-- The logarithmic fiber derivative has the expected integer eigenvalue
on every genuine Laurent character. -/
theorem logDerivative_character (i : Fin d) (m : Fin d → ℤ) :
    logDerivative i (character (K := K) m : Ring K d)=(m i : Ring K d)*(character (K := K) m : Ring K d) := by
  classical
  have h := UnitCharacterDerivation.product_eigen (logDerivative (K := K) i) Finset.univ
    (fun j => ((coordinateUnit j ^ m j : (Ring K d)ˣ) : Ring K d))
    (fun j => (m j : Ring K d)*(if i=j then 1 else 0)) (by
      intro j _
      exact UnitCharacterDerivation.integer_eigen _ _ _ (logDerivative_coordinate i j) _)
  simpa only [character,Units.coe_prod,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq,
    Finset.mem_univ,if_true] using h

private theorem derivative_primitive (i : Fin d) (m : Fin d → ℤ) :
    fiberDerivative (polarPolynomial (1 : PolynomialRing K d)) (.inl i)
      ((coordinateUnit (K := K) i : Ring K d)*(character (K := K) m : Ring K d)) =
        ((m i+1:ℤ) : Ring K d)*(character (K := K) m : Ring K d) := by
  rw [Derivation.leibniz]
  change logDerivative i (character (K := K) m : Ring K d) +
    (character (K := K) m : Ring K d)*fiberDerivative _ (.inl i) (coordinateUnit (K := K) i : Ring K d)=_
  rw [logDerivative_character,coordinateUnit_val]
  simp only [RelativeTopDeRham.coordinate,fiberDerivative_algebraMap,MvPolynomial.pderiv_X_self,map_one,
    mul_one,Int.cast_add,Int.cast_one]
  ring

private theorem partial_exact (i : Fin d) (a : Ring K d) :
    fiberDerivative (polarPolynomial (1 : PolynomialRing K d)) (.inl i) a ∈
      RelativeTopDeRham.exactForms (RelativeTopDeRham.coordinate (1 : PolynomialRing K d))
        (fiberDerivative (polarPolynomial (1 : PolynomialRing K d))) := by
  classical
  refine ⟨Pi.single (.inl i) a, ?_⟩
  simp only [RelativeTopDeRham.divergence,LinearMap.coe_mk,AddHom.coe_mk,Pi.single_apply]
  simp only [mul_zero,apply_ite,map_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true,faceFactor,one_mul]

variable [CharZero K]

/-- Every nonresonant ordinary-volume character is exact. -/
theorem character_exact {m : Fin d → ℤ} (hm : m≠fun _ => -1) :
    (character (K := K) m : Ring K d) ∈
      RelativeTopDeRham.exactForms (RelativeTopDeRham.coordinate (1 : PolynomialRing K d))
        (fiberDerivative (polarPolynomial (1 : PolynomialRing K d))) := by
  classical
  obtain ⟨i,hi⟩ : ∃ i,m i≠-1 := by contrapose! hm; exact funext hm
  have hn : (m i+1:ℤ)≠0 := by omega
  have hk : ((m i+1:ℤ):K)≠0 := Int.cast_ne_zero.mpr hn
  let a : Ring K d := ((m i+1:ℤ):K)⁻¹ • ((coordinateUnit (K := K) i : Ring K d)*(character (K := K) m : Ring K d))
  have h := partial_exact i a
  have he : fiberDerivative (polarPolynomial (1 : PolynomialRing K d)) (.inl i) a =
      (character (K := K) m : Ring K d) := by
    change fiberDerivative _ _ (((m i+1:ℤ):K)⁻¹ •
      ((coordinateUnit (K := K) i : Ring K d)*(character (K := K) m : Ring K d)))=_
    rw [Derivation.map_smul,derivative_primitive]
    have hc : (((m i+1:ℤ):Ring K d)*(character (K := K) m : Ring K d)) =
        ((m i+1:ℤ):K) • (character (K := K) m : Ring K d) := by
      simp only [Algebra.smul_def,map_intCast]
    rw [hc]
    rw [smul_smul,inv_mul_cancel₀ hk,one_smul]
  rwa [he] at h

end
end BinomialPowerSums.TorusLaurentDensities
