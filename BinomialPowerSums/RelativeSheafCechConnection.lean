import BinomialPowerSums.RelativeSheafCech

/-! # The augmented relative Čech total as a complex of differential modules

The parameter derivative satisfies the scalar Leibniz rule on every whole
diagonal, and the signed total differential is linear and horizontal. In
particular the finite-standard-cover comparison respects the differential
module structure over the parameter field.
-/

namespace BinomialPowerSums.RelativeSheafCech

open RelativeTopDeRham
open scoped Differential
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {K ι : Type*} [Field K] {t c : ℕ}
variable (B : MvPolynomial (Index t c) K) (f : ι → OpenRing B)

@[instance_reducible] private def diagonalModule : (n q : ℕ) → Module K (CechTotal.Diagonal (Row B f) n q)
  | 0, q => inferInstanceAs (Module K (Row B f 0 q))
  | n+1, q => by
    letI := diagonalModule n (q+1)
    exact inferInstanceAs (Module K (Row B f (n+1) q × CechTotal.Diagonal (Row B f) n (q+1)))

scoped instance (n q : ℕ) : Module K (CechTotal.Diagonal (Row B f) n q) := diagonalModule B f n q

private theorem h_smul (p q : ℕ) (z : K) (a : Row B f p q) :
    h B f p q (z • a) = z • h B f p q a := by
  funext s
  change (∑ i : Fin (p+1), (-1 : ℤ)^i.val •
    AffineRegular.moduleRestriction _ _ q _ (z • a (i.removeNth s))) = z • ∑ i : Fin (p+1), _
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,smul_comm]

private theorem signedV_smul (p q : ℕ) (z : K) (a : Row B f p q) :
    signedV B f p q (z • a) = z • signedV B f p q a := by
  have e : v B f p q (z • a) = z • v B f p q a :=
    funext fun s => (AffineRegular.moduleD _ _ _ _ _ _).map_smul z (a s)
  simp only [signedV,AddMonoidHom.zsmul_apply,e,smul_comm ((-1 : ℤ)^p)]

private theorem top_smul (n q : ℕ) (z : K) (a : Row B f n q) :
    CechTotal.top (Row B f) n q (z • a) = z • CechTotal.top (Row B f) n q a := by
  cases n with
  | zero => rfl
  | succ n =>
    change (z • a, (0 : CechTotal.Diagonal (Row B f) n (q+1))) = (z • a, z • 0)
    exact congrArg (fun y : CechTotal.Diagonal (Row B f) n (q+1) => (z • a,y)) ((diagonalModule B f n (q+1)).smul_zero z).symm

private theorem totalD_smul (n q : ℕ) (z : K) (a : CechTotal.Diagonal (Row B f) n q) :
    CechTotal.d (Row B f) (h B f) (signedV B f) n q (z • a) =
      z • CechTotal.d (Row B f) (h B f) (signedV B f) n q a := by
  induction n generalizing q with
  | zero => exact Prod.ext (h_smul B f 0 q z _) (signedV_smul B f 0 q z _)
  | succ n ih =>
    obtain ⟨x,y⟩ := a
    apply Prod.ext (h_smul B f (n+1) q z x)
    change CechTotal.top _ (n+1) (q+1) (signedV B f (n+1) q (z • x)) +
      CechTotal.d _ _ _ n (q+1) (z • y) =
      z • (CechTotal.top _ (n+1) (q+1) (signedV B f (n+1) q x) + CechTotal.d _ _ _ n (q+1) y)
    rw [signedV_smul,top_smul,ih,smul_add]

/-- The signed total differential over the base field. -/
def totalD (n q : ℕ) : CechTotal.Diagonal (Row B f) n q →ₗ[K] CechTotal.Diagonal (Row B f) (n+1) q :=
  { CechTotal.d (Row B f) (h B f) (signedV B f) n q with map_smul' := totalD_smul B f n q }

set_option maxHeartbeats 1000000 in
/-- The total differential squares to zero as a linear map. -/
theorem totalD_squared [Fintype ι] (n q : ℕ) (x : CechTotal.Diagonal (Row B f) n q) :
    totalD B f (n+1) q (totalD B f n q x) = 0 := by
  apply CechTotal.d_squared (Row B f) _ _ (h_squared B f) _ _ n q x
  · intro p q a
    simp only [signedV,AddMonoidHom.zsmul_apply,map_zsmul,v_squared,smul_zero]
  · intro p q a
    change (-1 : ℤ)^(p+1) • v B f (p+1) q (h B f p q a) +
      h B f p (q+1) (((-1 : ℤ)^p) • v B f p q a) = 0
    rw [map_zsmul,h_v,pow_succ,mul_neg_one,neg_smul,neg_add_cancel]

/-- The range of the incoming total differential equals the kernel of the
outgoing differential in every positive degree. -/
theorem range_totalD_eq_ker [Fintype ι]
    (cover : (⨆ i, PrimeSpectrum.basicOpen (f i)) = ⊤) (n q : ℕ) :
    LinearMap.range (totalD B f n q) = LinearMap.ker (totalD B f (n+1) q) := by
  ext x
  constructor
  · rintro ⟨a,rfl⟩
    exact totalD_squared B f n q a
  · exact augmented_total_exact B f cover n q x

/-- The augmented comparison has zero cohomology in every positive degree,
stated in the project's cycles-modulo-boundaries model. -/
theorem augmentedCohomology_subsingleton [Fintype ι]
    (cover : (⨆ i, PrimeSpectrum.basicOpen (f i)) = ⊤) (n q : ℕ) :
    Subsingleton ((LinearMap.ker (totalD B f (n+1) q)) ⧸
      PeriodSubquotient.boundariesInCycles (totalD B f n q) (totalD B f (n+1) q)) := by
  have he : PeriodSubquotient.boundariesInCycles (totalD B f n q) (totalD B f (n+1) q) = ⊤ := by
    apply top_unique
    intro y _
    change y.1 ∈ LinearMap.range (totalD B f n q)
    rw [range_totalD_eq_ker B f cover]
    exact y.2
  rw [he]
  infer_instance

/-- The augmented comparison has no degree-zero cocycles besides zero. -/
theorem totalD_zero_injective (cover : (⨆ i, PrimeSpectrum.basicOpen (f i)) = ⊤) (q : ℕ) :
    Function.Injective (totalD B f 0 q) := by
  intro a b he
  have hh : h B f 0 q a = h B f 0 q b := congrArg Prod.fst he
  apply forget_injective B f
  funext w
  apply AffineCech.augmentation_injective f cover
  have e := congrArg (forget B f 1 q) hh
  rw [forget_h,forget_h] at e
  exact congrFun e w

variable [Differential K]

/-- The total complex carries the componentwise parameter connection. -/
def totalConnection (n q : ℕ) : PeriodSubquotient.Connection K (CechTotal.Diagonal (Row B f) n q) where
  deriv := totalParameter B f n q
  leibniz z x := by
    induction n generalizing q with
    | zero => exact (rowConnection B f 0 q).leibniz z x
    | succ n ih =>
      obtain ⟨a,b⟩ := x
      exact Prod.ext ((rowConnection B f (n+1) q).leibniz z a) (ih (q+1) b)

/-- Horizontality as a statement about the full differential-module connections. -/
theorem totalD_horizontal (n q : ℕ) :
    (totalConnection B f n q).Horizontal (totalConnection B f (n+1) q) (totalD B f n q) :=
  fun x => (totalParameter_d B f n q x).symm

end

end BinomialPowerSums.RelativeSheafCech
