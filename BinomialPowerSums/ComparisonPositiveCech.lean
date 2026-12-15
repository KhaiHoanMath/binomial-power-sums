import BinomialPowerSums.AffineExteriorSheaf
import BinomialPowerSums.AffineHypercohomologyAll

/-! # Affine acyclicity for the exterior cotangent sheaves

The Čech argument works directly with an arbitrary module on the affine
spectrum. The powers clearing a finite cochain need not clear the identities
among its numerators. A second power kills the finitely many residual
torsion elements. Over the open D(b), a partition of a power of b then
contracts the resulting weighted complex over the original ring.
-/

namespace BinomialPowerSums.AffineComparison

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace Finset
open AffineCech AffineCechLifting AffineRegular UniversalExterior
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {R M ι : Type} [CommRing R] [AddCommGroup M] [Module R M]
  (f : ι → R) {n : ℕ}

private def δ (N : ℕ) (a : (Fin n → ι) → M) (s : Fin (n+1) → ι) : M :=
  ∑ i, ((-1 : R)^i.val * f (s i)^N) • a (i.removeNth s)

private theorem δ_power (N k : ℕ) (a : (Fin n → ι) → M) (s : Fin (n+1) → ι) :
    δ f (N+k) (fun t => denominator f t ^ k • a t) s =
      denominator f s ^ k • δ f N a s := by
  simp only [δ, Finset.smul_sum]
  apply sum_congr rfl
  intro i _
  rw [← factor f s i, mul_pow, pow_add, smul_smul, smul_smul]
  congr 1
  ring

private theorem contract [Fintype ι] (N : ℕ) (u : ι → R)
    (a : (Fin (n+1) → ι) → M) (ha : ∀ s, δ f N a s = 0) :
    ∃ b : (Fin n → ι) → M, ∀ s, δ f N b s = (∑ j, u j * f j ^ N) • a s := by
  classical
  refine ⟨fun t => ∑ j, u j • a (Fin.cons (α := fun _ => ι) j t), fun s => ?_⟩
  have h (j : ι) : (∑ i : Fin (n+1), ((-1 : R) ^ i.val * f (s i) ^ N) •
      a (Fin.cons (α := fun _ => ι) j (i.removeNth s))) = f j ^ N • a s := by
    have eq := ha (Fin.cons (α := fun _ => ι) j s)
    have h₀ : (0 : Fin (n+2)).removeNth (Fin.cons (α := fun _ => ι) j s) = s :=
      funext fun i => by simp [Fin.removeNth]
    have h₁ (i : Fin (n+1)) : i.succ.removeNth (Fin.cons (α := fun _ => ι) j s) =
        Fin.cons (α := fun _ => ι) j (i.removeNth s) := by
      funext l
      refine Fin.cases ?_ (fun k => ?_) l <;> simp [Fin.removeNth]
    unfold δ at eq
    rw [Fin.sum_univ_succ] at eq
    simp only [Fin.val_zero, pow_zero, one_mul, h₀, Fin.cons_zero, Fin.val_succ, pow_succ,
      Fin.cons_succ, h₁, mul_neg_one, neg_mul, neg_smul, sum_neg_distrib, add_neg_eq_zero] at eq
    exact eq.symm
  simp only [δ, Finset.smul_sum, Finset.sum_smul]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_smul, ← h j, Finset.smul_sum]
  exact sum_congr rfl fun i _ => smul_comm _ _ _

private theorem partition [Fintype ι] (b : R)
    (cov : (⨆ i, PrimeSpectrum.basicOpen (f i)) = PrimeSpectrum.basicOpen b) (N : ℕ) :
    ∃ (m : ℕ) (u : ι → R), ∑ j, u j * f j ^ N = b ^ m := by
  have hb : b ∈ (Ideal.span (Set.range (fun i => f i ^ N))).radical := by
    rw [Ideal.radical_eq_sInf]
    apply Ideal.mem_sInf.mpr
    rintro P ⟨hP,hprime⟩
    let x : PrimeSpectrum R := ⟨P,hprime⟩
    by_contra h
    have hx : x ∈ PrimeSpectrum.basicOpen b := h
    rw [← cov, Opens.mem_iSup] at hx
    obtain ⟨i,hi⟩ := hx
    exact hi (hprime.mem_of_pow_mem N (hP (Ideal.subset_span (Set.mem_range_self i))))
  obtain ⟨m,hm⟩ := hb
  exact ⟨m,Ideal.mem_span_range_iff_exists_fun.mp hm⟩

private abbrev sec (M : Type) [AddCommGroup M] [Module R M] (s : Fin n → ι) :=
  (structurePresheafInModuleCat R M).obj (op (chart f s))
private abbrev loc (s : Fin n → ι) := StructureSheaf.toOpenₗ R M (chart f s)
private abbrev row (M : Type) [AddCommGroup M] [Module R M] (n : ℕ) :=
  (s : Fin n → ι) → sec f M s
private abbrev res (s : Fin (n+1) → ι) (i : Fin (n+1)) :=
  (structurePresheafInModuleCat R M).map (homOfLE (chart_le_delete f s i)).op

private def cob (x : row f M n) : row f M (n+1) := fun s =>
  ∑ i, (-1 : ℤ)^i.val • res f s i (x (i.removeNth s))

private theorem common [Fintype ι] (x : row f M n) :
    ∃ (N : ℕ) (a : (Fin n → ι) → M), ∀ s, denominator f s ^ N • x s = loc f s (a s) := by
  classical
  choose m b hb using fun s => IsLocalizedModule.Away.surj (loc f (M := M) s)
    (denominator f s) (x s)
  let N := univ.sup m
  refine ⟨N,fun s => denominator f s ^ (N - m s) • b s,fun s => ?_⟩
  rw [map_smul, ← hb s, smul_smul, ← pow_add, Nat.sub_add_cancel (le_sup (mem_univ s))]

private theorem clear_d (N : ℕ) (d : R) (x : row f M n) (a : (Fin n → ι) → M)
    (h : ∀ s, (d * denominator f s ^ N) • x s = loc f s (a s)) (s : Fin (n+1) → ι) :
    (d * denominator f s ^ N) • cob f x s = loc f s (δ f N a s) := by
  rw [cob, δ, Finset.smul_sum, map_sum]
  apply sum_congr rfl
  intro i _
  have hr : loc f s (a (i.removeNth s)) = res f s i (loc f (i.removeNth s)
      (a (i.removeNth s))) := rfl
  rw [smul_comm, map_smul, hr, ← h, map_smul, smul_smul, ← Int.cast_smul_eq_zsmul R,
    smul_smul, Int.cast_pow, Int.cast_neg, Int.cast_one, ← factor f s i, mul_pow]
  congr 1
  ring

private theorem clear_zero [Fintype ι] (a : (Fin n → ι) → M)
    (h : ∀ s, loc f s (a s) = 0) : ∃ k : ℕ, ∀ s, denominator f s ^ k • a s = 0 := by
  classical
  choose k hk using fun s => IsLocalizedModule.Away.exists_of_eq (denominator f s)
    ((h s).trans (map_zero _).symm)
  refine ⟨univ.sup k, fun s => ?_⟩
  have hm : k s ≤ univ.sup k := le_sup (mem_univ s)
  rw [← Nat.sub_add_cancel hm, pow_add, mul_smul, hk s, smul_zero, smul_zero]

private theorem denominator_bijective (s : Fin n → ι) (N : ℕ) :
    Function.Bijective (fun x : sec f M s => denominator f s ^ N • x) := by
  have h := IsLocalizedModule.Away.isUnit_algebraMap (loc f (M := M) s) (denominator f s)
  have h' := h.pow N
  rw [← map_pow] at h'
  exact (Module.End.isUnit_iff _).mp h'

private theorem cover_bijective (b : R)
    (cov : (⨆ i, PrimeSpectrum.basicOpen (f i)) = PrimeSpectrum.basicOpen b)
    (s : Fin (n+1) → ι) (m : ℕ) :
    Function.Bijective (fun x : sec f M s => b ^ m • x) := by
  have hle : PrimeSpectrum.basicOpen (denominator f s) ≤ PrimeSpectrum.basicOpen b := by
    rw [← cov, ← factor f s 0, PrimeSpectrum.basicOpen_mul]
    exact inf_le_left.trans (le_iSup (fun i => PrimeSpectrum.basicOpen (f i)) (s 0))
  obtain ⟨l,hl⟩ := (PrimeSpectrum.basicOpen_le_basicOpen_iff _ _).mp hle
  obtain ⟨c,hc⟩ := Ideal.mem_span_singleton.mp hl
  have h : denominator f s ^ (l*m) = b ^ m * c ^ m := by rw [pow_mul, hc, mul_pow]
  have hb := denominator_bijective f (M := M) s (l*m)
  rw [h] at hb
  refine ⟨fun x y he => hb.1 ?_,fun y => ?_⟩
  · simp only [mul_smul, smul_comm (b ^ m) (c ^ m), he]
  · obtain ⟨x,hx⟩ := hb.2 y
    exact ⟨c ^ m • x,by simpa only [mul_smul] using hx⟩

private theorem exact_row [Fintype ι] (b : R)
    (cov : (⨆ i, PrimeSpectrum.basicOpen (f i)) = PrimeSpectrum.basicOpen b)
    (x : row f M (n+2)) (hx : cob f x = 0) :
    ∃ y : row f M (n+1), cob f y = x := by
  classical
  obtain ⟨N,a,ha⟩ := common f x
  have hz (s) : loc f s (δ f N a s) = 0 := by
    rw [← clear_d f N 1 x a (fun s => by rw [one_mul, ha]), hx, Pi.zero_apply, smul_zero]
  obtain ⟨k,hk⟩ := clear_zero f _ hz
  let a' := fun t => denominator f t ^ k • a t
  have ha' (s) : δ f (N+k) a' s = 0 := by exact (δ_power f N k a s).trans (hk s)
  obtain ⟨m,u,hu⟩ := partition f b cov (N+k)
  obtain ⟨v,hv⟩ := contract f (N+k) u a' ha'
  have hy {d : ℕ} (s : Fin (d+1) → ι) : Function.Bijective (fun y : sec f M s => (b^m * denominator f s^(N+k)) • y) := by
    simp only [mul_smul]
    exact (cover_bijective f b cov s m).comp (denominator_bijective f s _)
  choose y h using fun s : Fin (n+1) → ι => (hy s).2 (loc f s (v s))
  refine ⟨y,funext fun s => (hy s).1 ?_⟩
  change _ • cob f y s = _ • x s
  rw [clear_d f _ _ _ _ h, hv, hu, map_smul, mul_smul, pow_add, mul_comm (_ ^ N),
    mul_smul, ha]
  exact congrArg (b ^ m • ·) (map_smul _ _ _)

open KaehlerDifferential
open scoped ExteriorAlgebra
variable {K : Type} [Field K] [Algebra K R]

/-- The tilde sheaf of every exterior power of the cotangent module has
acyclic rows, including on arbitrary principal opens. -/
theorem tilde_acyclic (q : ℕ) : AcyclicOnPrincipalCovers (tildeExterior (K := K) (A := R) q) := by
  intro b ι _ f cov n x hx
  exact exact_row f (M := ⋀[R]^q Ω[R⁄K]) b cov x hx

/-- Affine de Rham cohomology is computed by ordinary global sections in
every degree, without a frame or a smoothness assumption. -/
theorem affine_comparison (j : ℤ) :
    IsIso (comparisonOnCohomology (fromAlgebraPresheaf (affineAlgebras K R)) j) :=
  isIso_comparisonOnCohomology_of_principal_acyclic _
    (fun q => acyclicOnPrincipalCovers_of_iso (sheafExteriorTildeIso q).symm
      (tilde_acyclic q)) j

end
end BinomialPowerSums.AffineComparison
