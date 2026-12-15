import Mathlib.RingTheory.Unramified.LocalStructure
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# Integral affine neighbourhoods in a standard étale algebra

Over a factorial base, take the prime factor of the monic polynomial
that vanishes at the point. Its complementary factor is a unit there
by the derivative condition. Inverting it separates the component.
-/

namespace BinomialPowerSums.AffineComparison

open Algebra Polynomial
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000
set_option maxRecDepth 5000

variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]

private theorem prime_through [IsDomain R] [UniqueFactorizationMonoid R]
    (m : Ideal S) [m.IsPrime] (x : S) (f : R[X]) (hne : f ≠ 0)
    (h : aeval x f ∈ m) :
    ∃ q : R[X], Prime q ∧ q ∣ f ∧ aeval x q ∈ m := by
  induction f using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact (hne rfl).elim
  | h₂ a hu => exact ((inferInstance : m.IsPrime).ne_top (m.eq_top_of_isUnit_mem h (hu.map _))).elim
  | h₃ a q ha hq ih =>
    rw [map_mul] at h
    rcases ((inferInstance : m.IsPrime).mul_mem_iff_mem_or_mem).mp h with h|h
    · exact ⟨q,hq,dvd_mul_right _ _,h⟩
    obtain ⟨b,hb,hd,hm⟩ := ih ha h
    exact ⟨b,hb,hd.trans (dvd_mul_left _ _),hm⟩

private theorem domain_of_local_injection {T : Type} [Field T] (b : S) (φ : S →+* T)
    (hb : φ b ≠ 0) (hk : ∀ a, φ a = 0 → b*a = 0) :
    IsDomain (Localization.Away b) := by
  let ψ : Localization.Away b →+* T := IsLocalization.Away.lift b (isUnit_iff_ne_zero.mpr hb)
  apply Function.Injective.isDomain ψ
  apply (injective_iff_map_eq_zero ψ).mpr
  intro z hz
  obtain ⟨⟨a,t⟩,he⟩ := IsLocalization.surj (.powers b) z
  dsimp only at he
  have ha : φ a = 0 := by
    have he' := congrArg ψ he
    rw [map_mul,hz,zero_mul] at he'
    exact ((IsLocalization.Away.lift_eq (S:=Localization.Away b) b (isUnit_iff_ne_zero.mpr hb) a).symm.trans he'.symm)
  have hv : algebraMap S (Localization.Away b) a = 0 :=
    (IsLocalization.map_eq_zero_iff (.powers b) _ _).mpr
      ⟨⟨b,Submonoid.mem_powers b⟩,hk a ha⟩
  exact (IsLocalization.map_units (Localization.Away b) t).mul_right_cancel
    (by rw [he,hv,zero_mul])

private theorem factor_injection (P : StandardEtalePresentation R S)
    (q c : R[X]) (hq : Prime q) (hf : P.f = q*c) (hgc : ¬ q ∣ P.g) (hcc : ¬ q ∣ c) :
    IsDomain (Localization.Away (aeval P.x c)) := by
  let T := AdjoinRoot q
  let _ : IsDomain T := AdjoinRoot.isDomain_of_prime hq
  let F := FractionRing T
  let i := IsScalarTower.toAlgHom R T F
  let y := i (AdjoinRoot.root q)
  have hy (p : R[X]) : aeval y p = 0 ↔ q ∣ p := by
    rw [show y = i (AdjoinRoot.root q) from rfl,aeval_algHom_apply,AdjoinRoot.aeval_eq]
    exact ((map_eq_zero_iff i (IsFractionRing.injective T F))).trans (AdjoinRoot.mk_eq_zero)
  have hy' : P.P.HasMap y := ⟨(hy _).mpr ⟨_,hf⟩,
    isUnit_iff_ne_zero.mpr (mt (hy _).mp hgc)⟩
  let φ : S →ₐ[R] F := (P.P.lift y hy').comp P.equivRing.toAlgHom
  have hx : φ P.x = y := by simp [φ]
  have hzero (p : R[X]) : φ (aeval P.x p) = 0 ↔ q ∣ p := by
    rw [← aeval_algHom_apply,hx,hy]
  refine domain_of_local_injection _ φ.toRingHom (mt (hzero c).mp hcc) ?_
  intro a ha
  obtain ⟨u,n,hu⟩ := P.exists_mul_aeval_x_g_pow_eq_aeval_x a
  obtain ⟨v,hv⟩ := (hzero u).mp (by rw [← hu,map_mul,show φ a = 0 from ha,zero_mul])
  apply (P.hasMap.2.pow n).mul_right_cancel
  rw [mul_assoc,hu,zero_mul,hv,← map_mul,← mul_assoc,mul_comm c,← hf,map_mul,P.hasMap.1,zero_mul]

/-- A standard étale chart over a factorial domain has an integral
distinguished neighbourhood at every prime. -/
theorem etale_integral_neighbourhood (R : Type) [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] (S : Type) [CommRing S] [Algebra R S] [IsStandardEtale R S]
    (m : Ideal S) [m.IsPrime] : ∃ b ∉ m, IsDomain (Localization.Away b) := by
  obtain ⟨P⟩ : Nonempty (StandardEtalePresentation R S) := inferInstance
  obtain ⟨q,hq,⟨c,hf⟩,hm⟩ := prime_through m P.x P.f P.monic_f.ne_zero
    (by rw [P.hasMap.1]; exact m.zero_mem)
  have hc : aeval P.x c ∉ m := by
    intro h
    apply (inferInstance : m.IsPrime).ne_top
    refine m.eq_top_of_isUnit_mem ?_ (StandardEtalePair.HasMap.isUnit_derivative_f P.P P.hasMap)
    rw [hf,derivative_mul,map_add,map_mul,map_mul]
    exact m.add_mem (m.mul_mem_left _ h) (m.mul_mem_right _ hm)
  have hn (u : R[X]) (h : aeval P.x u ∉ m) : ¬ q ∣ u := by
    rintro ⟨v,rfl⟩
    exact h (by rw [map_mul]; exact m.mul_mem_right _ hm)
  exact ⟨_,hc,factor_injection P q c hq hf
    (hn P.g (fun he => (inferInstance : m.IsPrime).ne_top (m.eq_top_of_isUnit_mem he P.hasMap.2))) (hn c hc)⟩

end
end BinomialPowerSums.AffineComparison
