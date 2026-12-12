import Mathlib.RingTheory.Derivation.Lie
import BinomialPowerSums.QuarticJetConnection
import BinomialPowerSums.SeedLogAlgebraic
import BinomialPowerSums.JetPartial

/-! # The quartic differential field and partial derivations -/

namespace BinomialPowerSums.QuarticJet

open PowerSeries PrimeJet CompanionJets
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section

attribute [local instance 2000] Ring.toIntAlgebra
local instance : CharZero L :=
  charZero_of_injective_algebraMap (algebraMap ℂ L).injective

def S : IntermediateField K L := IntermediateField.adjoin K {f,t}

theorem f_mem : f ∈ S := IntermediateField.subset_adjoin _ _ (by simp)
theorem t_mem : t ∈ S := IntermediateField.subset_adjoin _ _ (by simp)

def Xr := ((Polynomial.X : Polynomial ℂ) : RatFunc ℂ)
theorem inc_Xr : inc Xr = x := by
  change (((Polynomial.X : Polynomial ℂ) : RatFunc ℂ) : LaurentSeries ℂ) = _
  rw [← RatFunc.coe_coe, Polynomial.coe_X]
  rfl

theorem inc_p : inc (1-12*Xr-64*Xr^2) = p := by
  simp only [p,map_one,map_sub,map_mul,map_pow,map_ofNat,inc_Xr]
theorem inc_a : inc ((-6*Xr-64*Xr^2)/(1-12*Xr-64*Xr^2)) = a := by
  rw [map_div₀,inc_p]
  simp only [a,u,map_sub,map_mul,map_pow,map_neg,map_ofNat,inc_Xr]
theorem inc_b : inc ((2*Xr+30*Xr^2)/(1-12*Xr-64*Xr^2)) = b := by
  rw [map_div₀,inc_p]
  simp only [b,w,map_add,map_mul,map_pow,map_ofNat,inc_Xr]

theorem δ_stable : StableBase K δ := by
  intro c
  obtain ⟨d,hd⟩ := stable_ratfunc c
  use Xr*d
  rw [δ, Derivation.smul_apply,smul_eq_mul,hd,map_mul,inc_Xr]

theorem δ_mem {y : L} (hy : y ∈ S) : δ y ∈ S := by
  refine deriv_adjoin_mem δ δ_stable (le_refl S) ?_ hy
  intro z hz
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hz
  rcases hz with rfl|rfl
  · rw [δ_f]
    exact S.mul_mem t_mem f_mem
  · rw [δ_t, ← inc_b, ← inc_a]
    exact S.sub_mem (S.sub_mem (S.algebraMap_mem _) (S.mul_mem (S.algebraMap_mem _) t_mem))
      (S.div_mem (pow_mem t_mem 2) (ofNat_mem S 2))

theorem seed_mem (k : ℕ) :
    jet (Companions.ordinaryCompanion 4 0) k ∈ IntermediateField.adjoin K {f,t} := by
  change jet _ k ∈ S
  induction k with
  | zero => exact f_mem
  | succ k ih =>
    rw [← laurentD_jet]
    have h := δ_mem ih
    rw [δ,Derivation.smul_apply,smul_eq_mul] at h
    have hx : x ∈ S := inc_Xr ▸ S.algebraMap_mem Xr
    simpa only [inv_mul_cancel_left₀ x_ne] using S.mul_mem (S.inv_mem hx) h

def Over (D : Derivation ℤ L L) := ∀ c : K, D (inc c) = 0

theorem Over.p_zero {D : Derivation ℤ L L} (hd : Over D) : D p = 0 := by rw [← inc_p,hd]
theorem Over.a_zero {D : Derivation ℤ L L} (hd : Over D) : D a = 0 := by rw [← inc_a,hd]
theorem Over.b_zero {D : Derivation ℤ L L} (hd : Over D) : D b = 0 := by rw [← inc_b,hd]

theorem Over.adjoin {D : Derivation ℤ L L} (hd : Over D)
    {s : Set L} (hs : ∀ y ∈ s, D y = 0) {y : L}
    (hy : y ∈ IntermediateField.adjoin K s) : D y = 0 := by
  induction hy using IntermediateField.adjoin_induction with
  | mem y hy => exact hs _ hy
  | algebraMap c => exact hd c
  | add y z _ _ h₁ h₂ => rw [map_add,h₁,h₂,add_zero]
  | mul y z _ _ h₁ h₂ => rw [D.leibniz,h₁,h₂,smul_zero,smul_zero,add_zero]
  | inv y _ h => rw [D.leibniz_inv,h,smul_zero]

theorem Over.alg {D : Derivation ℤ L L} (hd : Over D)
    {s : Set L} (hs : ∀ y ∈ s, D y = 0) {y : L}
    (hy : IsAlgebraic (IntermediateField.adjoin K s) y) : D y = 0 := by
  exact algebraic_deriv D (fun k ↦ hd.adjoin hs k.property) hy

theorem Over.comm {D : Derivation ℤ L L} (hd : Over D) : Over ⁅δ,D⁆ := by
  intro c
  obtain ⟨d,hd'⟩ := δ_stable c
  change δ (inc c) = inc d at hd'
  rw [Derivation.commutator_apply, hd c, hd',hd d,map_zero,sub_zero]

theorem Over.alg_deriv {D : Derivation ℤ L L} (hd : Over D)
    (hf : D f ∈ S) (ht : D t ∈ S)
    {y : L} (hy : IsAlgebraic S y) : IsAlgebraic S (D y) := by
  let B := (algebraicClosure S L).restrictScalars K
  have hle : S ≤ B := fun z hz ↦ (algebraicClosure S L).algebraMap_mem ⟨z,hz⟩
  have hs : StableBase K D := fun c ↦ ⟨0, by rw [hd c,map_zero]⟩
  have hm : ∀ z ∈ S, D z ∈ B := by
    intro z hz
    refine deriv_adjoin_mem D hs hle ?_ hz
    intro r hr
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr
    rcases hr with rfl|rfl
    · exact hle hf
    · exact hle ht
  exact mem_algebraicClosure_iff.mp
    (deriv_mem_of_isAlgebraic D hle hm (mem_algebraicClosure_iff.mpr hy) hy)

end
end BinomialPowerSums.QuarticJet
