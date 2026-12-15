import BinomialPowerSums.OrdinaryCriticalRegular
import BinomialPowerSums.OrdinaryCriticalWeighted
import BinomialPowerSums.OrdinaryMinimum
import BinomialPowerSums.LucasFamilySeeds

/-!
# A genuine singularity at the positive radius for every seed

The ordinary torus symbol has unique largest *absolute value* at the
positive endpoint in the sense that the negative endpoint is strictly
smaller in magnitude. The alternating symbol is nonnegative. Thus in
both cases the even moments of every positive power of the endpoint
weight still force the leading differential coefficient to vanish.
The meromorphic desingularization theorem rules out a full Laurent
fundamental system there.
-/

namespace BinomialPowerSums.SeedGalois

open Polynomial MeasureTheory TorusSymbol Spectra ComplexSeed CompanionJets LucasRelations
open FifthComplex (K L)
open scoped Differential RatFunc PowerSeries LaurentSeries
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] FifthComplex.parameter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
set_option synthInstance.maxHeartbeats 6500

local instance ocEndpointDiffL : Differential L := ⟨CompanionJets.laurentD⟩

variable {E : Type} [Field E] [Algebra K E] [Algebra ℂ E] [Differential E]

private theorem null_symbol (d : ℕ) [Nonempty (Fin d)] :
    ∃ x : Fin d → UnitAddCircle, torusProduct x = 0 := by
  obtain ⟨x,hx⟩ := circleCoord_tuple (z:=fun _ : Fin d => (-1:ℂ)) (by simp)
  have hx' (i) : circleCoord (x i) = -1 := congrFun hx i
  refine ⟨x,?_⟩
  unfold torusProduct
  obtain ⟨i⟩ := ‹Nonempty (Fin d)›
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hx',add_neg_cancel])

theorem ordinary_nonsplit (r : ℕ) (hr : 3 ≤ r) (B : Frame ((r+1)^2/8) E)
    (he : B.D = connection (ordinary_least r (by omega))) :
    ¬ SplitSystem (B.system.map (place ((2:ℂ)^r)⁻¹)) := by
  intro hs
  obtain ⟨m,d,p,hp,h⟩ := Critical.split_regular B (ordinary_least r (by omega)) he hs
  let t := r-1
  let : Nonempty (Fin t) := ⟨⟨0,by unfold t; omega⟩⟩
  have ht : Fintype.card (Fin t)+1 = r := by simp [t]; omega
  let b : ℝ := 2^r
  have hb : 0 < b := by unfold b; positivity
  have hb' : (b:ℂ) = 2^r := by simp [b]
  rw [← hb'] at hp h
  let g (x : Fin t → UnitAddCircle) := 2 * (torusProduct x).re / b
  have hval : ∀ n, ordinarySeries r n = ((∫ x, (b*g x)^n ∂torusHaar (Fin t) : ℝ) : ℂ) := by
    intro n
    have hm := ordinary_pushforward_moment (ι:=Fin t) n
    rw [ordinaryMeasure,integral_map (by fun_prop) (by fun_prop),ht] at hm
    simp only [g,mul_div_cancel₀ _ hb.ne',hm,ordinarySeries,Complex.ofReal_natCast]
  apply hp
  refine Moment.weighted_endpoint (torusHaar (Fin t)) g hb
    (by unfold g; fun_prop) hval ?_ ?_ ?_ ?_ m d p h
  · intro x
    exact (div_le_one hb).mpr (by simpa only [ht,b] using ordinary_symbol_upper x)
  · let v := ordinaryValue r 1
    have hh : |v| < b := by
      let i : Fin ((r+1)/2) := ⟨0,by omega⟩
      let j : Fin ((r+1)/2) := ⟨1,by omega⟩
      have h₁ := ordinary_abs_strictAnti r (show i < j from Nat.zero_lt_succ 0)
      have h₂ : ordinaryValue r 0 = b := by simp [ordinaryValue,angle,b]
      change |v| < |ordinaryValue r 0| at h₁
      rwa [h₂,abs_of_pos hb] at h₁
    refine ⟨|v| / b,(div_lt_one hb).mpr hh, fun x => ?_⟩
    rw [← neg_div]
    exact div_le_div_of_nonneg_right ((neg_abs_le v).trans ((ordinary_minimum r hr).1 x)) hb.le
  · obtain ⟨x,hx⟩ := null_symbol t
    exact ⟨x,by simp [g,hx]⟩
  · obtain ⟨x,hx⟩ := circleCoord_tuple (z:=fun _ : Fin t => (1:ℂ)) (by simp)
    have hx' (i) : circleCoord (x i) = 1 := congrFun hx i
    have hv : torusProduct x = ((2:ℝ)^t : ℝ) := by
      simp [torusProduct,hx',one_add_one_eq_two]
    refine ⟨x,?_⟩
    dsimp only [g]
    rw [hv,Complex.ofReal_re,div_eq_iff hb.ne',one_mul]
    rw [← pow_succ']
    exact congrArg ((2:ℝ)^·) (show t+1 = r by unfold t; omega)

theorem alternating_nonsplit (r : ℕ) (hr : 3 ≤ r) (B : Frame (r^2/4) E)
    (he : B.D = connection (alternating_least r (by omega))) :
    ¬ SplitSystem (B.system.map (place (alternatingValue r 0 : ℂ)⁻¹)) := by
  intro hs
  obtain ⟨m,d,p,hp,h⟩ := Critical.split_regular B (alternating_least r (by omega)) he hs
  let t := r-1
  let : Nonempty (Fin t) := ⟨⟨0,by unfold t; omega⟩⟩
  have ht : Fintype.card (Fin t)+1 = r := by simp [t]; omega
  let b := alternatingValue r 0
  have hb : 0 < b := alternatingValue_pos r ⟨0,by omega⟩
  let g (x : Fin t → UnitAddCircle) := (2 * (torusProduct x).im)^2 / b
  have hval : ∀ n, alternatingSeries r n = ((∫ x, (b*g x)^n ∂torusHaar (Fin t) : ℝ) : ℂ) := by
    intro n
    have hm := alternating_pushforward_moment (ι:=Fin t) n
    rw [alternatingMeasure,integral_map (by fun_prop) (by fun_prop),ht] at hm
    simp only [g,mul_div_cancel₀ _ hb.ne',hm,alternatingSeries,Complex.ofReal_intCast]
  have hm := alternating_symbol_maximum (ι:=Fin t)
  simp only [ht] at hm
  obtain ⟨hup,x,hx⟩ := hm
  apply hp
  refine Moment.weighted_endpoint (torusHaar (Fin t)) g hb
    (by unfold g; fun_prop) hval (fun x => (div_le_one hb).mpr (hup x)) ?_ ?_
      ⟨x,(div_eq_one_iff_eq hb.ne').mpr hx⟩ m d p h
  · exact ⟨0,zero_lt_one,fun y => by rw [neg_zero]; exact div_nonneg (sq_nonneg _) hb.le⟩
  · obtain ⟨y,hy⟩ := null_symbol t
    exact ⟨y,by simp [g,hy]⟩

/-- The seed system of either sign cannot have a fundamental matrix
over the Laurent field at its own positive radius. -/
theorem nonsplit_at_radius (f : Label) (B : Frame f.order E)
    (he : B.D = connection (SeedMixture.least f)) :
    ¬ SplitSystem (B.system.map (place (seedRadius f : ℂ))) := by
  cases f with
  | ordinary s =>
    have hh : (seedRadius (.ordinary s) : ℂ) = ((2:ℂ)^(s+3))⁻¹ := by
      change (((ordinaryValue (s+3) 0)⁻¹ : ℝ) : ℂ) = _
      simp [ordinaryValue,angle]
    rw [hh]
    exact ordinary_nonsplit (s+3) (by omega) B he
  | alternating s =>
    have hh : (seedRadius (.alternating s) : ℂ) = (alternatingValue (s+3) 0:ℂ)⁻¹ :=
      Complex.ofReal_inv _
    rw [hh]
    exact alternating_nonsplit (s+3) (by omega) B he

end
end BinomialPowerSums.SeedGalois
