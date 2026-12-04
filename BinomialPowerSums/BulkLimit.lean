import BinomialPowerSums.OrdinaryConcentration
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Averaging functions across the central part of a binomial-power row -/

namespace BinomialPowerSums.Companions

open Filter Finset Topology

/-- Uniform convergence on the central window and polylogarithmic growth
on the remaining columns. -/
structure BulkLimit (f : ℕ → ℕ → ℝ) (L : ℝ) : Prop where
  central : ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ k ≤ n,
    |2*(k:ℝ)-n| ≤ (n:ℝ)^(3/4:ℝ) → |f n k-L| < ε
  growth : ∃ C : ℝ, 0 ≤ C ∧ ∃ d : ℕ, ∀ᶠ n : ℕ in atTop, ∀ k ≤ n,
    |f n k| ≤ C*(1+Real.log n)^d

private def centralFilter : Filter (ℕ×ℕ) :=
  comap Prod.fst atTop ⊓ 𝓟 {x | x.2 ≤ x.1 ∧ |2*(x.2:ℝ)-x.1| ≤ (x.1:ℝ)^(3/4:ℝ)}

private theorem central_iff (f : ℕ → ℕ → ℝ) (L : ℝ) :
    (∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ k ≤ n,
      |2*(k:ℝ)-n| ≤ (n:ℝ)^(3/4:ℝ) → |f n k-L| < ε) ↔
    Tendsto (fun x : ℕ×ℕ ↦ f x.1 x.2) centralFilter (𝓝 L) := by
  rw [Metric.tendsto_nhds]
  simp only [centralFilter,eventually_inf_principal,eventually_comap,Set.mem_ofPred_eq,Real.dist_eq]
  constructor
  · intro h ε hε
    filter_upwards [h ε hε] with n hn
    rintro ⟨m,k⟩ rfl ⟨hk,ht⟩
    exact hn k hk ht
  · intro h ε hε
    filter_upwards [h ε hε] with n hn
    exact fun k hk ht ↦ hn (n,k) rfl ⟨hk,ht⟩

theorem BulkLimit.const (c : ℝ) : BulkLimit (fun _ _ ↦ c) c :=
  ⟨(central_iff _ _).mpr tendsto_const_nhds, ⟨|c|,abs_nonneg _,0,by simp⟩⟩

theorem BulkLimit.add {f g : ℕ → ℕ → ℝ} {L M : ℝ} (hf : BulkLimit f L) (hg : BulkLimit g M) :
    BulkLimit (fun n k ↦ f n k + g n k) (L+M) := by
  refine ⟨(central_iff _ _).mpr (((central_iff _ _).mp hf.central).add ((central_iff _ _).mp hg.central)),?_⟩
  obtain ⟨C,hC,a,hf⟩ := hf.growth
  obtain ⟨D,hD,b,hg⟩ := hg.growth
  refine ⟨C+D,add_nonneg hC hD,max a b,?_⟩
  filter_upwards [hf,hg,eventually_ge_atTop 1] with n hn hm hn1
  intro k hk
  have h1 : 1 ≤ 1+Real.log (n:ℝ) := by have := Real.log_nonneg (show (1:ℝ) ≤ n by exact_mod_cast hn1); linarith
  rw [add_mul]
  exact (abs_add_le ..).trans (add_le_add ((hn k hk).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ h1 (le_max_left _ _)) hC)) ((hm k hk).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 (le_max_right _ _)) hD)))

theorem BulkLimit.mul {f g : ℕ → ℕ → ℝ} {L M : ℝ} (hf : BulkLimit f L) (hg : BulkLimit g M) :
    BulkLimit (fun n k ↦ f n k * g n k) (L*M) := by
  refine ⟨(central_iff _ _).mpr (((central_iff _ _).mp hf.central).mul ((central_iff _ _).mp hg.central)),?_⟩
  obtain ⟨C,hC,a,hf⟩ := hf.growth
  obtain ⟨D,hD,b,hg⟩ := hg.growth
  refine ⟨C*D,mul_nonneg hC hD,a+b,?_⟩
  filter_upwards [hf,hg] with n hn hm
  intro k hk
  rw [abs_mul,pow_add,mul_mul_mul_comm]
  exact mul_le_mul (hn k hk) (hm k hk) (abs_nonneg _) ((abs_nonneg _).trans (hn k hk))

theorem BulkLimit.smul (c : ℝ) {f : ℕ → ℕ → ℝ} {L : ℝ} (h : BulkLimit f L) :
    BulkLimit (fun n k ↦ c*f n k) (c*L) := (BulkLimit.const c).mul h

theorem BulkLimit.sum {ι : Type*} (S : Finset ι) (f : ι → ℕ → ℕ → ℝ) (L : ι → ℝ)
    (h : ∀ i ∈ S, BulkLimit (f i) (L i)) :
    BulkLimit (fun n k ↦ ∑ i ∈ S, f i n k) (∑ i ∈ S, L i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using BulkLimit.const 0
  | insert a S ha ih =>
    simp only [sum_insert ha]
    exact (h a (mem_insert_self ..)).add (ih (fun i hi ↦ h i (mem_insert_of_mem hi)))

theorem BulkLimit.congr {f g : ℕ → ℕ → ℝ} {L : ℝ} (hf : BulkLimit f L)
    (h : ∀ n k, k ≤ n → f n k = g n k) : BulkLimit g L := by
  obtain ⟨C,hC,d,hh⟩ := hf.growth
  refine ⟨fun ε hε ↦ ?_,C,hC,d,?_⟩
  · filter_upwards [hf.central ε hε] with n hn
    exact fun k hk ht ↦ h n k hk ▸ hn k hk ht
  · filter_upwards [hh] with n hn
    exact fun k hk ↦ h n k hk ▸ hn k hk

private theorem log_power_over_sqrt (d : ℕ) :
    Tendsto (fun n : ℕ ↦ (1+Real.log (n:ℝ))^d / (n:ℝ)^(1/2:ℝ)) atTop (𝓝 0) := by
  have h := ((isLittleO_log_rpow_rpow_atTop (d:ℝ) (by norm_num : 0 < (1/2:ℝ))).tendsto_div_nhds_zero).comp tendsto_natCast_atTop_atTop
  have h' : Tendsto (fun n : ℕ ↦ (2:ℝ)^d*(Real.log n)^d/(n:ℝ)^(1/2:ℝ)) atTop (𝓝 0) := by
    simpa [Function.comp_def,Real.rpow_natCast,mul_div_assoc] using h.const_mul ((2:ℝ)^d)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h'
  · filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    have := Real.log_nonneg (show (1:ℝ) ≤ n by exact_mod_cast hn)
    positivity
  · filter_upwards [(Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1] with n hn
    change 1 ≤ Real.log (n:ℝ) at hn
    apply div_le_div_of_nonneg_right _ (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    rw [← mul_pow]
    gcongr
    linarith

/-- The normalized binomial-power row has the same limit as any test that
converges on its central window and grows at most polylogarithmically. -/
theorem BulkLimit.weighted {f : ℕ → ℕ → ℝ} {L : ℝ} (h : BulkLimit f L) (s : ℕ) :
    Tendsto (fun n : ℕ ↦ (∑ k ∈ range (n+1), (n.choose k:ℝ)^(s+1)*f n k)/
      (ordinary (s+1) n:ℝ)) atTop (𝓝 L) := by
  obtain ⟨C,hC,d,hgrowth⟩ := h.growth
  let W (n k : ℕ) := (n.choose k:ℝ)^(s+1)
  let F (n : ℕ) := (ordinary (s+1) n:ℝ)
  have hF (n : ℕ) : 0 < F n := by dsimp [F]; exact_mod_cast ordinary_pos (s+1) n
  have hs (n : ℕ) : ∑ k ∈ range (n+1), W n k = F n := by simp [W,F,ordinary]
  have hlim : Tendsto (fun n : ℕ ↦ (C+|L|)*(1+Real.log n)^d/(n:ℝ)^(1/2:ℝ)) atTop (𝓝 0) := by
    simpa [mul_div_assoc] using (log_power_over_sqrt d).const_mul (C+|L|)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [h.central (ε/2) (by linarith),hgrowth,eventually_ge_atTop (1:ℕ),
    hlim.eventually_lt_const (show 0 < ε/2 by linarith)] with n hcent hg hn herr
  let t := (n:ℝ)^(3/4:ℝ)
  let B := (C+|L|)*(1+Real.log n)^d
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have ht : 0 < t := Real.rpow_pos_of_pos hn' _
  have hlog := Real.log_nonneg (show (1:ℝ) ≤ n by exact_mod_cast hn)
  have hbase : 1 ≤ (1+Real.log (n:ℝ))^d := one_le_pow₀ (by linarith)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hpt (k : ℕ) (hk : k ≤ n) :
      |f n k-L| ≤ ε/2+(B/t^2)*(2*(k:ℝ)-n)^2 := by
    by_cases hh : |2*(k:ℝ)-n| ≤ t
    · exact (hcent k hk hh).le.trans (le_add_of_nonneg_right (by positivity))
    · have h' : t^2 ≤ (2*(k:ℝ)-n)^2 := by simpa using pow_le_pow_left₀ ht.le (le_of_lt (lt_of_not_ge hh)) 2
      have hb : |f n k-L| ≤ B := (abs_sub _ _).trans (by
        dsimp [B]
        rw [add_mul]
        exact add_le_add (hg k hk) (by nlinarith [abs_nonneg L]))
      have ht' : B ≤ (B/t^2)*(2*(k:ℝ)-n)^2 := by
        calc
          B = (B/t^2)*t^2 := (div_mul_cancel₀ _ (by positivity)).symm
          _ ≤ _ := mul_le_mul_of_nonneg_left h' (by positivity)
      linarith
  have hvar := ordinary_variance_bound s n
  change ∑ k ∈ range (n+1), (2*(k:ℝ)-n)^2*W n k ≤ (n:ℝ)*F n at hvar
  have hb : |∑ k ∈ range (n+1), W n k * (f n k-L)| ≤ (ε/2)*F n+(B/t^2)*((n:ℝ)*F n) := by
    apply (abs_sum_le_sum_abs ..).trans
    calc
      _ ≤ ∑ k ∈ range (n+1), ((ε/2)*W n k+(B/t^2)*((2*(k:ℝ)-n)^2*W n k)) := by
        apply sum_le_sum
        intro k hk
        have hw : 0 ≤ W n k := by dsimp [W]; positivity
        rw [abs_mul,abs_of_nonneg hw]
        nlinarith [mul_le_mul_of_nonneg_left (hpt k (by have := mem_range.mp hk; omega)) hw]
      _ ≤ _ := by rw [sum_add_distrib,← mul_sum,← mul_sum,hs]; gcongr
  have hid : t^2 = (n:ℝ)*(n:ℝ)^(1/2:ℝ) := by
    calc
      t^2 = (n:ℝ)^((3/4:ℝ)*(2:ℕ)) := (Real.rpow_mul_natCast hn'.le _ 2).symm
      _ = (n:ℝ)^(1+(1/2:ℝ)) := by norm_num
      _ = _ := by rw [Real.rpow_add hn',Real.rpow_one]
  change dist ((∑ k ∈ range (n+1), W n k*f n k)/F n) L < ε
  rw [Real.dist_eq,div_sub' (hF n).ne', mul_comm (F n) L,abs_div,abs_of_pos (hF n),div_lt_iff₀ (hF n)]
  have he : (∑ k ∈ range (n+1), W n k*f n k)-L*F n =
      ∑ k ∈ range (n+1), W n k*(f n k-L) := by
    simp only [mul_sub,sum_sub_distrib,← sum_mul,hs,mul_comm L]
  rw [he]
  apply hb.trans_lt
  have hr : (B/t^2)*((n:ℝ)*F n) = (B/(n:ℝ)^(1/2:ℝ))*F n := by rw [hid]; field_simp
  rw [hr]
  change B/(n:ℝ)^(1/2:ℝ) < ε/2 at herr
  nlinarith [mul_lt_mul_of_pos_right herr (hF n)]

end BinomialPowerSums.Companions
