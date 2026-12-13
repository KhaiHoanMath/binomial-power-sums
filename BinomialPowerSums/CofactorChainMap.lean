import BinomialPowerSums.CofactorDivisibilityEvaluation
import BinomialPowerSums.TensorChainsRank

/-!
# The cyclic quotient at a negative row

In the basis of §9, the bottom degree of the `i`-th retained chain is
`parity q M + 2*i`. We send a vector of height `k` on that chain to an
explicit nonzero rational multiple of `u^(length - 1 - k)` in its cyclic
summand. The top vectors give the unit generators. For `u = rowFactor L M`
these generate over the polynomial ring, since multiplication by the
variable differs from multiplication by `u` by a scalar.
-/

namespace BinomialPowerSums.Cofactor

open Finset Module Polynomial TensorChains
noncomputable section

namespace ChainMap

variable {r q M : ℕ}

/-- Bottom degree of the retained chain. -/
private def degreeAt (i : Fin (chainCount r q M)) : Fin r :=
  ⟨parity q M + 2*i.val, by
    have hi := i.isLt
    unfold chainCount at hi
    omega⟩

private theorem degreeAt_injective (r q M : ℕ) :
    Function.Injective (degreeAt (r := r) (q := q) (M := M)) := by
  intro i j hij
  have h := congrArg Fin.val hij
  simp only [degreeAt] at h
  exact Fin.ext (by omega)

/-- Product of coefficients in the successive steps down to the bottom. -/
private def weight (j : Fin r) : ℕ → ℚ
  | 0 => 1
  | k+1 => ((k:ℚ) + 1) * ((len j : ℚ) - (k+1)) * weight j k

private theorem weight_ne_zero (j : Fin r) (k : ℕ) (hk : k < len j) :
    weight j k ≠ 0 := by
  induction k with
  | zero => simp [weight]
  | succ k ih =>
    rw [weight, ← Nat.cast_succ]
    apply mul_ne_zero _ (ih (by omega))
    apply mul_ne_zero (Nat.cast_ne_zero.mpr (by omega))
    rw [sub_ne_zero, Ne, Nat.cast_inj]
    omega

private theorem quotient_smul_one (I : Ideal ℚ[X]) (p : ℚ[X]) :
    p • (1 : ℚ[X] ⧸ I) = Ideal.Quotient.mk I p := by
  simpa only [smul_eq_mul, mul_one, Ideal.Quotient.mk_eq_mk, map_one] using
    (Submodule.Quotient.mk_smul I p (1 : ℚ[X])).symm

variable (r q M : ℕ) (u : ℚ[X])

private abbrev Rows := CyclicRows u (lengths r q M)

/-- The chosen generator for a retained chain, and zero for a discarded one. -/
private def generator (j : Fin r) : Rows r q M u :=
  fun i ↦ if j = degreeAt i then 1 else 0

private theorem generator_killed (j : Fin r) :
    u ^ len j • generator r q M u j = 0 := by
  funext i
  rw [Pi.smul_apply, Pi.zero_apply]
  unfold generator
  split
  · next h =>
    rw [h, quotient_smul_one, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (Set.mem_singleton _)
  · rw [smul_zero]

private def project : Space ℚ r →ₗ[ℚ] Rows r q M u :=
  (basis ℚ r).constr ℚ (fun i ↦ weight i.1 i.2.val •
    (u ^ (len i.1 - 1 - i.2.val) • generator r q M u i.1))

private theorem project_apply (j : Fin r) (k : ℕ) (hk : k < len j) :
    project r q M u (chain ℚ j k) =
      weight j k • (u ^ (len j - 1 - k) • generator r q M u j) := by
  have he := (basis ℚ r).constr_basis ℚ
    (fun i ↦ weight i.1 i.2.val • (u ^ (len i.1 - 1 - i.2.val) • generator r q M u i.1))
    ⟨j,⟨k,hk⟩⟩
  rw [basis_apply] at he
  exact he

private theorem project_lower_chain (j : Fin r) (k : ℕ) (hk : k < len j) :
    project r q M u (lower ℚ r (chain ℚ j k)) =
      u • project r q M u (chain ℚ j k) := by
  cases k with
  | zero =>
    rw [project_apply _ _ _ _ j 0 hk, chain_zero, lower_bottom, map_zero, weight, one_smul,
      ← mul_smul, ← pow_succ', show len j - 1 - 0 + 1 = len j by omega, generator_killed]
  | succ k =>
    rw [lower_chain_succ, map_smul, project_apply _ _ _ _ j k (by omega),
      project_apply _ _ _ _ j (k+1) hk, smul_smul, weight, smul_comm u, ← mul_smul,
      ← pow_succ', show len j - 1 - (k+1) + 1 = len j - 1 - k by omega]

private theorem project_lower (v : Space ℚ r) :
    project r q M u (lower ℚ r v) = u • project r q M u v := by
  have h : (project r q M u).comp (lower ℚ r) = u • project r q M u := by
    apply (basis ℚ r).ext
    intro i
    rw [basis_apply, LinearMap.comp_apply, LinearMap.smul_apply]
    exact project_lower_chain _ _ _ _ _ _ i.2.isLt
  exact LinearMap.congr_fun h v

private def character : ℚ := (if q = 1 then (1:ℚ) else -1)^M

private theorem degreeAt_sign (hq : q = 1 ∨ q = 2) (i : Fin (chainCount r q M)) :
    (-1:ℚ) ^ (degreeAt i).val = character q M := by
  rcases hq with rfl | rfl
  · have h : Even (degreeAt i).val := by
      rw [Nat.even_iff]
      dsimp [degreeAt, parity]
      omega
    rw [h.neg_one_pow]
    simp [character]
  · have h : Even (degreeAt i).val ↔ Even M := by
      rw [Nat.even_iff, Nat.even_iff]
      dsimp [degreeAt, parity]
      omega
    simp only [character, OfNat.ofNat_ne_one, if_false]
    by_cases he : Even M
    · rw [(h.mpr he).neg_one_pow, he.neg_one_pow]
    · rw [(Nat.not_even_iff_odd.mp (mt h.mp he)).neg_one_pow,
        (Nat.not_even_iff_odd.mp he).neg_one_pow]

/-- The image of the specified eigenspace of interchange. -/
private def projected : Submodule ℚ (Rows r q M u) :=
  Submodule.map (project r q M u)
    (LinearMap.ker (swap ℚ r - character q M • LinearMap.id))

private theorem mem_projected (z : Rows r q M u) :
    z ∈ projected r q M u ↔
      ∃ v, swap ℚ r v = character q M • v ∧ project r q M u v = z := by
  simp only [projected, Submodule.mem_map, LinearMap.mem_ker, LinearMap.sub_apply,
    LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero]

private theorem generator_mem (hq : q = 1 ∨ q = 2) (i : Fin (chainCount r q M)) :
    generator r q M u (degreeAt i) ∈ projected r q M u := by
  let j := degreeAt i
  let k := len j - 1
  have hl : 0 < len j := lengths_pos r q M i
  have hk : k < len j := Nat.sub_lt hl one_pos
  have hw := weight_ne_zero j k hk
  rw [mem_projected]
  refine ⟨(weight j k)⁻¹ • chain ℚ j k, ?_, ?_⟩
  · rw [map_smul, swap_chain, degreeAt_sign r q M hq i, smul_comm]
  · rw [map_smul, project_apply _ _ _ _ j k hk, inv_smul_smul₀ hw,
      show len j - 1 - k = 0 from Nat.sub_self _, pow_zero, one_smul]

private theorem lower_mem (z : Rows r q M u) (hz : z ∈ projected r q M u) :
    u • z ∈ projected r q M u := by
  rw [mem_projected] at hz ⊢
  obtain ⟨v,hv,rfl⟩ := hz
  refine ⟨lower ℚ r v, ?_, project_lower r q M u v⟩
  have hs : swap ℚ r (lower ℚ r v) = lower ℚ r (swap ℚ r v) := by
    ext a b
    exact add_comm _ _
  rw [hs, hv, map_smul]

variable (L : ℕ)

private theorem polynomial_mem (z : Rows r q M (rowFactor L M))
    (hz : z ∈ projected r q M (rowFactor L M)) (P : ℚ[X]) :
    P • z ∈ projected r q M (rowFactor L M) := by
  have hc (c : ℚ) : C c • z = c • z :=
    IsScalarTower.algebraMap_smul ℚ[X] c z
  have hx (v : Rows r q M (rowFactor L M)) (hv : v ∈ projected r q M (rowFactor L M)) :
      (X : ℚ[X]) • v ∈ projected r q M (rowFactor L M) := by
    let t : ℚ := -((L-M:ℕ) : ℚ)
    have hX : X = rowFactor L M + C t := (sub_add_cancel _ _).symm
    have ht : C t • v = t • v := IsScalarTower.algebraMap_smul ℚ[X] t v
    rw [hX, add_smul, ht]
    exact Submodule.add_mem _ (lower_mem r q M _ _ hv) (Submodule.smul_mem _ _ hv)
  induction P using Polynomial.induction_on with
  | C c =>
    rw [hc]
    exact Submodule.smul_mem _ _ hz
  | add P Q hP hQ =>
    rw [add_smul]
    exact Submodule.add_mem _ hP hQ
  | monomial n c ih =>
    rw [pow_succ, ← mul_assoc, mul_comm _ X, mul_smul]
    exact hx _ ih

private theorem project_onto (hq : q = 1 ∨ q = 2) (z : Rows r q M (rowFactor L M)) :
    z ∈ projected r q M (rowFactor L M) := by
  let u := rowFactor L M
  choose P hP using fun i ↦ Ideal.Quotient.mk_surjective (z i)
  have he : z = ∑ i, P i • generator r q M u (degreeAt i) := by
    funext i
    rw [Fintype.sum_apply, sum_eq_single i]
    · rw [Pi.smul_apply, generator, if_pos rfl, quotient_smul_one]
      exact (hP i).symm
    · intro j _ hj
      rw [Pi.smul_apply, generator, if_neg ((degreeAt_injective r q M).ne hj), smul_zero]
    · simp
  rw [he]
  exact Submodule.sum_mem _ fun i _ ↦ polynomial_mem r q M L _
    (generator_mem r q M u hq i) (P i)

end ChainMap

open ChainMap in
/-- The cyclic quotient used in Theorem A.3. The map is defined on the
whole tensor space and already surjective on the required eigenspace. -/
theorem exists_chainMap (r q M L : ℕ) (hq : q = 1 ∨ q = 2) :
    ∃ T : Space ℚ r →ₗ[ℚ] CyclicRows (rowFactor L M) (lengths r q M),
      (∀ v, T (lower ℚ r v) = rowFactor L M • T v) ∧
      ∀ z, ∃ v, swap ℚ r v = ((if q = 1 then (1:ℚ) else -1)^M) • v ∧ T v = z := by
  refine ⟨project r q M (rowFactor L M), project_lower r q M (rowFactor L M), fun z ↦ ?_⟩
  exact (mem_projected r q M (rowFactor L M) z).mp (project_onto r q M L hq z)

end
end BinomialPowerSums.Cofactor
