import BinomialPowerSums.OrthogonalSlopes

/-!
# An exceptional pair forces a fixed linear functional

If two normals do not generate a line of normals, their pairing
is constant under every unipotent motion of one of them. Otherwise
the motion makes the pairing arbitrarily large and the two-reflection
argument applies. Specialization propagates the resulting identity.
-/

namespace BinomialPowerSums.OrthogonalClosure

open Module Polynomial UnipotentOrbit
noncomputable section
set_option maxHeartbeats 550000
variable {V : Type} [AddCommGroup V] [Module ℂ V]
  (B : LinearMap.BilinForm ℂ V) (G : Subgroup (V ≃ₗ[ℂ] V))

variable {u : V ≃ₗ[ℂ] V}

def Bad (x : V) : Set V := {y | Axis B G y ∧ B y y = B x x ∧ ¬ Line B G x y}

private theorem line_orbit (hc : ClosedAxes B G) (x y : V) (hu : Unipotent u)
    (h : {n : ℕ | Line B G x ((u^n) y)}.Infinite) : Line B G x y := by
  intro t
  let w (n : ℕ) := x + t • (u^n) y
  have hw (f : V →ₗ[ℂ] ℂ) : ∃ p : ℂ[X], ∀ i : ℕ, p.eval (i:ℂ) = f (w i) := by
    obtain ⟨p,hp⟩ := polynomial hu y f
    refine ⟨C (f x) + C t * p,fun i => ?_⟩
    rw [eval_add,eval_C,eval_mul,eval_C,hp]
    simp only [w,map_add,map_smul,smul_eq_mul]
  have h0 := hc ℕ _ (Nat.cast_injective (R := ℂ)) w hw
    (Set.Infinite.mono (s := {n : ℕ | Line B G x ((u^n) y)}) (fun _ hi => hi t) h) 0
  unfold w at h0
  rw [pow_zero] at h0
  exact h0

private theorem bad_many (hp : Preserved B G) (hc : ClosedAxes B G)
    {x y : V} (hy : y ∈ Bad B G x) (hg : u ∈ G) (hu : Unipotent u) :
    {n : ℕ | (u^n) y ∈ Bad B G x}.Infinite := by
  have hfin : {n : ℕ | Line B G x ((u^n) y)}.Finite :=
    Classical.byContradiction fun h => hy.2.2 (line_orbit B G hc x y hu h)
  apply ((Set.infinite_univ : (Set.univ : Set ℕ).Infinite).sdiff hfin).mono
  exact fun n hn => ⟨conjugate B G hp hy.1 _ (G.pow_mem hg n),
    (hp _ (G.pow_mem hg n) y y).trans hy.2.1,hn.2⟩

open Filter in
private theorem bad_pairing (hs : B.IsSymm) (hp : Preserved B G) (hc : ClosedAxes B G)
    {x y : V} (hx : Axis B G x) (hn : B x x ≠ 0) (hy : y ∈ Bad B G x)
    (hg : u ∈ G) (hu : Unipotent u) : B x (u y) = B x y := by
  obtain ⟨p,hp'⟩ := polynomial hu y (B x)
  by_cases hd : p.natDegree = 0
  · have he := (hp' 1).symm.trans
      ((show p.eval ((1:ℕ):ℂ) = p.eval ((0:ℕ):ℂ) by rw [eq_C_of_natDegree_eq_zero hd,eval_C,eval_C]).trans
        (hp' 0))
    rw [pow_one,pow_zero] at he
    exact he
  have ht := p.tendsto_norm_atTop (natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero hd))
    (z := fun n : ℕ => (n:ℂ)) (l := atTop) (by
      simp only [Complex.norm_natCast]
      exact tendsto_natCast_atTop_atTop)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (ht.eventually (eventually_ge_atTop ‖B x x‖))
  apply (hy.2.2 (line_orbit B G hc x y hu ?_)).elim
  apply (Set.infinite_range_of_injective (f := fun n : ℕ => N+n)
    (fun _ _ h => Nat.add_left_cancel h)).mono
  rintro _ ⟨n,rfl⟩
  have hgu := G.pow_mem hg (N+n)
  apply dihedral B G hs hp hc hx (conjugate B G hp hy.1 _ hgu) hn
    ((hp _ hgu y y).trans hy.2.1)
  have he := hN (N+n) (Nat.le_add_right N n)
  rw [hp'] at he
  rw [norm_div,norm_mul,Complex.norm_ofNat,le_div_iff₀ (norm_pos_iff.mpr hn)]
  exact mul_le_mul_of_nonneg_left he (by norm_num)

theorem bad_stable (hp : Preserved B G) (hc : ClosedAxes B G) (x : V) :
    Stable G (Submodule.span ℂ (Bad B G x)) := by
  intro u hg hu y hy
  let W := Submodule.span ℂ (Bad B G x)
  induction hy using Submodule.span_induction with
  | zero => rw [map_zero]; exact W.zero_mem
  | add y z _ _ hy hz => rw [map_add]; exact W.add_mem hy hz
  | smul c y _ hy => rw [map_smul]; exact W.smul_mem _ hy
  | mem y hy =>
    by_contra hn
    obtain ⟨f,hf,hker⟩ := Submodule.exists_le_ker_of_notMem hn
    obtain ⟨p,hp'⟩ := polynomial hu y f
    have hz : p = 0 := by
      apply Polynomial.eq_of_infinite_eval_eq
      apply ((bad_many B G hp hc hy hg hu).image (Nat.cast_injective (R := ℂ)).injOn).mono
      rintro _ ⟨n,hn,rfl⟩
      change p.eval (n:ℂ) = (0:ℂ[X]).eval (n:ℂ)
      rw [hp',eval_zero]
      exact hker (Submodule.subset_span hn)
    have h1 := hp' 1
    rw [pow_one,hz,eval_zero] at h1
    exact hf h1.symm

theorem equal_line (hs : B.IsSymm) (hp : Preserved B G) (hc : ClosedAxes B G)
    (hir : UnipotentOrbit.Irreducible G) {x y : V} (hx : Axis B G x) (hy : Axis B G y)
    (hn : B x x ≠ 0) (hq : B y y = B x x) : Line B G x y := by
  by_contra he
  have htop : Submodule.span ℂ (Bad B G x) = ⊤ := by
    refine (hir _ (bad_stable B G hp hc x)).resolve_left fun hz => ?_
    have hm : y ∈ Submodule.span ℂ (Bad B G x) := Submodule.subset_span ⟨hy,hq,he⟩
    rw [hz,Submodule.mem_bot] at hm
    exact hn (hq.symm.trans (by rw [hm,map_zero]))
  have hk : Stable G (B x).ker := by
    intro u hg hu z hz
    have hspan : z ∈ Submodule.span ℂ (Bad B G x) := by rw [htop]; trivial
    have hfix : B x (u z) = B x z := by
      clear hz
      induction hspan using Submodule.span_induction with
      | zero => rw [map_zero]
      | add v w _ _ hv hw => rw [map_add,map_add,hv,hw,map_add]
      | smul c v _ hv => rw [map_smul,map_smul,hv,map_smul]
      | mem v hv => exact bad_pairing B G hs hp hc hx hn hv hg hu
    exact LinearMap.mem_ker.mpr (hfix.trans hz)
  have hz : (B x).ker = ⊥ :=
    (hir _ hk).resolve_right (fun ht => hn (LinearMap.mem_ker.mp (ht.symm ▸ Submodule.mem_top)))
  let c := B x y / B x x
  have hxy : y = c • x := by
    apply LinearMap.ker_eq_bot.mp hz
    rw [map_smul,smul_eq_mul,show c = B x y / B x x from rfl,div_mul_cancel₀ _ hn]
  apply he
  intro t
  rw [hxy,smul_smul]
  simpa only [add_smul,one_smul] using scale B G hx (1+t*c)

theorem any_line (hs : B.IsSymm) (hp : Preserved B G) (hc : ClosedAxes B G)
    (hir : UnipotentOrbit.Irreducible G) {x y : V} (hx : Axis B G x) (hy : Axis B G y)
    (hn : B x x ≠ 0) (hm : B y y ≠ 0) : Line B G x y := by
  obtain ⟨c,hc2⟩ := IsAlgClosed.exists_pow_nat_eq (B x x / B y y) (by decide : 0 < 2)
  have hc0 : c ≠ 0 := fun h => div_ne_zero hn hm (hc2.symm.trans (by rw [h,zero_pow (by decide)]))
  have he : B (c • y) (c • y) = B x x := by
    rw [map_smul,map_smul,LinearMap.smul_apply,smul_smul,smul_eq_mul,← pow_two,hc2,
      div_mul_cancel₀ _ hm]
  intro t
  have h := equal_line B G hs hp hc hir hx (scale B G hy c) hn he (t/c)
  rwa [smul_smul,div_mul_cancel₀ _ hc0] at h

end
end BinomialPowerSums.OrthogonalClosure
