import BinomialPowerSums.JetExtensionPrimitive

/-!
# Transporting actions through a transcendental primitive

Automorphisms fixing the integrand act on the new rational function
field coefficientwise. This action respects the differential structure
and fixes the new variable. Evaluation at a transcendental primitive
embeds the extension in the same differential overfield.
-/

namespace BinomialPowerSums.JetExtension

open Polynomial SeedGalois
open FifthComplex (K)
open scoped Differential RatFunc
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] FifthComplex.parameter
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 700000

variable {S E : Type} [Field S] [Field E]

local notation "T" => RatFunc S
local notation "embedPoly" => (algebraMap S[X] T)
local notation "inc" => (algebraMap S T)

section
variable [Algebra S E]
  (x : E) (hx : Transcendental S x)

def evaluate (hx : Transcendental S x) : T →+* E :=
  IsFractionRing.lift (g := (aeval x : S[X] →ₐ[S] E).toRingHom)
    (transcendental_iff_injective.mp hx)

theorem evaluate_poly (p : S[X]) : evaluate x hx (embedPoly p) = aeval x p := by
  unfold evaluate
  exact IsFractionRing.lift_algebraMap
    (g := (aeval x : S[X] →ₐ[S] E).toRingHom) (transcendental_iff_injective.mp hx) p

theorem evaluate_inc (s : S) : evaluate x hx (inc s) = algebraMap S E s := by
  rw [RatFunc.algebraMap_eq_C,← RatFunc.algebraMap_C,evaluate_poly,aeval_C]

theorem evaluate_x : evaluate x hx RatFunc.X = x := by
  rw [← RatFunc.algebraMap_X,evaluate_poly,aeval_X]

variable [Differential S] [Differential E] [DifferentialAlgebra S E]

theorem evaluate_differential (a : S) (ha : x′ = algebraMap S E a) (u : T) :
    evaluate x hx (FormalLog.derivative S a u) = (evaluate x hx u)′ := by
  have h (p : S[X]) : evaluate x hx (FormalLog.derivative S a (embedPoly p)) =
      (evaluate x hx (embedPoly p))′ := by
    rw [FormalLog.derivative_polynomial,evaluate_poly,evaluate_poly]
    exact (Differential.deriv_aeval_eq_implicitDeriv x _ (by rw [aeval_C,ha]) p).symm
  induction u using RatFunc.induction_on with
  | f p q _ =>
    simp only [map_div₀,Derivation.leibniz_div,smul_eq_mul,map_sub,map_mul,map_pow,map_inv₀,h]

end

section
variable [Algebra K S] [Differential S]

@[instance_reducible] def rationalAlgebra (S : Type) [Field S] [Algebra K S] :
    Algebra K (RatFunc S) :=
  ((algebraMap S (RatFunc S)).comp (algebraMap K S)).toAlgebra

attribute [local instance 2300] rationalAlgebra

def rationalInclusion : S →ₐ[K] T :=
  { inc with commutes' := fun _ => rfl }

def coefficientAction (g : automorphisms S) : T ≃+* T :=
  IsFractionRing.ringEquivOfRingEquiv (A := S[X]) (B := S[X])
    (Polynomial.mapEquiv g.val.toRingEquiv)

theorem coefficientAction_poly (g : automorphisms S) (p : S[X]) :
    coefficientAction g (embedPoly p) = embedPoly (p.map g.val.toRingHom) := by
  rw [coefficientAction,IsFractionRing.ringEquivOfRingEquiv_algebraMap]
  rfl

theorem coefficientAction_inc (g : automorphisms S) (s : S) :
    coefficientAction g (inc s) = inc (g.val s) := by
  rw [RatFunc.algebraMap_eq_C,← RatFunc.algebraMap_C,coefficientAction_poly,map_C,
    RatFunc.algebraMap_C]
  rfl

theorem coefficientAction_x (g : automorphisms S) :
    coefficientAction g RatFunc.X = RatFunc.X := by
  rw [← RatFunc.algebraMap_X,coefficientAction_poly,Polynomial.map_X]

theorem coefficientAction_deriv (g : automorphisms S) (a : S) (ha : g.val a = a) (u : T) :
    FormalLog.derivative S a (coefficientAction g u) =
      coefficientAction g (FormalLog.derivative S a u) := by
  have h (p : S[X]) : FormalLog.derivative S a (coefficientAction g (embedPoly p)) =
      coefficientAction g (FormalLog.derivative S a (embedPoly p)) := by
    induction p using Polynomial.induction_on with
    | C b =>
      rw [RatFunc.algebraMap_C]
      change FormalLog.derivative S a (coefficientAction g (inc b)) =
        coefficientAction g (FormalLog.derivative S a (inc b))
      rw [coefficientAction_inc,FormalLog.derivative_coefficient,
        FormalLog.derivative_coefficient,coefficientAction_inc,g.prop]
    | add p q hp hq => simp only [map_add,hp,hq]
    | monomial n b ih =>
      rw [pow_succ,← mul_assoc,map_mul _ (C b * X ^ n),RatFunc.algebraMap_X,
        map_mul,coefficientAction_x,Derivation.leibniz,Derivation.leibniz,ih,
        FormalLog.derivative_log,smul_eq_mul,smul_eq_mul,smul_eq_mul,smul_eq_mul,
        map_add]
      simp only [map_mul,coefficientAction_inc,ha,coefficientAction_x]
  induction u using RatFunc.induction_on with
  | f p q _ =>
    simp only [map_div₀,Derivation.leibniz_div,smul_eq_mul,map_sub,map_mul,map_pow,map_inv₀,h]

variable {G : Type} [Group G] (ρ : G →* automorphisms S) (a : S)

def rationalAction (ha : ∀ g, (ρ g).val a = a) :
    let _ : Differential T := FormalLog.differential S a
    G →* automorphisms T := by
  let : Differential T := FormalLog.differential S a
  let A (g : G) : automorphisms T :=
    ⟨{ coefficientAction (ρ g) with
        commutes' := by
          intro b
          change coefficientAction (ρ g) (inc (algebraMap K S b)) = inc (algebraMap K S b)
          rw [coefficientAction_inc,(ρ g).val.commutes] },
      coefficientAction_deriv (ρ g) a (ha g)⟩
  refine ⟨⟨A,?_⟩,?_⟩
  · apply Subtype.ext
    apply AlgEquiv.ext
    intro x
    change coefficientAction (ρ 1) x = x
    rw [map_one]
    induction x using RatFunc.induction_on with
    | f p q _ =>
      rw [map_div₀,coefficientAction_poly,coefficientAction_poly]
      change embedPoly (p.map (RingHom.id S)) / embedPoly (q.map (RingHom.id S)) = _
      rw [Polynomial.map_id,Polynomial.map_id]
  · intro g h
    apply Subtype.ext
    apply AlgEquiv.ext
    intro x
    change coefficientAction (ρ (g*h)) x = coefficientAction (ρ g) (coefficientAction (ρ h) x)
    rw [map_mul]
    induction x using RatFunc.induction_on with
    | f p q _ =>
      simp only [map_div₀,coefficientAction_poly,Polynomial.map_map]
      rfl

end
end
end BinomialPowerSums.JetExtension
