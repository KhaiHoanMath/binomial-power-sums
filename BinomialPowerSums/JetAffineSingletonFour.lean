import BinomialPowerSums.OrdinaryCriticalTransfer

/-!
# An explicit differential equation for ordinary powers, r = 4

The equation has order 3 and 3 coefficient rows. In each row c
the entries multiply falling factorials of the Euler operator.
The auxiliary polynomials a, b are checked by the local Pascal identity.
-/

namespace BinomialPowerSums.PascalRows.Ordinary.Four

open KroneckerCheck KroneckerCheck.Term ComplexSeed
noncomputable section
set_option maxRecDepth 8000
set_option maxHeartbeats 1000000

def c0 : Fin 4 → ℤ := ![0, -1, -3, -1]

private def a0 : Term :=
  ((-1)*u^3) +
  v^1 * ((-4)*u^2) +
  v^2 * ((-10)*u^1) +
  v^3 * ((-20))

private def b0 : Term :=
  ((-35)*u^3) +
  v^1 * (84*u^2) +
  v^2 * ((-70)*u^1) +
  v^3 * (20)

private theorem step0 : Step 4 (carry 0 0) c0 a0 b0 := by
  constructor <;> decide +kernel

def c1 : Fin 4 → ℤ := ![2, 40, 54, 12]

private def a1 : Term :=
  ((-6)*u^2 + (-24)*u^3) +
  v^1 * ((-4)*u^1 + (-16)*u^2)

private def b1 : Term :=
  ((-10)*u^2 + (-40)*u^3) +
  v^1 * (4*u^1 + 16*u^2)

private theorem step1 : Step 4 (carry a0 b0) c1 a1 b1 := by
  constructor <;> decide +kernel

def c2 : Fin 4 → ℤ := ![60, 444, 384, 64]

private theorem step2 : Step 4 (carry a1 b1) c2 0 0 := by
  constructor <;> decide +kernel

def rows : List (Fin 4 → ℤ) := [c0, c1, c2]

theorem equation : act (ordinarySeries 4) rows = 0 := by
  have hr : 0 < 4 := by decide
  apply begin_steps
  unfold rows
  apply step0.apply hr
  apply step1.apply hr
  apply step2.apply hr
  exact end_steps _ _

end
end BinomialPowerSums.PascalRows.Ordinary.Four
