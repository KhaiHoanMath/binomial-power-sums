import BinomialPowerSums.OrdinaryCriticalTransfer

/-!
# An explicit differential equation for ordinary powers, r = 6

The equation has order 6 and 7 coefficient rows. In each row c
the entries multiply falling factorials of the Euler operator.
The auxiliary polynomials a, b are checked by the local Pascal identity.
-/

namespace BinomialPowerSums.PascalRows.Ordinary.Six

open KroneckerCheck KroneckerCheck.Term ComplexSeed
noncomputable section
set_option maxRecDepth 8000
set_option maxHeartbeats 1000000

def c0 : Fin 7 → ℤ := ![0, 0, -144, -585, -495, -126, -9]

private def a0 : Term :=
  (9*u^5 + (-9)*u^6) +
  v^1 * (54*u^4 + (-54)*u^5) +
  v^2 * (189*u^3 + (-189)*u^4) +
  v^3 * (504*u^2 + (-504)*u^3) +
  v^4 * (1134*u^1 + (-1134)*u^2) +
  v^5 * (2268 + (-2268)*u^1)

private def b0 : Term :=
  (4158*u^5 + (-4158)*u^6) +
  v^1 * ((-17820)*u^4 + 17820*u^5) +
  v^2 * (31185*u^3 + (-31185)*u^4) +
  v^3 * ((-27720)*u^2 + 27720*u^3) +
  v^4 * (12474*u^1 + (-12474)*u^2) +
  v^5 * ((-2268) + 2268*u^1)

private theorem step0 : Step 6 (carry 0 0) c0 a0 b0 := by
  constructor <;> decide +kernel

def c1 : Fin 7 → ℤ := ![0, 3240, 30330, 35235, 6375, -1308, -219]

private def a1 : Term :=
  ((-105)*u^3 + (-735)*u^4 + (-1038)*u^5 + (-4386)*u^6) +
  v^1 * ((-252)*u^2 + (-1764)*u^3 + 2466*u^4 + (-8550)*u^5) +
  v^2 * ((-315)*u^1 + (-2205)*u^2 + 19404*u^3 + (-16884)*u^4) +
  v^3 * ((-210) + (-1470)*u^1 + 63210*u^2 + (-33558)*u^3) +
  v^4 * (150822*u^1 + (-66906)*u^2) +
  v^5 * (301644 + (-133812)*u^1)

private def b1 : Term :=
  ((-882)*u^3 + (-6174)*u^4 + 536508*u^5 + (-264096)*u^6) +
  v^1 * (1512*u^2 + 10584*u^3 + (-2342412)*u^4 + 1079676*u^5) +
  v^2 * ((-945)*u^1 + (-6615)*u^2 + 4130406*u^3 + (-1857114)*u^4) +
  v^3 * (210 + 1470*u^1 + (-3682938)*u^2 + 1639302*u^3) +
  v^4 * (1659042*u^1 + (-735966)*u^2) +
  v^5 * ((-301644) + 133812*u^1)

private theorem step1 : Step 6 (carry a0 b0) c1 a1 b1 := by
  constructor <;> decide +kernel

def c2 : Fin 7 → ℤ := ![12528, 953802, 5673164, 8026945, 3791035, 654306, 35117]

private def a2 : Term :=
  (15505*u^3 + 74985*u^4 + 131805*u^5 + (-233365)*u^6) +
  v^1 * (37212*u^2 + 132012*u^3 + 92286*u^4 + (-329064)*u^5) +
  v^2 * (46515*u^1 + 153027*u^2 + 148365*u^3 + (-347907)*u^4) +
  v^3 * (31010 + 102018*u^1 + 395640*u^2 + (-213038)*u^3) +
  v^4 * (890190*u^1 + 56700*u^2) +
  v^5 * (1780380 + 113400*u^1)

private def b2 : Term :=
  (130242*u^3 + 462042*u^4 + 3438666*u^5 + (-953274)*u^6) +
  v^1 * ((-223272)*u^2 + (-744120)*u^3 + (-14038596)*u^4 + 870192*u^5) +
  v^2 * (139545*u^1 + 459081*u^2 + 24480225*u^3 + 487179*u^4) +
  v^3 * ((-31010) + (-102018)*u^1 + (-21760200)*u^2 + (-1147762)*u^3) +
  v^4 * (9792090*u^1 + 623700*u^2) +
  v^5 * ((-1780380) + (-113400)*u^1)

private theorem step2 : Step 6 (carry a1 b1) c2 a2 b2 := by
  constructor <;> decide +kernel

def c3 : Fin 7 → ℤ := ![22140, 28124010, 192142240, 266362280, 119278750, 19427551, 986984]

private def a3 : Term :=
  ((-66955)*u^3 + 286220*u^4 + 1943620*u^5 + (-199655)*u^6) +
  v^1 * ((-160692)*u^2 + 145848*u^3 + 1395408*u^4 + (-656802)*u^5) +
  v^2 * ((-200865)*u^1 + 47040*u^2 + 960540*u^3 + (-806715)*u^4) +
  v^3 * ((-133910) + 31360*u^1 + 752360*u^2 + (-342160)*u^3) +
  v^4 * (336000*u^1 + 586950*u^2) +
  v^5 * (672000 + 1173900*u^1)

private def b3 : Term :=
  ((-562422)*u^3 + 510468*u^4 + 6059928*u^5 + (-244482)*u^6) +
  v^1 * (964152*u^2 + (-334008)*u^3 + (-10277568)*u^4 + (-4920588)*u^5) +
  v^2 * ((-602595)*u^1 + 141120*u^2 + 11953620*u^3 + 13427505*u^4) +
  v^3 * (133910 + (-31360)*u^1 + (-8816360)*u^2 + (-13744640)*u^3) +
  v^4 * (3696000*u^1 + 6456450*u^2) +
  v^5 * ((-672000) + (-1173900)*u^1)

private theorem step3 : Step 6 (carry a2 b2) c3 a3 b3 := by
  constructor <;> decide +kernel

def c4 : Fin 7 → ℤ := ![-3926460, -102614850, -165527770, 53486730, 94430180, 22883417, 1434662]

private def a4 : Term :=
  (5250*u^3 + 241650*u^4 + 1781625*u^5 + 990525*u^6) +
  v^1 * (12600*u^2 + 52560*u^3 + 775650*u^4 + 365760*u^5) +
  v^2 * (15750*u^1 + (-66150)*u^2 + 92925*u^3 + (-42525)*u^4) +
  v^3 * (10500 + (-44100)*u^1 + 56700*u^2 + (-17850)*u^3) +
  v^4 * ((-15750)*u^1 + 31500*u^2) +
  v^5 * ((-31500) + 63000*u^1)

private def b4 : Term :=
  (44100*u^3 + 183960*u^4 + 2659650*u^5 + 1390410*u^6) +
  v^1 * ((-75600)*u^2 + 212040*u^3 + (-911100)*u^4 + (-668160)*u^5) +
  v^2 * (47250*u^1 + (-198450)*u^2 + (-146475)*u^3 + 722925*u^4) +
  v^3 * ((-10500) + 44100*u^1 + 321300*u^2 + (-738150)*u^3) +
  v^4 * ((-173250)*u^1 + 346500*u^2) +
  v^5 * (31500 + (-63000)*u^1)

private theorem step4 : Step 6 (carry a3 b3) c4 a4 b4 := by
  constructor <;> decide +kernel

def c5 : Fin 7 → ℤ := ![-6038100, -267106200, -1056586500, -1074543840, -386290560, -52926750, -2326935]

private def a5 : Term :=
  (4500*u^4 + 36000*u^5 + 54000*u^6) +
  v^1 * (1800*u^3 + 14400*u^4 + 21600*u^5)

private def b5 : Term :=
  (6300*u^4 + 50400*u^5 + 75600*u^6) +
  v^1 * ((-1800)*u^3 + (-14400)*u^4 + (-21600)*u^5)

private theorem step5 : Step 6 (carry a4 b4) c5 a5 b5 := by
  constructor <;> decide +kernel

def c6 : Fin 7 → ℤ := ![-189000, -10107000, -44740800, -49534200, -19112400, -2786400, -129600]

private theorem step6 : Step 6 (carry a5 b5) c6 0 0 := by
  constructor <;> decide +kernel

def rows : List (Fin 7 → ℤ) := [c0, c1, c2, c3, c4, c5, c6]

theorem equation : act (ordinarySeries 6) rows = 0 := by
  have hr : 0 < 6 := by decide
  apply begin_steps
  unfold rows
  apply step0.apply hr
  apply step1.apply hr
  apply step2.apply hr
  apply step3.apply hr
  apply step4.apply hr
  apply step5.apply hr
  apply step6.apply hr
  exact end_steps _ _

end
end BinomialPowerSums.PascalRows.Ordinary.Six
