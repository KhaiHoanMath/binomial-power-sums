import BinomialPowerSums.SignedCriticalCertificate

/-!
# The signed exponent 5 differential equation

The order is 6 and the width is 5. Each pair of weight matrices records
the terms in two successive Pascal steps. Rows are indexed by increasing
powers of the column number. Their entries are indexed by increasing
powers of the row number. Reflection gives the other two matrices.
-/

namespace BinomialPowerSums.SignedRows.Power5

open PascalRows ComplexSeed
set_option maxRecDepth 3000
set_option maxHeartbeats 2000000

def rows : List (Fin 7 → ℤ) := [
  ![0, 784, 55664, 208544, 173264, 43904, 3136],
  ![-23520, -20780368, -280366016, -773112928, -598800608, -150041920, -10787840],
  ![-22777440, 25581242736, 397325180352, 830205566144, 487065650704, 96905985088, 5768415424],
  ![-9321308640, -1649509815520, -14562334516400, -26752858522400, -15152384798400, -2991996568000, -178393488000],
  ![101939387520, 23634667340160, 157078879990080, 215738090060000, 95909857870000, 15515164000000, 783078200000],
  ![-8432640000, -2913477120000, -22661314560000, -34270776000000, -16316280000000, -2781600000000, -146400000000]]

private noncomputable def w0 : Data := ⟨polynomial [0, 0, 0, 0, 49, -98, 49],
  combine [[0, 0, 0, 0, 49, -98, 49],
    [0, 0, 0, 245, -490, 245],
    [0, 0, 735, -1470, 735],
    [0, 1715, -3430, 1715],
    [3430, -6860, 3430]],
  combine [[0, 0, 0, 245, 1470, 3920, 6125],
    [0, 0, 735, 4410, 10045, 9800],
    [0, 1225, 7350, 16170, 13475],
    [1225, 7350, 16170, 13475]]⟩

private noncomputable def w1 : Data := ⟨polynomial [-23520, -150920, -401520, -564060, -959238, 367990, -168560],
  combine [[0, 0, 21840, 100380, -373933, 635040, -119560],
    [0, 32760, 150570, -2383430, 2865275, -665175],
    [21840, 100380, -7664055, 8285900, -2062900],
    [0, -18225305, 19127150, -4858350],
    [-36450610, 38254300, -9716700]],
  combine [[0, 0, 0, 962045, 4783100, 22946700, -17303125],
    [0, 0, 6842640, 24721375, 26646200, -27617625],
    [0, 12723235, 44659650, 30345700, -37932125],
    [12723235, 44659650, 30345700, -37932125]]⟩

private noncomputable def w2 : Data := ⟨polynomial [-22777440, -96459160, -80697140, 203458700, 520069429, 324367304, 90131491],
  combine [[0, 0, 28455120, 66311900, -5202521, -153652196, -47956634],
    [0, 42682680, 99467850, 183115370, -275143355, -50122545],
    [28455120, 66311900, 758474085, -332312440, 39292990],
    [0, 1909191515, -446650610, 218124060],
    [3818383030, -893301220, 436248120]],
  combine [[0, 0, 0, 920888055, 3610203610, -513979970, 643542625],
    [0, 0, 1081999200, 2437688495, -1708051520, 840007575],
    [0, 1243110345, 1265173380, -2902123070, 1036472525],
    [1243110345, 1265173380, -2902123070, 1036472525]]⟩

private noncomputable def w3 : Data := ⟨polynomial [-9321308640, -39641312760, -64994760900, -52486851500, -24741599900, -9877945250, -2787398250],
  combine [[0, 0, 367218960, 101101580, -2001171330, 759654200, 1412639625],
    [0, 550828440, 151652370, -3272169735, 688853425, 1880835500],
    [367218960, 101101580, -3082822290, -1042857300, 460143875],
    [0, -2704127400, -4506278750, -2381239375],
    [-5408254800, -9012557500, -4762478750]],
  combine [[0, 0, 0, -3667566210, -23202626050, -19296762750, -4802738750],
    [0, 0, -1411053105, -12380893025, -9165261375, -2502019375],
    [0, 845460000, -1559160000, 966240000, -201300000],
    [845460000, -1559160000, 966240000, -201300000]]⟩

private noncomputable def w4 : Data := ⟨polynomial [101939387520, 483686125040, 919568295020, 889635980000, 457491554375, 117780968750, 12235596875],
  combine [[0, 0, 29280000, -58560000, -124440000, 402600000, -274500000],
    [0, 43920000, -87840000, -193980000, 603900000, -366000000],
    [29280000, -58560000, -153720000, 402600000, -91500000],
    [0, -73200000, 0, 457500000],
    [-146400000, 0, 915000000]],
  combine [[0, 0, 0, 153720000, 1134600000, 2013000000, 915000000],
    [0, 0, 76860000, 567300000, 1006500000, 457500000]]⟩

private noncomputable def w5 : Data := ⟨polynomial [-8432640000, -43217280000, -90416640000, -98637000000, -59017500000, -18300000000, -2287500000],
  combine [],
  combine []⟩

theorem equation : act (d:=6) (alternatingSeries 5) rows = 0 := by
  apply initial
  unfold rows
  refine step (by decide) _ _ _ w0 ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  refine step (by decide) _ _ _ w1 ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  refine step (by decide) _ _ _ w2 ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  refine step (by decide) _ _ _ w3 ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  refine step (by decide) _ _ _ w4 ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  refine step (by decide) _ _ _ w5 ?_ ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  exact nil _ _ _ (by decide +kernel)

end BinomialPowerSums.SignedRows.Power5
