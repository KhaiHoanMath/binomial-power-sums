import BinomialPowerSums.SignedPrescribedSexticCertificate

/-! # The sixth harmonic coefficient and its difference matrix

These candidate integer tables are checked by reduction in Lean's kernel.
No external computation is used as a proof premise.
-/
namespace BinomialPowerSums.Coincident.SignedPrescribed.SepticCertificate
open ExponentialCertificate
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false

/-- The negative sixth quotient coefficient multiplied by 180180,
with the constant offset 184721 removed. -/
def coordinate6 : Table :=
  ([
    (2, -2025153), (3, 360360),
    (4, 12307581), (5, -780780),
    (6, -7377227), (7, 1045044),
    (8, -37310130), (9, -1238094),
    (10, 3363360), (11, 1390246),
    (12, 36881988), (13, -757913),
    (14, -4180176), (15, 2791932),
    (16, 62023962), (18, -2568852),
    (20, -14669226), (21, -564564),
    (22, -695123), (24, -77231154),
    (28, 5189184), (30, -7495488),
    (32, -48828780), (35, 180180),
    (36, 20534085), (40, 22486464),
    (42, -876876), (45, 4444440),
    (48, 62582520), (54, 619047),
    (55, -957814), (56, 5519514),
    (60, 15735720), (64, 15495480),
    (66, -720720), (70, -1783782),
    (72, -23737428), (75, -3123120),
    (78, 547703), (80, -20570550),
    (84, -4792788), (90, -14654640),
    (96, -18558540), (100, 1561560),
    (105, 1045044), (108, 1801800),
    (110, 478907), (112, -11051040),
    (120, -1831830), (126, 1837836),
    (135, 360360), (140, 4522518),
    (144, 8388666), (150, 2522520),
    (160, 7087080), (165, 637494),
    (168, 5903898), (180, 6456450),
    (200, -1261260), (210, 300300),
    (216, -1294722), (220, 720720),
    (224, 5045040), (225, 1441440),
    (240, -2822820), (252, -1633632),
    (270, -720720), (280, -3993990),
    (286, -394823), (300, -1921920),
    (315, -564564), (330, -685971),
    (336, -2828826), (350, 390390),
    (360, 120120), (400, 600600),
    (420, 102102), (462, 120120),
    (495, -720720), (504, 1159158),
    (525, 180180), (560, 240240),
    (630, 360360), (660, 183612),
    (700, -210210), (715, 268697),
    (756, -252252), (792, 720720),
    (924, -420420), (1287, -156585),
    (1716, 51480)
  ] : Table)

def coordinates : Fin 6 → Table :=
  ![QuinticCertificate.coordinate1, QuinticCertificate.coordinate2,
    QuinticCertificate.coordinate3, QuinticCertificate.coordinate4,
    SexticCertificate.coordinate5, coordinate6]

def deltaMatrix (i j : Fin 6) : Table := shift i.val (difference (coordinates j))

end BinomialPowerSums.Coincident.SignedPrescribed.SepticCertificate
