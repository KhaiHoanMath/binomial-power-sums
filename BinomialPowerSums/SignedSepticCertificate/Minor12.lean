import BinomialPowerSums.SignedSepticCertificate.Basic

/-! # The signed seven-exponent minor in columns 12

These candidate integer tables are checked by reduction in Lean's kernel.
No external computation is used as a proof premise.
-/
namespace BinomialPowerSums.Coincident.SignedPrescribed.SepticCertificate
open ExponentialCertificate
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false

def matrix12 (i j : Fin 2) : Table :=
  deltaMatrix (i.natAdd 4) (![1,2] j)

def node12 : Table :=
  ([
    (4, 0), (6, 51166080),
    (8, -5924782080), (9, 0),
    (10, 4531800000), (12, 110634854400),
    (14, -91241841600), (15, -22113000000),
    (16, 751435776000), (18, -370355328000),
    (20, -684230400000), (21, 341104115520),
    (24, -11342757888000), (25, 0),
    (28, 3638443898880), (30, -11054232000000),
    (32, -33294385152000), (35, -2851307550000),
    (36, 41804298547200), (40, 118347264000000),
    (42, 45456588676800), (45, 69441624000000),
    (48, 441046558310400), (50, -33271875000000),
    (54, -54640637856000), (60, 209127744000000),
    (63, -223893684100800), (70, -415095924600000),
    (72, -1898589553459200), (75, -967443750000000),
    (80, -3548676096000000), (84, -3007362077798400),
    (90, -2333183454000000), (100, 4149600000000000),
    (105, 4993494156000000), (108, 2622750617088000),
    (120, 15106839552000000), (126, 11194684205040000),
    (140, 22958093088000000), (150, 5358150000000000),
    (175, -26116502343750000), (180, -5396606208000000),
    (200, -30643200000000000), (210, -115943543289000000),
    (350, 241075406250000000)
  ] : Table)

theorem node12_certificate :
    determinant matrix12 = node12 := by
  decide +kernel

end BinomialPowerSums.Coincident.SignedPrescribed.SepticCertificate
