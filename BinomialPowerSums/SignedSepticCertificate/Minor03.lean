import BinomialPowerSums.SignedSepticCertificate.Basic

/-! # The signed seven-exponent minor in columns 03

These candidate integer tables are checked by reduction in Lean's kernel.
No external computation is used as a proof premise.
-/
namespace BinomialPowerSums.Coincident.SignedPrescribed.SepticCertificate
open ExponentialCertificate
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false

def matrix03 (i j : Fin 2) : Table :=
  deltaMatrix (i.natAdd 4) (![0,3] j)

def node03 : Table :=
  ([
    (4, 0), (6, 12239424),
    (8, -1880653824), (9, 0),
    (10, 1310400000), (12, 28344701952),
    (14, -16844647680), (15, -4422600000),
    (16, 289013760000), (18, -38649223872),
    (20, -290304000000), (21, 68220823104),
    (24, -4775384678400), (27, -220858376544),
    (28, 700737343488), (30, -1933696800000),
    (32, -12207941222400), (36, 23110172467200),
    (40, 29785190400000), (42, 6084722379456),
    (45, 15045685200000), (48, 185996704481280),
    (54, -32784382713600), (56, 69590467215360),
    (60, 12285302400000), (63, -44778736820160),
    (70, -67886834400000), (72, -1119988372930560),
    (80, -917825126400000), (84, -661109438545920),
    (90, -1380813625800000), (105, 333262641600000),
    (108, 2449443370429440), (112, -4710739319193600),
    (120, 7504474521600000), (126, 1591137781676352),
    (135, 3093624349200000), (140, 11355615936000000),
    (168, 40256880833691648), (180, -14827440096000000),
    (210, -56642396769000000), (252, -147272628737977344),
    (378, 316404648893088000)
  ] : Table)

theorem node03_certificate :
    determinant matrix03 = node03 := by
  decide +kernel

end BinomialPowerSums.Coincident.SignedPrescribed.SepticCertificate
