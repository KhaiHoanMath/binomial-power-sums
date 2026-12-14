import BinomialPowerSums.SignedSepticCertificate.Basic

/-! # The signed seven-exponent minor in columns 02

These candidate integer tables are checked by reduction in Lean's kernel.
No external computation is used as a proof premise.
-/
namespace BinomialPowerSums.Coincident.SignedPrescribed.SepticCertificate
open ExponentialCertificate
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false

def matrix02 (i j : Fin 2) : Table :=
  deltaMatrix (i.natAdd 4) (![0,2] j)

def node02 : Table :=
  ([
    (4, 0), (6, 1034208),
    (8, -175472640), (9, 0),
    (10, 218400000), (12, 2592414720),
    (14, -1403720640), (15, -737100000),
    (16, 11560550400), (18, -8156635200),
    (20, -16934400000), (21, 5685068592),
    (24, -156067430400), (30, -172651500000),
    (36, 680748364800), (40, 980582400000),
    (42, 778048467840), (45, 1157360400000),
    (54, -910677297600), (60, -4688409600000),
    (63, -3731561401680), (70, -5657236200000),
    (105, 27771886800000)
  ] : Table)

theorem node02_certificate :
    determinant matrix02 = node02 := by
  decide +kernel

end BinomialPowerSums.Coincident.SignedPrescribed.SepticCertificate
