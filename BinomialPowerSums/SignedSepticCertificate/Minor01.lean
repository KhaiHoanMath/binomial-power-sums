import BinomialPowerSums.SignedSepticCertificate.Basic

/-! # The signed seven-exponent minor in columns 01

These candidate integer tables are checked by reduction in Lean's kernel.
No external computation is used as a proof premise.
-/
namespace BinomialPowerSums.Coincident.SignedPrescribed.SepticCertificate
open ExponentialCertificate
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false

def matrix01 (i j : Fin 2) : Table :=
  deltaMatrix (i.natAdd 4) (![0,1] j)

def node01 : Table :=
  ([
    (4, 0), (6, 25920),
    (8, -8847360), (9, 0),
    (10, 15600000), (12, 97044480),
    (15, -52650000), (18, -283435200),
    (20, -460800000), (30, 2041200000)
  ] : Table)

theorem node01_certificate :
    determinant matrix01 = node01 := by
  decide +kernel

end BinomialPowerSums.Coincident.SignedPrescribed.SepticCertificate
