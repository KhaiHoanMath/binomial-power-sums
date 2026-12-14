import BinomialPowerSums.SignedSepticCertificate.Minor12
import BinomialPowerSums.SignedSepticCertificate.Minor02
import BinomialPowerSums.SignedSepticCertificate.Minor01

/-! # The signed seven-exponent minor in columns 012

These candidate integer tables are checked by reduction in Lean's kernel.
No external computation is used as a proof premise.
-/
namespace BinomialPowerSums.Coincident.SignedPrescribed.SepticCertificate
open ExponentialCertificate
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false

def matrix012 (i j : Fin 3) : Table :=
  deltaMatrix (i.natAdd 3) (![0,1,2] j)

def node012 : Table :=
  ([
    (8, 0), (12, 0),
    (16, 0), (18, 0),
    (20, 0), (24, -5991874560),
    (27, 0), (28, 0),
    (30, 21818160000), (32, 0),
    (36, 56043187200), (40, -628992000000),
    (42, 108287020800), (45, 0),
    (48, 6716473344000), (50, 0),
    (54, 0), (56, -20791107993600),
    (60, -8392688640000), (63, 0),
    (64, 199766310912000), (70, 19551823200000),
    (72, 1128701952000), (75, 0),
    (80, -372982579200000), (84, 67051323279360),
    (90, 41873176800000), (96, -3314872221696000),
    (100, 255528000000000), (105, -35193281760000),
    (108, -21586424832000), (120, -2417521075200000),
    (126, -168972560870400), (135, 0),
    (140, 433148083200000), (144, 20526573699072000),
    (150, 7546061250000000), (160, 25030243123200000),
    (162, 0), (168, 21767573134540800),
    (180, 25097893027200000), (189, 0),
    (200, -35852544000000000), (210, -29223990855360000),
    (216, -56786264994816000), (225, -16717428000000000),
    (240, -184400636313600000), (252, -142837062720307200),
    (270, -53246845260000000), (280, -173169616435200000),
    (300, 16746912000000000), (315, 61600378694400000),
    (324, 59011888884480000), (350, 236391655500000000),
    (360, 414621607680000000), (378, 259076977316640000),
    (400, 353009664000000000), (420, 1488039165446400000),
    (450, 162030456000000000), (525, -515763612000000000),
    (540, -169993095552000000), (600, -984566016000000000),
    (630, -3057611922993600000), (700, -2909435760000000000),
    (1050, 8331566040000000000)
  ] : Table)

theorem children012 (j : Fin 3) :
    determinant (fun i k : Fin 2 ↦ matrix012 i.succ (j.succAbove k)) =
      (![node12,node02,node01] j) := by
  fin_cases j
  · have he : (fun i k : Fin 2 ↦ matrix012 i.succ ((0 : Fin 3).succAbove k)) =
        matrix12 := by
      funext i k
      fin_cases i <;> fin_cases k <;> rfl
    exact (congrArg determinant he).trans node12_certificate
  · have he : (fun i k : Fin 2 ↦ matrix012 i.succ ((1 : Fin 3).succAbove k)) =
        matrix02 := by
      funext i k
      fin_cases i <;> fin_cases k <;> rfl
    exact (congrArg determinant he).trans node02_certificate
  · have he : (fun i k : Fin 2 ↦ matrix012 i.succ ((2 : Fin 3).succAbove k)) =
        matrix01 := by
      funext i k
      fin_cases i <;> fin_cases k <;> rfl
    exact (congrArg determinant he).trans node01_certificate

theorem node012_certificate :
    determinant matrix012 = node012 := by
  rw [determinant_succ]
  simp_rw [children012]
  decide +kernel

end BinomialPowerSums.Coincident.SignedPrescribed.SepticCertificate
