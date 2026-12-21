import theorem.GridTiedConverter.GFM.HopfBautinW2DataTruncations

/-! # The line `w = 2` of the zero-current Hopf boundary, part `TruncationCertificatesT1Row4Data`

Part `TruncationCertificatesT1Row4Data` of the proof split of
`theorem.GridTiedConverter.GFM.HopfBautinW2Data`. The data are exact rational functions of `s`
(integer numerators over products of powers of `bases`); the certificate modules prove the
identities between them from `Dynamics.PolyCertificate.PExpr` certificate expressions whose value
the kernel evaluates (`PExpr.val_eq_zero`, `decide +kernel`), or by `field_simp` and `ring`.

Source: proof split of `theorem.GridTiedConverter.GFM.HopfBautinW2Data`; the model boundary, the
literature and the complete results are stated in the header of
`theorem.GridTiedConverter.GFM.HopfBautinW2DataManifold`.

Results
* `cT1_41_inner` — The factored certificate body of `T1_41_val`.
* `cT1_41_val` — The certificate expression of `T1_41_val`.

Scope.
* One proof step of `theorem.GridTiedConverter.GFM.HopfBautinW2Data`; the model boundary is stated
  in `theorem.GridTiedConverter.GFM.HopfBautinW2DataManifold`.
-/

noncomputable section
namespace powerlib.GFM.Line.VSM
namespace BautinW2
open powerlib.Dynamics.PolyCertificate Dynamics.Degenerate.PlanarFocus

/-- The factored certificate body of `T1_41_val`. -/
def cT1_41_inner : PExpr :=
  (.add (.add (.add (.add (.atom [98415, -39366, 470205, -174960, 918540, -309096, 943380,
    -274320, 547890, -127716, 182630, -30480, 34940, -3816, 3780, -240, 215, -6, 5] []) (.mul (.atom [108, 0, 120, 0, 12] []) (.atom nCM2_40 eCM2_40))) (.add (.mul (.atom [108, 0, 120, 0, 12] []) (.atom nCM2_31 eCM2_31)) (.add (.mul (.atom [-4374, 0, -14580, 0, -17658, 0, -9240, 0, -1962, 0, -180, 0, -6] []) (.atom
    nCM2_20 eCM2_20)) (.mul (.atom [-1458, 0, -4860, 0, -5886, 0, -3080, 0,
    -654, 0, -60, 0, -2] []) (.atom nCM2_11 eCM2_11))))) (.add (.add (.mul (.atom [-972, 0,
    -2160, 0, -1416, 0, -240, 0, -12] []) (.atom nCM1_30 eCM1_30)) (.add (.mul
    (.atom [-486, 0, -1080, 0, -708, 0, -120, 0, -6] []) (.atom nCM1_21 eCM1_21)) (.mul (.atom [-36, 60, 12, 12] []) (.atom nCA_40 eCA_40)))) (.add (.mul
    (.atom [36, 60, -12, 12] []) (.atom nCA_31 eCA_31)) (.add (.mul (.atom [-1296,
    0, -1872, 0, -624, 0, -48] []) (.atom nCA_30 eCA_30)) (.mul (.mul (.atom
    [12] []) (.atom nCA_30 eCA_30)) (.atom nCM2_11 eCM2_11)))))) (.add (.add (.add (.mul (.atom
    [-648, 432, -936, 480, -312, 48, -24] []) (.atom nCA_21 eCA_21)) (.mul
    (.mul (.atom [12] []) (.atom nCA_21 eCA_21)) (.atom nCM2_20 eCM2_20))) (.add (.mul (.atom [-1458, -7290, -2754, -17658, -1044, -13860, 348, -3924, 102, -450, 6, -18] [])
    (.atom nCA_20 eCA_20)) (.add (.mul (.mul (.atom [12] []) (.atom nCA_20
    eCA_20)) (.atom nCM2_21 eCM2_21)) (.mul (.mul (.atom [-108, 0, -120, 0,
    -12] []) (.atom nCA_20 eCA_20)) (.atom nCM1_20 eCM1_20))))) (.add (.add (.mul (.mul
    (.atom [-108, 0, -120, 0, -12] []) (.atom nCA_20 eCA_20)) (.atom nCM1_11 eCM1_11)) (.add (.mul (.atom [-36, -24, -12] []) (.pow (.atom nCA_20 eCA_20) 2)) (.mul (.atom [-1458, -2430, -2754, -5886, -1044, -4620, 348, -1308, 102, -150, 6, -6] [])
    (.atom nCA_11 eCA_11)))) (.add (.mul (.mul (.atom [12] []) (.atom nCA_11
    eCA_11)) (.atom nCM2_30 eCM2_30)) (.add (.mul (.mul (.atom [-108, 0, -120, 0,
    -12] []) (.atom nCA_11 eCA_11)) (.atom nCM1_20 eCM1_20)) (.mul (.mul
    (.atom [-72, 48, -24] []) (.atom nCA_11 eCA_11)) (.atom nCA_20 eCA_20)))))))

/-- The certificate expression of `T1_41_val`. -/
def cT1_41_val : PExpr :=
  (.add (.mul (.atom [-12] []) (.atom
    nTV1_41 eTV1_41)) (.mul cT1_41_inner (.atom nKA eKA)))
end BautinW2
end VSM
end powerlib.GFM.Line
