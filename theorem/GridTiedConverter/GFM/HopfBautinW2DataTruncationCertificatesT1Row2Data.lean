import theorem.GridTiedConverter.GFM.HopfBautinW2DataTruncations

/-! # The line `w = 2` of the zero-current Hopf boundary, part `TruncationCertificatesT1Row2Data`

Part `TruncationCertificatesT1Row2Data` of the proof split of
`theorem.GridTiedConverter.GFM.HopfBautinW2Data`. The data are exact rational functions of `s`
(integer numerators over products of powers of `bases`); the certificate modules prove the
identities between them from `Dynamics.PolyCertificate.PExpr` certificate expressions whose value
the kernel evaluates (`PExpr.val_eq_zero`, `decide +kernel`), or by `field_simp` and `ring`.

Source: proof split of `theorem.GridTiedConverter.GFM.HopfBautinW2Data`; the model boundary, the
literature and the complete results are stated in the header of
`theorem.GridTiedConverter.GFM.HopfBautinW2DataManifold`.

Results
* `cT1_23_inner` — The factored certificate body of `T1_23_val`.
* `cT1_23_val` — The certificate expression of `T1_23_val`.

Scope.
* One proof step of `theorem.GridTiedConverter.GFM.HopfBautinW2Data`; the model boundary is stated
  in `theorem.GridTiedConverter.GFM.HopfBautinW2DataManifold`.
-/

noncomputable section
namespace powerlib.GFM.Line.VSM
namespace BautinW2
open powerlib.Dynamics.PolyCertificate Dynamics.Degenerate.PlanarFocus

/-- The factored certificate body of `T1_23_val`. -/
def cT1_23_inner : PExpr :=
  (.add (.add (.add (.add (.atom [98415, 13122,
    470205, 58320, 918540, 103032, 943380, 91440, 547890, 42572, 182630, 10160, 34940, 1272, 3780,
    80, 215, 2, 5] []) (.add (.mul (.atom [54, 0, 60, 0, 6] []) (.atom nCM2_22
    eCM2_22)) (.mul (.atom [-729, 0, -2430, 0, -2943, 0, -1540, 0, -327, 0,
    -30, 0, -1] []) (.atom nCM2_20 eCM2_20)))) (.add (.add (.mul (.atom [54, 0, 60, 0, 6]
    []) (.atom nCM2_13 eCM2_13)) (.mul (.atom [-2187, 0, -7290, 0, -8829, 0,
    -4620, 0, -981, 0, -90, 0, -3] []) (.atom nCM2_11 eCM2_11))) (.add (.mul (.atom
    [-2187, 0, -7290, 0, -8829, 0, -4620, 0, -981, 0, -90, 0, -3] []) (.atom nCM2_02 eCM2_02)) (.mul (.atom [-243, 0, -540, 0, -354, 0, -60, 0, -3] []) (.atom nCM1_21
    eCM1_21))))) (.add (.add (.add (.mul (.atom [-486, 0, -1080, 0, -708, 0, -120, 0, -6] [])
    (.atom nCM1_12 eCM1_12)) (.mul (.atom [-243, 0, -540, 0, -354, 0, -60,
    0, -3] []) (.atom nCM1_03 eCM1_03))) (.add (.mul (.atom [-18, 30, 6, 6] [])
    (.atom nCA_22 eCA_22)) (.mul (.atom [-324, -216, -468, -240, -156, -24,
    -12] []) (.atom nCA_21 eCA_21)))) (.add (.add (.mul (.mul (.atom [6] []) (.atom nCA_21
    eCA_21)) (.atom nCM2_02 eCM2_02)) (.mul (.atom [729, -1215, 1377, -2943,
    522, -2310, -174, -654, -51, -75, -3, -3] []) (.atom nCA_20 eCA_20))) (.add (.mul (.mul (.atom [6] []) (.atom nCA_20 eCA_20)) (.atom nCM2_03 eCM2_03)) (.mul (.mul (.atom [-54, 0, -60, 0, -6] []) (.atom nCA_20 eCA_20)) (.atom nCM1_02
    eCM1_02)))))) (.add (.add (.add (.add (.mul (.atom [18, 30, -6, 6] []) (.atom nCA_13 eCA_13)) (.mul (.atom [-648, 0, -936, 0, -312, 0, -24] []) (.atom nCA_12 eCA_12))) (.add (.mul (.mul (.atom [6] []) (.atom nCA_12 eCA_12)) (.atom nCM2_11 eCM2_11)) (.mul (.atom [729, -3645, 1377, -8829, 522, -6930, -174, -1962, -51,
    -225, -3, -9] []) (.atom nCA_11 eCA_11)))) (.add (.add (.mul (.mul (.atom [6] [])
    (.atom nCA_11 eCA_11)) (.atom nCM2_12 eCM2_12)) (.mul (.mul (.atom [-54,
    0, -60, 0, -6] []) (.atom nCA_11 eCA_11)) (.atom nCM1_11 eCM1_11))) (.add (.mul
    (.mul (.atom [-54, 0, -60, 0, -6] []) (.atom nCA_11 eCA_11)) (.atom nCM1_02 eCM1_02)) (.mul (.atom [-18, -12, -6] []) (.pow (.atom nCA_11 eCA_11) 2))))) (.add (.add (.add (.mul (.atom [-324, 216, -468, 240, -156, 24, -12] []) (.atom nCA_03 eCA_03)) (.mul (.mul (.atom [6] []) (.atom nCA_03 eCA_03)) (.atom nCM2_20 eCM2_20))) (.add (.mul (.atom [-729, -3645, -1377, -8829, -522, -6930, 174, -1962, 51, -225, 3,
    -9] []) (.atom nCA_02 eCA_02)) (.mul (.mul (.atom [6] []) (.atom nCA_02
    eCA_02)) (.atom nCM2_21 eCM2_21)))) (.add (.add (.mul (.mul (.atom [-54, 0, -60, 0,
    -6] []) (.atom nCA_02 eCA_02)) (.atom nCM1_20 eCM1_20)) (.mul (.mul
    (.atom [-54, 0, -60, 0, -6] []) (.atom nCA_02 eCA_02)) (.atom nCM1_11 eCM1_11))) (.add (.mul (.mul (.atom [-36, -24, -12] []) (.atom nCA_02 eCA_02)) (.atom nCA_20
    eCA_20)) (.mul (.mul (.atom [-36, 24, -12] []) (.atom nCA_02 eCA_02))
    (.atom nCA_11 eCA_11)))))))

/-- The certificate expression of `T1_23_val`. -/
def cT1_23_val : PExpr :=
  (.add (.mul (.atom [-6] []) (.atom nTV1_23 eTV1_23)) (.mul cT1_23_inner (.atom nKA eKA)))
end BautinW2
end VSM
end powerlib.GFM.Line
