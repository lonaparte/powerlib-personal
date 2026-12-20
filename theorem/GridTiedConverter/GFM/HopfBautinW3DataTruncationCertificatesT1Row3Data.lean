import theorem.GridTiedConverter.GFM.HopfBautinW3DataTruncations

/-! # The line `w = 3` of the zero-current Hopf boundary, part `TruncationCertificatesT1Row3Data`

Part `TruncationCertificatesT1Row3Data` of the proof split of
`theorem.GridTiedConverter.GFM.HopfBautinW3Data`. The data are exact rational functions of `s`
(integer numerators over products of powers of `bases`); the certificate modules prove the
identities between them from `Dynamics.PolyCertificate.PExpr` certificate expressions whose value
the kernel evaluates (`PExpr.val_eq_zero`, `decide +kernel`), or by `field_simp` and `ring`.

Source: proof split of `theorem.GridTiedConverter.GFM.HopfBautinW3Data`; the model boundary, the
literature and the complete results are stated in the header of
`theorem.GridTiedConverter.GFM.HopfBautinW3DataManifold`.

Results
* `cT1_32_inner` — The factored certificate body of `T1_32_val`.
* `cT1_32_val` — The certificate expression of `T1_32_val`.

Scope.
* One proof step of `theorem.GridTiedConverter.GFM.HopfBautinW3Data`; the model boundary is stated
  in `theorem.GridTiedConverter.GFM.HopfBautinW3DataManifold`.
-/

noncomputable section
namespace powerlib.GFM.Line.VSM
namespace BautinW3
open powerlib.Dynamics.PolyCertificate Dynamics.Degenerate.PlanarFocus

/-- The factored certificate body of `T1_32_val`. -/
def cT1_32_inner : PExpr :=
  (.add (.add (.add (.add (.atom [2013265920, -100663296, 2768240640, -125829120, 1620049920, -65273856, 526909440,
    -18186240, 104478720, -2950656, 13059840, -284160, 1029120, -15936, 49440, -480, 1320, -6, 15] []) (.add (.mul
    (.atom [768, 0, 240, 0, 12] []) (.atom nCM2_31 eCM2_31)) (.mul (.atom [768, 0, 240, 0, 12] []) (.atom nCM2_22
    eCM2_22)))) (.add (.add (.mul (.atom [-1572864, 0, -1474560, 0, -534528, 0, -94080, 0, -8352, 0, -360, 0, -6]
    []) (.atom nCM2_20 eCM2_20)) (.mul (.atom [-1572864, 0, -1474560, 0, -534528, 0, -94080, 0, -8352, 0, -360, 0,
    -6] []) (.atom nCM2_11 eCM2_11))) (.add (.mul (.atom [-524288, 0, -491520, 0, -178176, 0, -31360, 0, -2784, 0,
    -120, 0, -2] []) (.atom nCM2_02 eCM2_02)) (.mul (.atom [-24576, 0, -15360, 0, -3168, 0, -240, 0, -6] []) (.atom
    nCM1_30 eCM1_30))))) (.add (.add (.add (.mul (.atom [-49152, 0, -30720, 0, -6336, 0, -480, 0, -12] []) (.atom
    nCM1_21 eCM1_21)) (.mul (.atom [-24576, 0, -15360, 0, -3168, 0, -240, 0, -6] []) (.atom nCM1_12 eCM1_12))) (.add
    (.mul (.atom [-96, 120, 12, 12] []) (.atom nCA_31 eCA_31)) (.mul (.atom [-18432, -4608, -8064, -1440, -1008,
    -72, -36] []) (.atom nCA_30 eCA_30)))) (.add (.add (.mul (.mul (.atom [12] []) (.atom nCA_30 eCA_30)) (.atom
    nCM2_02 eCM2_02)) (.mul (.atom [96, 120, -12, 12] []) (.atom nCA_22 eCA_22))) (.add (.mul (.atom [-36864, 0,
    -16128, 0, -2016, 0, -72] []) (.atom nCA_21 eCA_21)) (.mul (.mul (.atom [12] []) (.atom nCA_21 eCA_21)) (.atom
    nCM2_11 eCM2_11)))))) (.add (.add (.add (.add (.mul (.atom [196608, -737280, 98304, -534528, 9984, -141120,
    -1248, -16704, -192, -900, -6, -18] []) (.atom nCA_20 eCA_20)) (.mul (.mul (.atom [12] []) (.atom nCA_20
    eCA_20)) (.atom nCM2_12 eCM2_12))) (.add (.mul (.mul (.atom [-768, 0, -240, 0, -12] []) (.atom nCA_20 eCA_20))
    (.atom nCM1_11 eCM1_11)) (.mul (.mul (.atom [-768, 0, -240, 0, -12] []) (.atom nCA_20 eCA_20)) (.atom nCM1_02
    eCM1_02)))) (.add (.add (.mul (.atom [-18432, 4608, -8064, 1440, -1008, 72, -36] []) (.atom nCA_12 eCA_12))
    (.mul (.mul (.atom [12] []) (.atom nCA_12 eCA_12)) (.atom nCM2_20 eCM2_20))) (.add (.mul (.atom [-196608,
    -737280, -98304, -534528, -9984, -141120, 1248, -16704, 192, -900, 6, -18] []) (.atom nCA_11 eCA_11)) (.mul
    (.mul (.atom [12] []) (.atom nCA_11 eCA_11)) (.atom nCM2_21 eCM2_21))))) (.add (.add (.add (.mul (.mul (.atom
    [-768, 0, -240, 0, -12] []) (.atom nCA_11 eCA_11)) (.atom nCM1_20 eCM1_20)) (.mul (.mul (.atom [-768, 0, -240,
    0, -12] []) (.atom nCA_11 eCA_11)) (.atom nCM1_11 eCM1_11))) (.add (.mul (.mul (.atom [-288, -72, -36] [])
    (.atom nCA_11 eCA_11)) (.atom nCA_20 eCA_20)) (.mul (.atom [-144, 36, -18] []) (.pow (.atom nCA_11 eCA_11) 2))))
    (.add (.add (.mul (.atom [-196608, -245760, -98304, -178176, -9984, -47040, 1248, -5568, 192, -300, 6, -6] [])
    (.atom nCA_02 eCA_02)) (.mul (.mul (.atom [12] []) (.atom nCA_02 eCA_02)) (.atom nCM2_30 eCM2_30))) (.add (.mul
    (.mul (.atom [-768, 0, -240, 0, -12] []) (.atom nCA_02 eCA_02)) (.atom nCM1_20 eCM1_20)) (.mul (.mul (.atom
    [-288, 72, -36] []) (.atom nCA_02 eCA_02)) (.atom nCA_20 eCA_20)))))))

/-- The certificate expression of `T1_32_val`. -/
def cT1_32_val : PExpr :=
  (.add (.mul (.atom [-12] []) (.atom nTV1_32 eTV1_32)) (.mul cT1_32_inner (.atom nKA eKA)))

end BautinW3
end VSM
end powerlib.GFM.Line
