import theorem.GridTiedConverter.GFM.HopfBautinW2DataTruncations

/-! # The line `w = 2` of the zero-current Hopf boundary, part `TruncationCertificatesT1Row1BData`

Part `TruncationCertificatesT1Row1BData` of the proof split of
`theorem.GridTiedConverter.GFM.HopfBautinW2Data`. The data are exact rational functions of `s`
(integer numerators over products of powers of `bases`); the certificate modules prove the
identities between them from `Dynamics.PolyCertificate.PExpr` certificate expressions whose value
the kernel evaluates (`PExpr.val_eq_zero`, `decide +kernel`), or by `field_simp` and `ring`.

Source: proof split of `theorem.GridTiedConverter.GFM.HopfBautinW2Data`; the model boundary, the
literature and the complete results are stated in the header of
`theorem.GridTiedConverter.GFM.HopfBautinW2DataManifold`.

Results
* `cT1_14_inner` — The factored certificate body of `T1_14_val`.
* `cT1_14_val` — The certificate expression of `T1_14_val`.

Scope.
* One proof step of `theorem.GridTiedConverter.GFM.HopfBautinW2Data`; the model boundary is stated
  in `theorem.GridTiedConverter.GFM.HopfBautinW2DataManifold`.
-/

noncomputable section
namespace powerlib.GFM.Line.VSM
namespace BautinW2
open powerlib.Dynamics.PolyCertificate Dynamics.Degenerate.PlanarFocus

/-- The factored certificate body of `T1_14_val`. -/
def cT1_14_inner : PExpr :=
  (.add
    (.add
      (.add
        (.add
          (.atom [98415, 39366, 470205, 174960, 918540, 309096, 943380, 274320, 547890, 127716,
            182630, 30480, 34940, 3816, 3780, 240, 215, 6, 5] [])
          (.mul (.atom [108, 0, 120, 0, 12] []) (.atom nCM2_13 eCM2_13)))
        (.add
          (.mul (.atom [-1458, 0, -4860, 0, -5886, 0, -3080, 0, -654, 0, -60, 0, -2] [])
            (.atom nCM2_11 eCM2_11))
          (.add
            (.mul (.atom [108, 0, 120, 0, 12] []) (.atom nCM2_04 eCM2_04))
            (.mul (.atom [-4374, 0, -14580, 0, -17658, 0, -9240, 0, -1962, 0, -180, 0, -6] [])
              (.atom nCM2_02 eCM2_02)))))
      (.add
        (.add
          (.mul (.atom [-486, 0, -1080, 0, -708, 0, -120, 0, -6] [])
            (.atom nCM1_12 eCM1_12))
          (.add
            (.mul (.atom [-972, 0, -2160, 0, -1416, 0, -240, 0, -12] [])
              (.atom nCM1_03 eCM1_03))
            (.mul (.atom [-36, 60, 12, 12] []) (.atom nCA_13 eCA_13))))
        (.add
          (.mul (.atom [-648, -432, -936, -480, -312, -48, -24] []) (.atom nCA_12 eCA_12))
          (.add
            (.mul (.mul (.atom [12] []) (.atom nCA_12 eCA_12)) (.atom nCM2_02 eCM2_02))
            (.mul (.atom [1458, -2430, 2754, -5886, 1044, -4620, -348, -1308, -102, -150, -6, -6] [])
              (.atom nCA_11 eCA_11))))))
    (.add
      (.add
        (.add
          (.mul (.mul (.atom [12] []) (.atom nCA_11 eCA_11)) (.atom nCM2_03 eCM2_03))
          (.mul
            (.mul (.atom [-108, 0, -120, 0, -12] []) (.atom nCA_11 eCA_11))
            (.atom nCM1_02 eCM1_02)))
        (.add
          (.mul (.atom [36, 60, -12, 12] []) (.atom nCA_04 eCA_04))
          (.add
            (.mul (.atom [-1296, 0, -1872, 0, -624, 0, -48] []) (.atom nCA_03 eCA_03))
            (.mul (.mul (.atom [12] []) (.atom nCA_03 eCA_03)) (.atom nCM2_11 eCM2_11)))))
      (.add
        (.add
          (.mul (.atom [1458, -7290, 2754, -17658, 1044, -13860, -348, -3924, -102, -450, -6, -18] [])
            (.atom nCA_02 eCA_02))
          (.add
            (.mul (.mul (.atom [12] []) (.atom nCA_02 eCA_02)) (.atom nCM2_12 eCM2_12))
            (.mul
              (.mul (.atom [-108, 0, -120, 0, -12] []) (.atom nCA_02 eCA_02))
              (.atom nCM1_11 eCM1_11))))
        (.add
          (.mul
            (.mul (.atom [-108, 0, -120, 0, -12] []) (.atom nCA_02 eCA_02))
            (.atom nCM1_02 eCM1_02))
          (.add
            (.mul
              (.mul (.atom [-72, -48, -24] []) (.atom nCA_02 eCA_02))
              (.atom nCA_11 eCA_11))
            (.mul (.atom [-36, 24, -12] []) (.pow (.atom nCA_02 eCA_02) 2)))))))

/-- The certificate expression of `T1_14_val`. -/
def cT1_14_val : PExpr :=
  (.add (.mul (.atom [-12] []) (.atom nTV1_14 eTV1_14)) (.mul cT1_14_inner (.atom nKA eKA)))

end BautinW2
end VSM
end powerlib.GFM.Line
