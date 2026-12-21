import theorem.GridTiedConverter.GFM.HopfBautinW3DataTruncations

/-! # The line `w = 3` of the zero-current Hopf boundary, part `TruncationCertificatesT1Row4Data`

Part `TruncationCertificatesT1Row4Data` of the proof split of
`theorem.GridTiedConverter.GFM.HopfBautinW3Data`. The data are exact rational functions of `s`
(integer numerators over products of powers of `bases`); the certificate modules prove the
identities between them from `Dynamics.PolyCertificate.PExpr` certificate expressions whose value
the kernel evaluates (`PExpr.val_eq_zero`, `decide +kernel`), or by `field_simp` and `ring`.

Source: proof split of `theorem.GridTiedConverter.GFM.HopfBautinW3Data`; the model boundary, the
literature and the complete results are stated in the header of
`theorem.GridTiedConverter.GFM.HopfBautinW3DataManifold`.

Results
* `cT1_41_inner` — The factored certificate body of `T1_41_val`.
* `cT1_41_val` — The certificate expression of `T1_41_val`.

Scope.
* One proof step of `theorem.GridTiedConverter.GFM.HopfBautinW3Data`; the model boundary is stated
  in `theorem.GridTiedConverter.GFM.HopfBautinW3DataManifold`.
-/

noncomputable section
namespace powerlib.GFM.Line.VSM
namespace BautinW3
open powerlib.Dynamics.PolyCertificate Dynamics.Degenerate.PlanarFocus

/-- The factored certificate body of `T1_41_val`. -/
def cT1_41_inner : PExpr :=
  (.add (.add (.add (.add (.atom [2013265920, -301989888, 2768240640, -377487360, 1620049920, -195821568, 526909440,
    -54558720, 104478720, -8851968, 13059840, -852480, 1029120, -47808, 49440, -1440, 1320, -18, 15] []) (.mul
    (.atom [1536, 0, 480, 0, 24] []) (.atom nCM2_40 eCM2_40))) (.add (.mul (.atom [1536, 0, 480, 0, 24] []) (.atom
    nCM2_31 eCM2_31)) (.add (.mul (.atom [-3145728, 0, -2949120, 0, -1069056, 0, -188160, 0, -16704, 0, -720, 0,
    -12] []) (.atom nCM2_20 eCM2_20)) (.mul (.atom [-1048576, 0, -983040, 0, -356352, 0, -62720, 0, -5568, 0, -240,
    0, -4] []) (.atom nCM2_11 eCM2_11))))) (.add (.add (.mul (.atom [-98304, 0, -61440, 0, -12672, 0, -960, 0, -24]
    []) (.atom nCM1_30 eCM1_30)) (.add (.mul (.atom [-49152, 0, -30720, 0, -6336, 0, -480, 0, -12] []) (.atom
    nCM1_21 eCM1_21)) (.mul (.atom [-192, 240, 24, 24] []) (.atom nCA_40 eCA_40)))) (.add (.mul (.atom [192, 240,
    -24, 24] []) (.atom nCA_31 eCA_31)) (.add (.mul (.atom [-73728, 0, -32256, 0, -4032, 0, -144] []) (.atom nCA_30
    eCA_30)) (.mul (.mul (.atom [24] []) (.atom nCA_30 eCA_30)) (.atom nCM2_11 eCM2_11)))))) (.add (.add (.add (.mul
    (.atom [-36864, 9216, -16128, 2880, -2016, 144, -72] []) (.atom nCA_21 eCA_21)) (.mul (.mul (.atom [24] [])
    (.atom nCA_21 eCA_21)) (.atom nCM2_20 eCM2_20))) (.add (.mul (.atom [-393216, -1474560, -196608, -1069056,
    -19968, -282240, 2496, -33408, 384, -1800, 12, -36] []) (.atom nCA_20 eCA_20)) (.add (.mul (.mul (.atom [24] [])
    (.atom nCA_20 eCA_20)) (.atom nCM2_21 eCM2_21)) (.mul (.mul (.atom [-1536, 0, -480, 0, -24] []) (.atom nCA_20
    eCA_20)) (.atom nCM1_20 eCM1_20))))) (.add (.add (.mul (.mul (.atom [-1536, 0, -480, 0, -24] []) (.atom nCA_20
    eCA_20)) (.atom nCM1_11 eCM1_11)) (.add (.mul (.atom [-288, -72, -36] []) (.pow (.atom nCA_20 eCA_20) 2)) (.mul
    (.atom [-393216, -491520, -196608, -356352, -19968, -94080, 2496, -11136, 384, -600, 12, -12] []) (.atom nCA_11
    eCA_11)))) (.add (.mul (.mul (.atom [24] []) (.atom nCA_11 eCA_11)) (.atom nCM2_30 eCM2_30)) (.add (.mul (.mul
    (.atom [-1536, 0, -480, 0, -24] []) (.atom nCA_11 eCA_11)) (.atom nCM1_20 eCM1_20)) (.mul (.mul (.atom [-576,
    144, -72] []) (.atom nCA_11 eCA_11)) (.atom nCA_20 eCA_20)))))))

/-- The certificate expression of `T1_41_val`. -/
def cT1_41_val : PExpr :=
  (.add (.mul (.atom [-24] []) (.atom nTV1_41 eTV1_41)) (.mul cT1_41_inner (.atom nKA eKA)))

end BautinW3
end VSM
end powerlib.GFM.Line
