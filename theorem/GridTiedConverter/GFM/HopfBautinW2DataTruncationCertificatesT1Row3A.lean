import theorem.GridTiedConverter.GFM.HopfBautinW2DataTruncationCertificatesT1Row2

/-! # The line `w = 2` of the zero-current Hopf boundary, part `TruncationCertificatesT1Row3A`

Part `TruncationCertificatesT1Row3A` of the proof split of
`theorem.GridTiedConverter.GFM.HopfBautinW2Data`. The data are exact rational functions of `s`
(integer numerators over products of powers of `bases`); the certificate modules prove the
identities between them from `Dynamics.PolyCertificate.PExpr` certificate expressions whose value
the kernel evaluates (`PExpr.val_eq_zero`, `decide +kernel`), or by `field_simp` and `ring`.

Source: proof split of `theorem.GridTiedConverter.GFM.HopfBautinW2Data`; the model boundary, the
literature and the complete results are stated in the header of
`theorem.GridTiedConverter.GFM.HopfBautinW2DataManifold`.

Results
* `T1_30_val` — `T1_30 s = TV1_30 s`
* `cT1_31_val` — The certificate expression of `T1_31_val`.
* `T1_31_val` — `T1_31 s = TV1_31 s`

Scope.
* One proof step of `theorem.GridTiedConverter.GFM.HopfBautinW2Data`; the model boundary is stated
  in `theorem.GridTiedConverter.GFM.HopfBautinW2DataManifold`.
-/

noncomputable section
namespace powerlib.GFM.Line.VSM
namespace BautinW2
open powerlib.Dynamics.PolyCertificate Dynamics.Degenerate.PlanarFocus

@[tmio M, powerlib_domain] theorem T1_30_val {s : ℝ} (hs : 0 < s) :
    T1_30 s = TV1_30 s := by
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cT1_30_val (by decide +kernel)
  simp only [cT1_30_val, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [CA_20, CM2_20, KA, Sa2_l3_30, Sc2_l0_30, Sl0_l0_l2_30, T1_30, TV1_30]
  linear_combination (1 / 1 : ℝ) * h

/-- The certificate expression of `T1_31_val`. -/
def cT1_31_val : PExpr := (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul
    (.atom [-6] []) (.atom nTV1_31 eTV1_31)) (.mul (.atom [-4374, -14580, -13122, -51516, -12798,
    -68580, -3354, -42572, 1118, -12700, 474, -1908, 54, -140, 2, -4] []) (.atom nKA eKA))) (.mul
    (.mul (.atom [54, 0, 60, 0, 6] []) (.atom nCM2_30 eCM2_30)) (.atom nKA eKA))) (.mul (.mul (.atom
    [54, 0, 60, 0, 6] []) (.atom nCM2_21 eCM2_21)) (.atom nKA eKA))) (.mul (.mul (.atom [-486, 0,
    -1080, 0, -708, 0, -120, 0, -6] []) (.atom nCM1_20 eCM1_20)) (.atom nKA eKA))) (.mul (.mul
    (.atom [-243, 0, -540, 0, -354, 0, -60, 0, -3] []) (.atom nCM1_11 eCM1_11)) (.atom nKA eKA)))
    (.mul (.mul (.atom [-18, 30, 6, 6] []) (.atom nCA_30 eCA_30)) (.atom nKA eKA))) (.mul (.mul
    (.atom [18, 30, -6, 6] []) (.atom nCA_21 eCA_21)) (.atom nKA eKA))) (.mul (.mul (.atom [-648, 0,
    -936, 0, -312, 0, -24] []) (.atom nCA_20 eCA_20)) (.atom nKA eKA))) (.mul (.mul (.mul (.atom [6]
    []) (.atom nCA_20 eCA_20)) (.atom nCM2_11 eCM2_11)) (.atom nKA eKA))) (.mul (.mul (.atom [-324,
    216, -468, 240, -156, 24, -12] []) (.atom nCA_11 eCA_11)) (.atom nKA eKA))) (.mul (.mul (.mul
    (.atom [6] []) (.atom nCA_11 eCA_11)) (.atom nCM2_20 eCM2_20)) (.atom nKA eKA)))

@[tmio M, powerlib_domain] theorem T1_31_val {s : ℝ} (hs : 0 < s) :
    T1_31 s = TV1_31 s := by
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cT1_31_val (by decide +kernel)
  simp only [cT1_31_val, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [CA_11, CA_20, CA_21, CA_30, CM1_11, CM1_20, CM2_11, CM2_20, CM2_21, CM2_30, KA,
    Sa2_c2_31, Sa2_l0_l2_31, Sa3_l3_31, Sb2_l0_l0_31, Sc3_l0_31, Sl0_l0_l0_l3_31, T1_31, TV1_31]
  linear_combination (1 / 6 : ℝ) * h
end BautinW2
end VSM
end powerlib.GFM.Line
