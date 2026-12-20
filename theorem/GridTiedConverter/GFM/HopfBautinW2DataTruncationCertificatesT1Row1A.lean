import theorem.GridTiedConverter.GFM.HopfBautinW2DataTruncationCertificatesT1Row0

/-! # The line `w = 2` of the zero-current Hopf boundary, part `TruncationCertificatesT1Row1A`

Part `TruncationCertificatesT1Row1A` of the proof split of
`theorem.GridTiedConverter.GFM.HopfBautinW2Data`. The data are exact rational functions of `s`
(integer numerators over products of powers of `bases`); the certificate modules prove the
identities between them from `Dynamics.PolyCertificate.PExpr` certificate expressions whose value
the kernel evaluates (`PExpr.val_eq_zero`, `decide +kernel`), or by `field_simp` and `ring`.

Source: proof split of `theorem.GridTiedConverter.GFM.HopfBautinW2Data`; the model boundary, the
literature and the complete results are stated in the header of
`theorem.GridTiedConverter.GFM.HopfBautinW2DataManifold`.

Results
* `T1_11_val` — `T1_11 s = TV1_11 s`
* `cT1_12_val` — The certificate expression of `T1_12_val`.
* `T1_12_val` — `T1_12 s = TV1_12 s`
* `cT1_13_val` — The certificate expression of `T1_13_val`.
* `T1_13_val` — `T1_13 s = TV1_13 s`

Scope.
* One proof step of `theorem.GridTiedConverter.GFM.HopfBautinW2Data`; the model boundary is stated
  in `theorem.GridTiedConverter.GFM.HopfBautinW2DataManifold`.
-/

noncomputable section
namespace powerlib.GFM.Line.VSM
namespace BautinW2
open powerlib.Dynamics.PolyCertificate Dynamics.Degenerate.PlanarFocus

@[tmio M, powerlib_domain] theorem T1_11_val {s : ℝ} (hs : 0 < s) :
    T1_11 s = TV1_11 s := by
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cT1_11_val (by decide +kernel)
  simp only [cT1_11_val, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [KA, Sl0_l3_11, T1_11, TV1_11]
  linear_combination (1 / 1 : ℝ) * h

/-- The certificate expression of `T1_12_val`. -/
def cT1_12_val : PExpr := (.add (.add (.add (.add (.add (.mul (.atom [-1] []) (.atom nTV1_12
    eTV1_12)) (.mul (.atom [-729, -162, -1863, -360, -1602, -236, -534, -40, -69, -2, -3] []) (.atom
    nKA eKA))) (.mul (.mul (.atom [9, 0, 10, 0, 1] []) (.atom nCM2_11 eCM2_11)) (.atom nKA eKA)))
    (.mul (.mul (.atom [9, 0, 10, 0, 1] []) (.atom nCM2_02 eCM2_02)) (.atom nKA eKA))) (.mul (.mul
    (.atom [-3, 5, 1, 1] []) (.atom nCA_11 eCA_11)) (.atom nKA eKA))) (.mul (.mul (.atom [3, 5, -1,
    1] []) (.atom nCA_02 eCA_02)) (.atom nKA eKA)))

@[tmio M, powerlib_domain] theorem T1_12_val {s : ℝ} (hs : 0 < s) :
    T1_12 s = TV1_12 s := by
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cT1_12_val (by decide +kernel)
  simp only [cT1_12_val, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [CA_02, CA_11, CM2_02, CM2_11, KA, Sa2_l3_12, Sc2_l0_12, Sl0_l0_l2_12, T1_12, TV1_12]
  linear_combination (1 / 1 : ℝ) * h

/-- The certificate expression of `T1_13_val`. -/
def cT1_13_val : PExpr := (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul
    (.atom [-6] []) (.atom nTV1_13 eTV1_13)) (.mul (.atom [4374, -14580, 13122, -51516, 12798,
    -68580, 3354, -42572, -1118, -12700, -474, -1908, -54, -140, -2, -4] []) (.atom nKA eKA))) (.mul
    (.mul (.atom [54, 0, 60, 0, 6] []) (.atom nCM2_12 eCM2_12)) (.atom nKA eKA))) (.mul (.mul (.atom
    [54, 0, 60, 0, 6] []) (.atom nCM2_03 eCM2_03)) (.atom nKA eKA))) (.mul (.mul (.atom [-243, 0,
    -540, 0, -354, 0, -60, 0, -3] []) (.atom nCM1_11 eCM1_11)) (.atom nKA eKA))) (.mul (.mul (.atom
    [-486, 0, -1080, 0, -708, 0, -120, 0, -6] []) (.atom nCM1_02 eCM1_02)) (.atom nKA eKA))) (.mul
    (.mul (.atom [-18, 30, 6, 6] []) (.atom nCA_12 eCA_12)) (.atom nKA eKA))) (.mul (.mul (.atom
    [-324, -216, -468, -240, -156, -24, -12] []) (.atom nCA_11 eCA_11)) (.atom nKA eKA))) (.mul
    (.mul (.mul (.atom [6] []) (.atom nCA_11 eCA_11)) (.atom nCM2_02 eCM2_02)) (.atom nKA eKA)))
    (.mul (.mul (.atom [18, 30, -6, 6] []) (.atom nCA_03 eCA_03)) (.atom nKA eKA))) (.mul (.mul
    (.atom [-648, 0, -936, 0, -312, 0, -24] []) (.atom nCA_02 eCA_02)) (.atom nKA eKA))) (.mul (.mul
    (.mul (.atom [6] []) (.atom nCA_02 eCA_02)) (.atom nCM2_11 eCM2_11)) (.atom nKA eKA)))

@[tmio M, powerlib_domain] theorem T1_13_val {s : ℝ} (hs : 0 < s) :
    T1_13 s = TV1_13 s := by
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cT1_13_val (by decide +kernel)
  simp only [cT1_13_val, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [CA_02, CA_03, CA_11, CA_12, CM1_02, CM1_11, CM2_02, CM2_03, CM2_11, CM2_12, KA,
    Sa2_c2_13, Sa2_l0_l2_13, Sa3_l3_13, Sb2_l0_l0_13, Sc3_l0_13, Sl0_l0_l0_l3_13, T1_13, TV1_13]
  linear_combination (1 / 6 : ℝ) * h


end BautinW2
end VSM
end powerlib.GFM.Line
