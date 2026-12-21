import theorem.GridTiedConverter.GFM.HopfBautinW2DataTruncationCertificatesT1Row1

/-! # The line `w = 2` of the zero-current Hopf boundary, part `TruncationCertificatesT1Row2A`

Part `TruncationCertificatesT1Row2A` of the proof split of
`theorem.GridTiedConverter.GFM.HopfBautinW2Data`. The data are exact rational functions of `s`
(integer numerators over products of powers of `bases`); the certificate modules prove the
identities between them from `Dynamics.PolyCertificate.PExpr` certificate expressions whose value
the kernel evaluates (`PExpr.val_eq_zero`, `decide +kernel`), or by `field_simp` and `ring`.

Source: proof split of `theorem.GridTiedConverter.GFM.HopfBautinW2Data`; the model boundary, the
literature and the complete results are stated in the header of
`theorem.GridTiedConverter.GFM.HopfBautinW2DataManifold`.

Results
* `T1_20_val` — `T1_20 s = TV1_20 s`
* `cT1_21_val` — The certificate expression of `T1_21_val`.
* `T1_21_val` — `T1_21 s = TV1_21 s`
* `cT1_22_val` — The certificate expression of `T1_22_val`.
* `T1_22_val` — `T1_22 s = TV1_22 s`

Scope.
* One proof step of `theorem.GridTiedConverter.GFM.HopfBautinW2Data`; the model boundary is stated
  in `theorem.GridTiedConverter.GFM.HopfBautinW2DataManifold`.
-/

noncomputable section
namespace powerlib.GFM.Line.VSM
namespace BautinW2
open powerlib.Dynamics.PolyCertificate Dynamics.Degenerate.PlanarFocus

@[tmio M, powerlib_domain] theorem T1_20_val {s : ℝ} (hs : 0 < s) :
    T1_20 s = TV1_20 s := by
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cT1_20_val (by decide +kernel)
  simp only [cT1_20_val, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [KA, Sl0_l3_20, T1_20, TV1_20]
  linear_combination (1 / 1 : ℝ) * h

/-- The certificate expression of `T1_21_val`. -/
def cT1_21_val : PExpr := (.add (.add (.add (.add (.add (.mul (.atom [-1] []) (.atom nTV1_21
    eTV1_21)) (.mul (.atom [-729, 162, -1863, 360, -1602, 236, -534, 40, -69, 2, -3] []) (.atom nKA
    eKA))) (.mul (.mul (.atom [9, 0, 10, 0, 1] []) (.atom nCM2_20 eCM2_20)) (.atom nKA eKA))) (.mul
    (.mul (.atom [9, 0, 10, 0, 1] []) (.atom nCM2_11 eCM2_11)) (.atom nKA eKA))) (.mul (.mul (.atom
    [-3, 5, 1, 1] []) (.atom nCA_20 eCA_20)) (.atom nKA eKA))) (.mul (.mul (.atom [3, 5, -1, 1] [])
    (.atom nCA_11 eCA_11)) (.atom nKA eKA)))

@[tmio M, powerlib_domain] theorem T1_21_val {s : ℝ} (hs : 0 < s) :
    T1_21 s = TV1_21 s := by
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cT1_21_val (by decide +kernel)
  simp only [cT1_21_val, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [CA_11, CA_20, CM2_11, CM2_20, KA, Sa2_l3_21, Sc2_l0_21, Sl0_l0_l2_21, T1_21, TV1_21]
  linear_combination (1 / 1 : ℝ) * h

/-- The certificate expression of `T1_22_val`. -/
def cT1_22_val : PExpr := (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add
    (.add (.add (.mul (.atom [-2] []) (.atom nTV1_22 eTV1_22)) (.mul (.atom [0, -7290, 0, -25758, 0,
    -34290, 0, -21286, 0, -6350, 0, -954, 0, -70, 0, -2] []) (.atom nKA eKA))) (.mul (.mul (.atom
    [18, 0, 20, 0, 2] []) (.atom nCM2_21 eCM2_21)) (.atom nKA eKA))) (.mul (.mul (.atom [18, 0, 20,
    0, 2] []) (.atom nCM2_12 eCM2_12)) (.atom nKA eKA))) (.mul (.mul (.atom [-81, 0, -180, 0, -118,
    0, -20, 0, -1] []) (.atom nCM1_20 eCM1_20)) (.atom nKA eKA))) (.mul (.mul (.atom [-162, 0, -360,
    0, -236, 0, -40, 0, -2] []) (.atom nCM1_11 eCM1_11)) (.atom nKA eKA))) (.mul (.mul (.atom [-81,
    0, -180, 0, -118, 0, -20, 0, -1] []) (.atom nCM1_02 eCM1_02)) (.atom nKA eKA))) (.mul (.mul
    (.atom [-6, 10, 2, 2] []) (.atom nCA_21 eCA_21)) (.atom nKA eKA))) (.mul (.mul (.atom [-108,
    -72, -156, -80, -52, -8, -4] []) (.atom nCA_20 eCA_20)) (.atom nKA eKA))) (.mul (.mul (.mul
    (.atom [2] []) (.atom nCA_20 eCA_20)) (.atom nCM2_02 eCM2_02)) (.atom nKA eKA))) (.mul (.mul
    (.atom [6, 10, -2, 2] []) (.atom nCA_12 eCA_12)) (.atom nKA eKA))) (.mul (.mul (.atom [-216, 0,
    -312, 0, -104, 0, -8] []) (.atom nCA_11 eCA_11)) (.atom nKA eKA))) (.mul (.mul (.mul (.atom [2]
    []) (.atom nCA_11 eCA_11)) (.atom nCM2_11 eCM2_11)) (.atom nKA eKA))) (.mul (.mul (.atom [-108,
    72, -156, 80, -52, 8, -4] []) (.atom nCA_02 eCA_02)) (.atom nKA eKA))) (.mul (.mul (.mul (.atom
    [2] []) (.atom nCA_02 eCA_02)) (.atom nCM2_20 eCM2_20)) (.atom nKA eKA)))

@[tmio M, powerlib_domain] theorem T1_22_val {s : ℝ} (hs : 0 < s) :
    T1_22 s = TV1_22 s := by
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cT1_22_val (by decide +kernel)
  simp only [cT1_22_val, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [CA_02, CA_11, CA_12, CA_20, CA_21, CM1_02, CM1_11, CM1_20, CM2_02, CM2_11, CM2_12,
    CM2_20, CM2_21, KA, Sa2_c2_22, Sa2_l0_l2_22, Sa3_l3_22, Sb2_l0_l0_22, Sc3_l0_22,
    Sl0_l0_l0_l3_22, T1_22, TV1_22]
  linear_combination (1 / 2 : ℝ) * h
end BautinW2
end VSM
end powerlib.GFM.Line
