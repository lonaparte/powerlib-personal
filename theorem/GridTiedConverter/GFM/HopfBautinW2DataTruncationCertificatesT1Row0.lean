import theorem.GridTiedConverter.GFM.HopfBautinW2DataChartCertificates

/-! # The line `w = 2` of the zero-current Hopf boundary, part `TruncationCertificatesT1Row0`

Part `TruncationCertificatesT1Row0` of the proof split of
`theorem.GridTiedConverter.GFM.HopfBautinW2Data`. The data are exact rational functions of `s`
(integer numerators over products of powers of `bases`); the certificate modules prove the
identities between them from `Dynamics.PolyCertificate.PExpr` certificate expressions whose value
the kernel evaluates (`PExpr.val_eq_zero`, `decide +kernel`), or by `field_simp` and `ring`.

Source: proof split of `theorem.GridTiedConverter.GFM.HopfBautinW2Data`; the model boundary, the
literature and the complete results are stated in the header of
`theorem.GridTiedConverter.GFM.HopfBautinW2DataManifold`.

Results
* `T1_02_val` — `T1_02 s = TV1_02 s`
* `cT1_03_val` — The certificate expression of `T1_03_val`.
* `T1_03_val` — `T1_03 s = TV1_03 s`
* `cT1_04_val` — The certificate expression of `T1_04_val`.
* `T1_04_val` — `T1_04 s = TV1_04 s`
* `cT1_05_val` — The certificate expression of `T1_05_val`.
* `T1_05_val` — `T1_05 s = TV1_05 s`
* `cT1_11_val` — The certificate expression of `T1_11_val`.

Scope.
* One proof step of `theorem.GridTiedConverter.GFM.HopfBautinW2Data`; the model boundary is stated
  in `theorem.GridTiedConverter.GFM.HopfBautinW2DataManifold`.
-/

noncomputable section
namespace powerlib.GFM.Line.VSM
namespace BautinW2
open powerlib.Dynamics.PolyCertificate Dynamics.Degenerate.PlanarFocus

@[tmio M, powerlib_domain] theorem T1_02_val {s : ℝ} (hs : 0 < s) :
    T1_02 s = TV1_02 s := by
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cT1_02_val (by decide +kernel)
  simp only [cT1_02_val, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [KA, Sl0_l3_02, T1_02, TV1_02]
  linear_combination (1 / 1 : ℝ) * h

/-- The certificate expression of `T1_03_val`. -/
def cT1_03_val : PExpr := (.add (.add (.add (.mul (.atom [-1] []) (.atom nTV1_03 eTV1_03)) (.mul
    (.atom [-243, -162, -621, -360, -534, -236, -178, -40, -23, -2, -1] []) (.atom nKA eKA))) (.mul
    (.mul (.atom [9, 0, 10, 0, 1] []) (.atom nCM2_02 eCM2_02)) (.atom nKA eKA))) (.mul (.mul (.atom
    [-3, 5, 1, 1] []) (.atom nCA_02 eCA_02)) (.atom nKA eKA)))

@[tmio M, powerlib_domain] theorem T1_03_val {s : ℝ} (hs : 0 < s) :
    T1_03 s = TV1_03 s := by
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cT1_03_val (by decide +kernel)
  simp only [cT1_03_val, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [CA_02, CM2_02, KA, Sa2_l3_03, Sc2_l0_03, Sl0_l0_l2_03, T1_03, TV1_03]
  linear_combination (1 / 1 : ℝ) * h

/-- The certificate expression of `T1_04_val`. -/
def cT1_04_val : PExpr := (.add (.add (.add (.add (.add (.add (.mul (.atom [-6] []) (.atom nTV1_04
    eTV1_04)) (.mul (.atom [2187, -3645, 6561, -12879, 6399, -17145, 1677, -10643, -559, -3175,
    -237, -477, -27, -35, -1, -1] []) (.atom nKA eKA))) (.mul (.mul (.atom [54, 0, 60, 0, 6] [])
    (.atom nCM2_03 eCM2_03)) (.atom nKA eKA))) (.mul (.mul (.atom [-243, 0, -540, 0, -354, 0, -60,
    0, -3] []) (.atom nCM1_02 eCM1_02)) (.atom nKA eKA))) (.mul (.mul (.atom [-18, 30, 6, 6] [])
    (.atom nCA_03 eCA_03)) (.atom nKA eKA))) (.mul (.mul (.atom [-324, -216, -468, -240, -156, -24,
    -12] []) (.atom nCA_02 eCA_02)) (.atom nKA eKA))) (.mul (.mul (.mul (.atom [6] []) (.atom nCA_02
    eCA_02)) (.atom nCM2_02 eCM2_02)) (.atom nKA eKA)))

@[tmio M, powerlib_domain] theorem T1_04_val {s : ℝ} (hs : 0 < s) :
    T1_04 s = TV1_04 s := by
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cT1_04_val (by decide +kernel)
  simp only [cT1_04_val, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [CA_02, CA_03, CM1_02, CM2_02, CM2_03, KA, Sa2_c2_04, Sa2_l0_l2_04, Sa3_l3_04,
    Sb2_l0_l0_04, Sc3_l0_04, Sl0_l0_l0_l3_04, T1_04, TV1_04]
  linear_combination (1 / 6 : ℝ) * h

/-- The certificate expression of `T1_05_val`. -/
def cT1_05_val : PExpr := (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul
    (.atom [-12] []) (.atom nTV1_05 eTV1_05)) (.mul (.atom [19683, 13122, 94041, 58320, 183708,
    103032, 188676, 91440, 109578, 42572, 36526, 10160, 6988, 1272, 756, 80, 43, 2, 1] []) (.atom
    nKA eKA))) (.mul (.mul (.atom [108, 0, 120, 0, 12] []) (.atom nCM2_04 eCM2_04)) (.atom nKA
    eKA))) (.mul (.mul (.atom [-1458, 0, -4860, 0, -5886, 0, -3080, 0, -654, 0, -60, 0, -2] [])
    (.atom nCM2_02 eCM2_02)) (.atom nKA eKA))) (.mul (.mul (.atom [-486, 0, -1080, 0, -708, 0, -120,
    0, -6] []) (.atom nCM1_03 eCM1_03)) (.atom nKA eKA))) (.mul (.mul (.atom [-36, 60, 12, 12] [])
    (.atom nCA_04 eCA_04)) (.atom nKA eKA))) (.mul (.mul (.atom [-648, -432, -936, -480, -312, -48,
    -24] []) (.atom nCA_03 eCA_03)) (.atom nKA eKA))) (.mul (.mul (.mul (.atom [12] []) (.atom
    nCA_03 eCA_03)) (.atom nCM2_02 eCM2_02)) (.atom nKA eKA))) (.mul (.mul (.atom [1458, -2430,
    2754, -5886, 1044, -4620, -348, -1308, -102, -150, -6, -6] []) (.atom nCA_02 eCA_02)) (.atom nKA
    eKA))) (.mul (.mul (.mul (.atom [12] []) (.atom nCA_02 eCA_02)) (.atom nCM2_03 eCM2_03)) (.atom
    nKA eKA))) (.mul (.mul (.mul (.atom [-108, 0, -120, 0, -12] []) (.atom nCA_02 eCA_02)) (.atom
    nCM1_02 eCM1_02)) (.atom nKA eKA))) (.mul (.mul (.atom [-36, -24, -12] []) (.pow (.atom nCA_02
    eCA_02) 2)) (.atom nKA eKA)))

@[tmio M, powerlib_domain] theorem T1_05_val {s : ℝ} (hs : 0 < s) :
    T1_05 s = TV1_05 s := by
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cT1_05_val (by decide +kernel)
  simp only [cT1_05_val, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [CA_02, CA_03, CA_04, CM1_02, CM1_03, CM2_02, CM2_03, CM2_04, KA, Sa2_a2_l2_05,
    Sa2_b2_l0_05, Sa2_c3_05, Sa2_l0_l0_l3_05, Sa3_c2_05, Sa3_l0_l2_05, Sa4_l3_05, Sb3_l0_l0_05,
    Sc2_l0_l0_l0_05, Sc4_l0_05, Sl0_l0_l0_l0_l2_05, T1_05, TV1_05]
  linear_combination (1 / 12 : ℝ) * h

/-- The certificate expression of `T1_11_val`. -/
def cT1_11_val : PExpr := (.add (.mul (.atom [-1] []) (.atom nTV1_11 eTV1_11)) (.mul (.atom [0, 90,
    0, 118, 0, 30, 0, 2] []) (.atom nKA eKA)))


end BautinW2
end VSM
end powerlib.GFM.Line
