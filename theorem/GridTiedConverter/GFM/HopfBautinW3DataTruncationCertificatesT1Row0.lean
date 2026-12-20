import theorem.GridTiedConverter.GFM.HopfBautinW3DataChartCertificates

/-! # The line `w = 3` of the zero-current Hopf boundary, part `TruncationCertificatesT1Row0`

Part `TruncationCertificatesT1Row0` of the proof split of
`theorem.GridTiedConverter.GFM.HopfBautinW3Data`. The data are exact rational functions of `s`
(integer numerators over products of powers of `bases`); the certificate modules prove the
identities between them from `Dynamics.PolyCertificate.PExpr` certificate expressions whose value
the kernel evaluates (`PExpr.val_eq_zero`, `decide +kernel`), or by `field_simp` and `ring`.

Source: proof split of `theorem.GridTiedConverter.GFM.HopfBautinW3Data`; the model boundary, the
literature and the complete results are stated in the header of
`theorem.GridTiedConverter.GFM.HopfBautinW3DataManifold`.

Results
* `cT1_02_val` — The certificate expression of `T1_02_val`.
* `T1_02_val` — `T1_02 s = TV1_02 s`
* `cT1_03_val` — The certificate expression of `T1_03_val`.
* `T1_03_val` — `T1_03 s = TV1_03 s`
* `cT1_04_val` — The certificate expression of `T1_04_val`.
* `T1_04_val` — `T1_04 s = TV1_04 s`
* `cT1_05_val` — The certificate expression of `T1_05_val`.
* `T1_05_val` — `T1_05 s = TV1_05 s`

Scope.
* One proof step of `theorem.GridTiedConverter.GFM.HopfBautinW3Data`; the model boundary is stated
  in `theorem.GridTiedConverter.GFM.HopfBautinW3DataManifold`.
-/

noncomputable section
namespace powerlib.GFM.Line.VSM
namespace BautinW3
open powerlib.Dynamics.PolyCertificate Dynamics.Degenerate.PlanarFocus

/-- The certificate expression of `T1_02_val`. -/
def cT1_02_val : PExpr := (.add (.mul (.atom [-1] []) (.atom nTV1_02 eTV1_02)) (.mul (.atom [-512,
    640, -96, 264, 12, 30, 1, 1] []) (.atom nKA eKA)))

@[tmio M, powerlib_domain] theorem T1_02_val {s : ℝ} (hs : 0 < s) :
    T1_02 s = TV1_02 s := by
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cT1_02_val (by decide +kernel)
  simp only [cT1_02_val, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [KA, Sl0_l3_02, T1_02, TV1_02]
  linear_combination (1 / 1 : ℝ) * h

/-- The certificate expression of `T1_03_val`. -/
def cT1_03_val : PExpr := (.add (.add (.add (.mul (.atom [-2] []) (.atom nTV1_03 eTV1_03)) (.mul
    (.atom [-98304, -24576, -73728, -15360, -20352, -3168, -2544, -240, -144, -6, -3] []) (.atom nKA
    eKA))) (.mul (.mul (.atom [128, 0, 40, 0, 2] []) (.atom nCM2_02 eCM2_02)) (.atom nKA eKA)))
    (.mul (.mul (.atom [-16, 20, 2, 2] []) (.atom nCA_02 eCA_02)) (.atom nKA eKA)))

@[tmio M, powerlib_domain] theorem T1_03_val {s : ℝ} (hs : 0 < s) :
    T1_03 s = TV1_03 s := by
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cT1_03_val (by decide +kernel)
  simp only [cT1_03_val, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [CA_02, CM2_02, KA, Sa2_l3_03, Sc2_l0_03, Sl0_l0_l2_03, T1_03, TV1_03]
  linear_combination (1 / 2 : ℝ) * h

/-- The certificate expression of `T1_04_val`. -/
def cT1_04_val : PExpr := (.add (.add (.add (.add (.add (.add (.mul (.atom [-6] []) (.atom nTV1_04
    eTV1_04)) (.mul (.atom [2097152, -2621440, 1703936, -2719744, 466944, -1136640, 36352, -245888,
    -4544, -29600, -912, -1992, -52, -70, -1, -1] []) (.atom nKA eKA))) (.mul (.mul (.atom [384, 0,
    120, 0, 6] []) (.atom nCM2_03 eCM2_03)) (.atom nKA eKA))) (.mul (.mul (.atom [-12288, 0, -7680,
    0, -1584, 0, -120, 0, -3] []) (.atom nCM1_02 eCM1_02)) (.atom nKA eKA))) (.mul (.mul (.atom
    [-48, 60, 6, 6] []) (.atom nCA_03 eCA_03)) (.atom nKA eKA))) (.mul (.mul (.atom [-9216, -2304,
    -4032, -720, -504, -36, -18] []) (.atom nCA_02 eCA_02)) (.atom nKA eKA))) (.mul (.mul (.mul
    (.atom [6] []) (.atom nCA_02 eCA_02)) (.atom nCM2_02 eCM2_02)) (.atom nKA eKA)))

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
    (.atom [-24] []) (.atom nTV1_05 eTV1_05)) (.mul (.atom [402653184, 100663296, 553648128,
    125829120, 324009984, 65273856, 105381888, 18186240, 20895744, 2950656, 2611968, 284160, 205824,
    15936, 9888, 480, 264, 6, 3] []) (.atom nKA eKA))) (.mul (.mul (.atom [1536, 0, 480, 0, 24] [])
    (.atom nCM2_04 eCM2_04)) (.atom nKA eKA))) (.mul (.mul (.atom [-1048576, 0, -983040, 0, -356352,
    0, -62720, 0, -5568, 0, -240, 0, -4] []) (.atom nCM2_02 eCM2_02)) (.atom nKA eKA))) (.mul (.mul
    (.atom [-49152, 0, -30720, 0, -6336, 0, -480, 0, -12] []) (.atom nCM1_03 eCM1_03)) (.atom nKA
    eKA))) (.mul (.mul (.atom [-192, 240, 24, 24] []) (.atom nCA_04 eCA_04)) (.atom nKA eKA))) (.mul
    (.mul (.atom [-36864, -9216, -16128, -2880, -2016, -144, -72] []) (.atom nCA_03 eCA_03)) (.atom
    nKA eKA))) (.mul (.mul (.mul (.atom [24] []) (.atom nCA_03 eCA_03)) (.atom nCM2_02 eCM2_02))
    (.atom nKA eKA))) (.mul (.mul (.atom [393216, -491520, 196608, -356352, 19968, -94080, -2496,
    -11136, -384, -600, -12, -12] []) (.atom nCA_02 eCA_02)) (.atom nKA eKA))) (.mul (.mul (.mul
    (.atom [24] []) (.atom nCA_02 eCA_02)) (.atom nCM2_03 eCM2_03)) (.atom nKA eKA))) (.mul (.mul
    (.mul (.atom [-1536, 0, -480, 0, -24] []) (.atom nCA_02 eCA_02)) (.atom nCM1_02 eCM1_02)) (.atom
    nKA eKA))) (.mul (.mul (.atom [-288, -72, -36] []) (.pow (.atom nCA_02 eCA_02) 2)) (.atom nKA
    eKA)))

@[tmio M, powerlib_domain] theorem T1_05_val {s : ℝ} (hs : 0 < s) :
    T1_05 s = TV1_05 s := by
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cT1_05_val (by decide +kernel)
  simp only [cT1_05_val, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [CA_02, CA_03, CA_04, CM1_02, CM1_03, CM2_02, CM2_03, CM2_04, KA, Sa2_a2_l2_05,
    Sa2_b2_l0_05, Sa2_c3_05, Sa2_l0_l0_l3_05, Sa3_c2_05, Sa3_l0_l2_05, Sa4_l3_05, Sb3_l0_l0_05,
    Sc2_l0_l0_l0_05, Sc4_l0_05, Sl0_l0_l0_l0_l2_05, T1_05, TV1_05]
  linear_combination (1 / 24 : ℝ) * h

end BautinW3
end VSM
end powerlib.GFM.Line
