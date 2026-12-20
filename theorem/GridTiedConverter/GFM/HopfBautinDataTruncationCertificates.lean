import theorem.GridTiedConverter.GFM.HopfBautinDataChartCertificates

/-! # The Bautin path of the four-state VSM, part `TruncationCertificates`

Part `TruncationCertificates` of the proof split of `theorem.GridTiedConverter.GFM.HopfBautinData`.
The data are exact rational functions of `s` (integer numerators over products of powers of
`bases`); the certificate modules prove the identities between them from
`Dynamics.PolyCertificate.PExpr` certificate expressions whose value the kernel evaluates
(`PExpr.val_eq_zero`, `decide +kernel`), or by `field_simp` and `ring`.

Source: proof split of `theorem.GridTiedConverter.GFM.HopfBautinData`; the model boundary, the
literature and the complete results are stated in the header of
`theorem.GridTiedConverter.GFM.HopfBautinDataDefinitions`.

Results
* `cT1_02_val` … `cT3_50_val` (51 definitions; e.g. `cT1_02_val`: The certificate expression of
  `T1_02_val`.)
* `T1_02_val` … `T3_50_val` (51 theorems; e.g. `T1_02_val`: `T1_02 s = TV1_02 s`)

Scope.
* One proof step of `theorem.GridTiedConverter.GFM.HopfBautinData`; the model boundary is stated in
  `theorem.GridTiedConverter.GFM.HopfBautinDataDefinitions`.
-/

noncomputable section
namespace powerlib.GFM.Line.VSM
namespace Bautin
open powerlib.Dynamics.PolyCertificate Dynamics.Degenerate.PlanarFocus

/-- The certificate expression of `T1_02_val`. -/
def cT1_02_val : PExpr := (.add (.atom [0, -32, -16, -32, -8, -10, -1, -1] []) (.mul (.atom [-1] [])
    (.atom nTV1_02 eTV1_02)))

@[tmio M, powerlib_domain] theorem T1_02_val {s : ℝ} (hs : 0 < s) :
    T1_02 s = TV1_02 s := by
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cT1_02_val (by decide +kernel)
  simp only [cT1_02_val, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [Sl0_l3_02, T1_02, TV1_02]
  linear_combination (1 / 1 : ℝ) * h

/-- The certificate expression of `T1_03_val`. -/
def cT1_03_val : PExpr := (.add (.add (.add (.atom [0, 0, 128, 64, 96, 48, 24, 12, 2, 1] []) (.mul
    (.atom [-2] []) (.atom nTV1_03 eTV1_03))) (.mul (.atom [0, -32, 0, -16, 0, -2] []) (.atom
    nCM2_02 eCM2_02))) (.mul (.atom [-16, -8, -12, -2, -2] []) (.atom nCA_02 eCA_02)))

@[tmio M, powerlib_domain] theorem T1_03_val {s : ℝ} (hs : 0 < s) :
    T1_03 s = TV1_03 s := by
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cT1_03_val (by decide +kernel)
  simp only [cT1_03_val, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [CA_02, CM2_02, Sa2_l3_03, Sc2_l0_03, Sl0_l0_l2_03, T1_03, TV1_03]
  linear_combination (1 / 2 : ℝ) * h

/-- The certificate expression of `T1_04_val`. -/
def cT1_04_val : PExpr := (.add (.add (.add (.add (.add (.add (.atom [0, 0, 0, 512, 256, 768, 256,
    448, 96, 128, 16, 18, 1, 1] []) (.mul (.atom [-6] []) (.atom nTV1_04 eTV1_04))) (.mul (.atom [0,
    -96, 0, -48, 0, -6] []) (.atom nCM2_03 eCM2_03))) (.mul (.atom [0, 0, 192, 0, 144, 0, 36, 0, 3]
    []) (.atom nCM1_02 eCM1_02))) (.mul (.atom [-48, -24, -36, -6, -6] []) (.atom nCA_03 eCA_03)))
    (.mul (.atom [0, 192, 96, 96, 48, 12, 6] []) (.atom nCA_02 eCA_02))) (.mul (.mul (.atom [-24, 0,
    -6] []) (.atom nCA_02 eCA_02)) (.atom nCM2_02 eCM2_02)))

@[tmio M, powerlib_domain] theorem T1_04_val {s : ℝ} (hs : 0 < s) :
    T1_04 s = TV1_04 s := by
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cT1_04_val (by decide +kernel)
  simp only [cT1_04_val, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [CA_02, CA_03, CM1_02, CM2_02, CM2_03, Sa2_c2_04, Sa2_l0_l2_04, Sa3_l3_04, Sb2_l0_l0_04,
    Sc3_l0_04, Sl0_l0_l0_l3_04, T1_04, TV1_04]
  linear_combination (1 / 6 : ℝ) * h

/-- The certificate expression of `T1_05_val`. -/
def cT1_05_val : PExpr := (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.atom
    [0, 0, 0, 0, -2048, -1024, -2560, -1280, -1280, -640, -320, -160, -40, -20, -2, -1] []) (.mul
    (.atom [-24] []) (.atom nTV1_05 eTV1_05))) (.mul (.atom [0, -384, 0, -192, 0, -24] []) (.atom
    nCM2_04 eCM2_04))) (.mul (.atom [0, 0, 0, 1024, 0, 1024, 0, 384, 0, 64, 0, 4] []) (.atom nCM2_02
    eCM2_02))) (.mul (.atom [0, 0, 768, 0, 576, 0, 144, 0, 12] []) (.atom nCM1_03 eCM1_03))) (.mul
    (.atom [-192, -96, -144, -24, -24] []) (.atom nCA_04 eCA_04))) (.mul (.atom [0, 768, 384, 384,
    192, 48, 24] []) (.atom nCA_03 eCA_03))) (.mul (.mul (.atom [-96, 0, -24] []) (.atom nCA_03
    eCA_03)) (.atom nCM2_02 eCM2_02))) (.mul (.atom [0, 0, 1536, 768, 1920, 576, 864, 144, 168, 12,
    12] []) (.atom nCA_02 eCA_02))) (.mul (.mul (.atom [-96, 0, -24] []) (.atom nCA_02 eCA_02))
    (.atom nCM2_03 eCM2_03))) (.mul (.mul (.atom [0, 384, 0, 192, 0, 24] []) (.atom nCA_02 eCA_02))
    (.atom nCM1_02 eCM1_02))) (.mul (.atom [96, 48, 24, 12] []) (.pow (.atom nCA_02 eCA_02) 2)))

@[tmio M, powerlib_domain] theorem T1_05_val {s : ℝ} (hs : 0 < s) :
    T1_05 s = TV1_05 s := by
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cT1_05_val (by decide +kernel)
  simp only [cT1_05_val, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [CA_02, CA_03, CA_04, CM1_02, CM1_03, CM2_02, CM2_03, CM2_04, Sa2_a2_l2_05,
    Sa2_b2_l0_05, Sa2_c3_05, Sa2_l0_l0_l3_05, Sa3_c2_05, Sa3_l0_l2_05, Sa4_l3_05, Sb3_l0_l0_05,
    Sc2_l0_l0_l0_05, Sc4_l0_05, Sl0_l0_l0_l0_l2_05, T1_05, TV1_05]
  linear_combination (1 / 24 : ℝ) * h

/-- The certificate expression of `T1_11_val`. -/
def cT1_11_val : PExpr := (.add (.atom [0, -64, 0, -64, 0, -20, 0, -2] []) (.mul (.atom [-1] [])
    (.atom nTV1_11 eTV1_11)))

@[tmio M, powerlib_domain] theorem T1_11_val {s : ℝ} (hs : 0 < s) :
    T1_11 s = TV1_11 s := by
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cT1_11_val (by decide +kernel)
  simp only [cT1_11_val, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [Sl0_l3_11, T1_11, TV1_11]
  linear_combination (1 / 1 : ℝ) * h

/-- The certificate expression of `T1_12_val`. -/
def cT1_12_val : PExpr := (.add (.add (.add (.add (.add (.atom [0, 0, 128, 192, 96, 144, 24, 36, 2,
    3] []) (.mul (.atom [-2] []) (.atom nTV1_12 eTV1_12))) (.mul (.atom [0, -32, 0, -16, 0, -2] [])
    (.atom nCM2_11 eCM2_11))) (.mul (.atom [0, -32, 0, -16, 0, -2] []) (.atom nCM2_02 eCM2_02)))
    (.mul (.atom [-16, -8, -12, -2, -2] []) (.atom nCA_11 eCA_11))) (.mul (.atom [-16, 8, -12, 2,
    -2] []) (.atom nCA_02 eCA_02)))

@[tmio M, powerlib_domain] theorem T1_12_val {s : ℝ} (hs : 0 < s) :
    T1_12 s = TV1_12 s := by
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cT1_12_val (by decide +kernel)
  simp only [cT1_12_val, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [CA_02, CA_11, CM2_02, CM2_11, Sa2_l3_12, Sc2_l0_12, Sl0_l0_l2_12, T1_12, TV1_12]
  linear_combination (1 / 2 : ℝ) * h

/-- The certificate expression of `T1_13_val`. -/
def cT1_13_val : PExpr := (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.atom
    [0, 0, 0, 2048, 512, 3072, 512, 1792, 192, 512, 32, 72, 2, 4] []) (.mul (.atom [-6] []) (.atom
    nTV1_13 eTV1_13))) (.mul (.atom [0, -96, 0, -48, 0, -6] []) (.atom nCM2_12 eCM2_12))) (.mul
    (.atom [0, -96, 0, -48, 0, -6] []) (.atom nCM2_03 eCM2_03))) (.mul (.atom [0, 0, 192, 0, 144, 0,
    36, 0, 3] []) (.atom nCM1_11 eCM1_11))) (.mul (.atom [0, 0, 384, 0, 288, 0, 72, 0, 6] []) (.atom
    nCM1_02 eCM1_02))) (.mul (.atom [-48, -24, -36, -6, -6] []) (.atom nCA_12 eCA_12))) (.mul (.atom
    [0, 192, 96, 96, 48, 12, 6] []) (.atom nCA_11 eCA_11))) (.mul (.mul (.atom [-24, 0, -6] [])
    (.atom nCA_11 eCA_11)) (.atom nCM2_02 eCM2_02))) (.mul (.atom [-48, 24, -36, 6, -6] []) (.atom
    nCA_03 eCA_03))) (.mul (.atom [0, 0, 192, 0, 96, 0, 12] []) (.atom nCA_02 eCA_02))) (.mul (.mul
    (.atom [-24, 0, -6] []) (.atom nCA_02 eCA_02)) (.atom nCM2_11 eCM2_11)))

@[tmio M, powerlib_domain] theorem T1_13_val {s : ℝ} (hs : 0 < s) :
    T1_13 s = TV1_13 s := by
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cT1_13_val (by decide +kernel)
  simp only [cT1_13_val, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [CA_02, CA_03, CA_11, CA_12, CM1_02, CM1_11, CM2_02, CM2_03, CM2_11, CM2_12, Sa2_c2_13,
    Sa2_l0_l2_13, Sa3_l3_13, Sb2_l0_l0_13, Sc3_l0_13, Sl0_l0_l0_l3_13, T1_13, TV1_13]
  linear_combination (1 / 6 : ℝ) * h

/-- The certificate expression of `T1_14_val`. -/
def cT1_14_val : PExpr := (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add
    (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.atom [0, 0, 0, 0, -6144, -5120,
    -7680, -6400, -3840, -3200, -960, -800, -120, -100, -6, -5] []) (.mul (.atom [-24] []) (.atom
    nTV1_14 eTV1_14))) (.mul (.atom [0, -384, 0, -192, 0, -24] []) (.atom nCM2_13 eCM2_13))) (.mul
    (.atom [0, 0, 0, 1024, 0, 1024, 0, 384, 0, 64, 0, 4] []) (.atom nCM2_11 eCM2_11))) (.mul (.atom
    [0, -384, 0, -192, 0, -24] []) (.atom nCM2_04 eCM2_04))) (.mul (.atom [0, 0, 0, 3072, 0, 3072,
    0, 1152, 0, 192, 0, 12] []) (.atom nCM2_02 eCM2_02))) (.mul (.atom [0, 0, 768, 0, 576, 0, 144,
    0, 12] []) (.atom nCM1_12 eCM1_12))) (.mul (.atom [0, 0, 1536, 0, 1152, 0, 288, 0, 24] [])
    (.atom nCM1_03 eCM1_03))) (.mul (.atom [-192, -96, -144, -24, -24] []) (.atom nCA_13 eCA_13)))
    (.mul (.atom [0, 768, 384, 384, 192, 48, 24] []) (.atom nCA_12 eCA_12))) (.mul (.mul (.atom
    [-96, 0, -24] []) (.atom nCA_12 eCA_12)) (.atom nCM2_02 eCM2_02))) (.mul (.atom [0, 0, 1536,
    768, 1920, 576, 864, 144, 168, 12, 12] []) (.atom nCA_11 eCA_11))) (.mul (.mul (.atom [-96, 0,
    -24] []) (.atom nCA_11 eCA_11)) (.atom nCM2_03 eCM2_03))) (.mul (.mul (.atom [0, 384, 0, 192, 0,
    24] []) (.atom nCA_11 eCA_11)) (.atom nCM1_02 eCM1_02))) (.mul (.atom [-192, 96, -144, 24, -24]
    []) (.atom nCA_04 eCA_04))) (.mul (.atom [0, 0, 768, 0, 384, 0, 48] []) (.atom nCA_03 eCA_03)))
    (.mul (.mul (.atom [-96, 0, -24] []) (.atom nCA_03 eCA_03)) (.atom nCM2_11 eCM2_11))) (.mul
    (.atom [0, 0, 4608, 768, 5760, 576, 2592, 144, 504, 12, 36] []) (.atom nCA_02 eCA_02))) (.mul
    (.mul (.atom [-96, 0, -24] []) (.atom nCA_02 eCA_02)) (.atom nCM2_12 eCM2_12))) (.mul (.mul
    (.atom [0, 384, 0, 192, 0, 24] []) (.atom nCA_02 eCA_02)) (.atom nCM1_11 eCM1_11))) (.mul (.mul
    (.atom [0, 384, 0, 192, 0, 24] []) (.atom nCA_02 eCA_02)) (.atom nCM1_02 eCM1_02))) (.mul (.mul
    (.atom [192, 96, 48, 24] []) (.atom nCA_02 eCA_02)) (.atom nCA_11 eCA_11))) (.mul (.atom [-96,
    48, -24, 12] []) (.pow (.atom nCA_02 eCA_02) 2)))

@[tmio M, powerlib_domain] theorem T1_14_val {s : ℝ} (hs : 0 < s) :
    T1_14 s = TV1_14 s := by
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cT1_14_val (by decide +kernel)
  simp only [cT1_14_val, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [CA_02, CA_03, CA_04, CA_11, CA_12, CA_13, CM1_02, CM1_03, CM1_11, CM1_12, CM2_02,
    CM2_03, CM2_04, CM2_11, CM2_12, CM2_13, Sa2_a2_l2_14, Sa2_b2_l0_14, Sa2_c3_14, Sa2_l0_l0_l3_14,
    Sa3_c2_14, Sa3_l0_l2_14, Sa4_l3_14, Sb3_l0_l0_14, Sc2_l0_l0_l0_14, Sc4_l0_14,
    Sl0_l0_l0_l0_l2_14, T1_14, TV1_14]
  linear_combination (1 / 24 : ℝ) * h

/-- The certificate expression of `T1_20_val`. -/
def cT1_20_val : PExpr := (.add (.atom [0, -32, 16, -32, 8, -10, 1, -1] []) (.mul (.atom [-1] [])
    (.atom nTV1_20 eTV1_20)))

@[tmio M, powerlib_domain] theorem T1_20_val {s : ℝ} (hs : 0 < s) :
    T1_20 s = TV1_20 s := by
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cT1_20_val (by decide +kernel)
  simp only [cT1_20_val, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [Sl0_l3_20, T1_20, TV1_20]
  linear_combination (1 / 1 : ℝ) * h

/-- The certificate expression of `T1_21_val`. -/
def cT1_21_val : PExpr := (.add (.add (.add (.add (.add (.atom [0, 0, -128, 192, -96, 144, -24, 36,
    -2, 3] []) (.mul (.atom [-2] []) (.atom nTV1_21 eTV1_21))) (.mul (.atom [0, -32, 0, -16, 0, -2]
    []) (.atom nCM2_20 eCM2_20))) (.mul (.atom [0, -32, 0, -16, 0, -2] []) (.atom nCM2_11 eCM2_11)))
    (.mul (.atom [-16, -8, -12, -2, -2] []) (.atom nCA_20 eCA_20))) (.mul (.atom [-16, 8, -12, 2,
    -2] []) (.atom nCA_11 eCA_11)))

@[tmio M, powerlib_domain] theorem T1_21_val {s : ℝ} (hs : 0 < s) :
    T1_21 s = TV1_21 s := by
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cT1_21_val (by decide +kernel)
  simp only [cT1_21_val, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [CA_11, CA_20, CM2_11, CM2_20, Sa2_l3_21, Sc2_l0_21, Sl0_l0_l2_21, T1_21, TV1_21]
  linear_combination (1 / 2 : ℝ) * h

/-- The certificate expression of `T1_22_val`. -/
def cT1_22_val : PExpr := (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add
    (.add (.add (.atom [0, 0, 0, 1024, 0, 1536, 0, 896, 0, 256, 0, 36, 0, 2] []) (.mul (.atom [-2]
    []) (.atom nTV1_22 eTV1_22))) (.mul (.atom [0, -32, 0, -16, 0, -2] []) (.atom nCM2_21 eCM2_21)))
    (.mul (.atom [0, -32, 0, -16, 0, -2] []) (.atom nCM2_12 eCM2_12))) (.mul (.atom [0, 0, 64, 0,
    48, 0, 12, 0, 1] []) (.atom nCM1_20 eCM1_20))) (.mul (.atom [0, 0, 128, 0, 96, 0, 24, 0, 2] [])
    (.atom nCM1_11 eCM1_11))) (.mul (.atom [0, 0, 64, 0, 48, 0, 12, 0, 1] []) (.atom nCM1_02
    eCM1_02))) (.mul (.atom [-16, -8, -12, -2, -2] []) (.atom nCA_21 eCA_21))) (.mul (.atom [0, 64,
    32, 32, 16, 4, 2] []) (.atom nCA_20 eCA_20))) (.mul (.mul (.atom [-8, 0, -2] []) (.atom nCA_20
    eCA_20)) (.atom nCM2_02 eCM2_02))) (.mul (.atom [-16, 8, -12, 2, -2] []) (.atom nCA_12 eCA_12)))
    (.mul (.atom [0, 0, 64, 0, 32, 0, 4] []) (.atom nCA_11 eCA_11))) (.mul (.mul (.atom [-8, 0, -2]
    []) (.atom nCA_11 eCA_11)) (.atom nCM2_11 eCM2_11))) (.mul (.atom [0, -64, 32, -32, 16, -4, 2]
    []) (.atom nCA_02 eCA_02))) (.mul (.mul (.atom [-8, 0, -2] []) (.atom nCA_02 eCA_02)) (.atom
    nCM2_20 eCM2_20)))

@[tmio M, powerlib_domain] theorem T1_22_val {s : ℝ} (hs : 0 < s) :
    T1_22 s = TV1_22 s := by
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cT1_22_val (by decide +kernel)
  simp only [cT1_22_val, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [CA_02, CA_11, CA_12, CA_20, CA_21, CM1_02, CM1_11, CM1_20, CM2_02, CM2_11, CM2_12,
    CM2_20, CM2_21, Sa2_c2_22, Sa2_l0_l2_22, Sa3_l3_22, Sb2_l0_l0_22, Sc3_l0_22, Sl0_l0_l0_l3_22,
    T1_22, TV1_22]
  linear_combination (1 / 2 : ℝ) * h

/-- The certificate expression of `T1_23_val`. -/
def cT1_23_val : PExpr := (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add
    (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add
    (.add (.add (.add (.atom [0, 0, 0, 0, -2048, -5120, -2560, -6400, -1280, -3200, -320, -800, -40,
    -100, -2, -5] []) (.mul (.atom [-12] []) (.atom nTV1_23 eTV1_23))) (.mul (.atom [0, -192, 0,
    -96, 0, -12] []) (.atom nCM2_22 eCM2_22))) (.mul (.atom [0, 0, 0, 512, 0, 512, 0, 192, 0, 32, 0,
    2] []) (.atom nCM2_20 eCM2_20))) (.mul (.atom [0, -192, 0, -96, 0, -12] []) (.atom nCM2_13
    eCM2_13))) (.mul (.atom [0, 0, 0, 1536, 0, 1536, 0, 576, 0, 96, 0, 6] []) (.atom nCM2_11
    eCM2_11))) (.mul (.atom [0, 0, 0, 1536, 0, 1536, 0, 576, 0, 96, 0, 6] []) (.atom nCM2_02
    eCM2_02))) (.mul (.atom [0, 0, 384, 0, 288, 0, 72, 0, 6] []) (.atom nCM1_21 eCM1_21))) (.mul
    (.atom [0, 0, 768, 0, 576, 0, 144, 0, 12] []) (.atom nCM1_12 eCM1_12))) (.mul (.atom [0, 0, 384,
    0, 288, 0, 72, 0, 6] []) (.atom nCM1_03 eCM1_03))) (.mul (.atom [-96, -48, -72, -12, -12] [])
    (.atom nCA_22 eCA_22))) (.mul (.atom [0, 384, 192, 192, 96, 24, 12] []) (.atom nCA_21 eCA_21)))
    (.mul (.mul (.atom [-48, 0, -12] []) (.atom nCA_21 eCA_21)) (.atom nCM2_02 eCM2_02))) (.mul
    (.atom [0, 0, 768, 384, 960, 288, 432, 72, 84, 6, 6] []) (.atom nCA_20 eCA_20))) (.mul (.mul
    (.atom [-48, 0, -12] []) (.atom nCA_20 eCA_20)) (.atom nCM2_03 eCM2_03))) (.mul (.mul (.atom [0,
    192, 0, 96, 0, 12] []) (.atom nCA_20 eCA_20)) (.atom nCM1_02 eCM1_02))) (.mul (.atom [-96, 48,
    -72, 12, -12] []) (.atom nCA_13 eCA_13))) (.mul (.atom [0, 0, 384, 0, 192, 0, 24] []) (.atom
    nCA_12 eCA_12))) (.mul (.mul (.atom [-48, 0, -12] []) (.atom nCA_12 eCA_12)) (.atom nCM2_11
    eCM2_11))) (.mul (.atom [0, 0, 2304, 384, 2880, 288, 1296, 72, 252, 6, 18] []) (.atom nCA_11
    eCA_11))) (.mul (.mul (.atom [-48, 0, -12] []) (.atom nCA_11 eCA_11)) (.atom nCM2_12 eCM2_12)))
    (.mul (.mul (.atom [0, 192, 0, 96, 0, 12] []) (.atom nCA_11 eCA_11)) (.atom nCM1_11 eCM1_11)))
    (.mul (.mul (.atom [0, 192, 0, 96, 0, 12] []) (.atom nCA_11 eCA_11)) (.atom nCM1_02 eCM1_02)))
    (.mul (.atom [48, 24, 12, 6] []) (.pow (.atom nCA_11 eCA_11) 2))) (.mul (.atom [0, -384, 192,
    -192, 96, -24, 12] []) (.atom nCA_03 eCA_03))) (.mul (.mul (.atom [-48, 0, -12] []) (.atom
    nCA_03 eCA_03)) (.atom nCM2_20 eCM2_20))) (.mul (.atom [0, 0, 2304, -384, 2880, -288, 1296, -72,
    252, -6, 18] []) (.atom nCA_02 eCA_02))) (.mul (.mul (.atom [-48, 0, -12] []) (.atom nCA_02
    eCA_02)) (.atom nCM2_21 eCM2_21))) (.mul (.mul (.atom [0, 192, 0, 96, 0, 12] []) (.atom nCA_02
    eCA_02)) (.atom nCM1_20 eCM1_20))) (.mul (.mul (.atom [0, 192, 0, 96, 0, 12] []) (.atom nCA_02
    eCA_02)) (.atom nCM1_11 eCM1_11))) (.mul (.mul (.atom [96, 48, 24, 12] []) (.atom nCA_02
    eCA_02)) (.atom nCA_20 eCA_20))) (.mul (.mul (.atom [-96, 48, -24, 12] []) (.atom nCA_02
    eCA_02)) (.atom nCA_11 eCA_11)))

@[tmio M, powerlib_domain] theorem T1_23_val {s : ℝ} (hs : 0 < s) :
    T1_23 s = TV1_23 s := by
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cT1_23_val (by decide +kernel)
  simp only [cT1_23_val, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [CA_02, CA_03, CA_11, CA_12, CA_13, CA_20, CA_21, CA_22, CM1_02, CM1_03, CM1_11, CM1_12,
    CM1_20, CM1_21, CM2_02, CM2_03, CM2_11, CM2_12, CM2_13, CM2_20, CM2_21, CM2_22, Sa2_a2_l2_23,
    Sa2_b2_l0_23, Sa2_c3_23, Sa2_l0_l0_l3_23, Sa3_c2_23, Sa3_l0_l2_23, Sa4_l3_23, Sb3_l0_l0_23,
    Sc2_l0_l0_l0_23, Sc4_l0_23, Sl0_l0_l0_l0_l2_23, T1_23, TV1_23]
  linear_combination (1 / 12 : ℝ) * h

/-- The certificate expression of `T1_30_val`. -/
def cT1_30_val : PExpr := (.add (.add (.add (.atom [0, 0, -128, 64, -96, 48, -24, 12, -2, 1] [])
    (.mul (.atom [-2] []) (.atom nTV1_30 eTV1_30))) (.mul (.atom [0, -32, 0, -16, 0, -2] []) (.atom
    nCM2_20 eCM2_20))) (.mul (.atom [-16, 8, -12, 2, -2] []) (.atom nCA_20 eCA_20)))

@[tmio M, powerlib_domain] theorem T1_30_val {s : ℝ} (hs : 0 < s) :
    T1_30 s = TV1_30 s := by
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cT1_30_val (by decide +kernel)
  simp only [cT1_30_val, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [CA_20, CM2_20, Sa2_l3_30, Sc2_l0_30, Sl0_l0_l2_30, T1_30, TV1_30]
  linear_combination (1 / 2 : ℝ) * h

/-- The certificate expression of `T1_31_val`. -/
def cT1_31_val : PExpr := (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.atom
    [0, 0, 0, 2048, -512, 3072, -512, 1792, -192, 512, -32, 72, -2, 4] []) (.mul (.atom [-6] [])
    (.atom nTV1_31 eTV1_31))) (.mul (.atom [0, -96, 0, -48, 0, -6] []) (.atom nCM2_30 eCM2_30)))
    (.mul (.atom [0, -96, 0, -48, 0, -6] []) (.atom nCM2_21 eCM2_21))) (.mul (.atom [0, 0, 384, 0,
    288, 0, 72, 0, 6] []) (.atom nCM1_20 eCM1_20))) (.mul (.atom [0, 0, 192, 0, 144, 0, 36, 0, 3]
    []) (.atom nCM1_11 eCM1_11))) (.mul (.atom [-48, -24, -36, -6, -6] []) (.atom nCA_30 eCA_30)))
    (.mul (.atom [-48, 24, -36, 6, -6] []) (.atom nCA_21 eCA_21))) (.mul (.atom [0, 0, 192, 0, 96,
    0, 12] []) (.atom nCA_20 eCA_20))) (.mul (.mul (.atom [-24, 0, -6] []) (.atom nCA_20 eCA_20))
    (.atom nCM2_11 eCM2_11))) (.mul (.atom [0, -192, 96, -96, 48, -12, 6] []) (.atom nCA_11
    eCA_11))) (.mul (.mul (.atom [-24, 0, -6] []) (.atom nCA_11 eCA_11)) (.atom nCM2_20 eCM2_20)))

@[tmio M, powerlib_domain] theorem T1_31_val {s : ℝ} (hs : 0 < s) :
    T1_31 s = TV1_31 s := by
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cT1_31_val (by decide +kernel)
  simp only [cT1_31_val, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [CA_11, CA_20, CA_21, CA_30, CM1_11, CM1_20, CM2_11, CM2_20, CM2_21, CM2_30, Sa2_c2_31,
    Sa2_l0_l2_31, Sa3_l3_31, Sb2_l0_l0_31, Sc3_l0_31, Sl0_l0_l0_l3_31, T1_31, TV1_31]
  linear_combination (1 / 6 : ℝ) * h

/-- The certificate expression of `T1_32_val`. -/
def cT1_32_val : PExpr := (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add
    (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add
    (.add (.add (.add (.atom [0, 0, 0, 0, 2048, -5120, 2560, -6400, 1280, -3200, 320, -800, 40,
    -100, 2, -5] []) (.mul (.atom [-12] []) (.atom nTV1_32 eTV1_32))) (.mul (.atom [0, -192, 0, -96,
    0, -12] []) (.atom nCM2_31 eCM2_31))) (.mul (.atom [0, -192, 0, -96, 0, -12] []) (.atom nCM2_22
    eCM2_22))) (.mul (.atom [0, 0, 0, 1536, 0, 1536, 0, 576, 0, 96, 0, 6] []) (.atom nCM2_20
    eCM2_20))) (.mul (.atom [0, 0, 0, 1536, 0, 1536, 0, 576, 0, 96, 0, 6] []) (.atom nCM2_11
    eCM2_11))) (.mul (.atom [0, 0, 0, 512, 0, 512, 0, 192, 0, 32, 0, 2] []) (.atom nCM2_02
    eCM2_02))) (.mul (.atom [0, 0, 384, 0, 288, 0, 72, 0, 6] []) (.atom nCM1_30 eCM1_30))) (.mul
    (.atom [0, 0, 768, 0, 576, 0, 144, 0, 12] []) (.atom nCM1_21 eCM1_21))) (.mul (.atom [0, 0, 384,
    0, 288, 0, 72, 0, 6] []) (.atom nCM1_12 eCM1_12))) (.mul (.atom [-96, -48, -72, -12, -12] [])
    (.atom nCA_31 eCA_31))) (.mul (.atom [0, 384, 192, 192, 96, 24, 12] []) (.atom nCA_30 eCA_30)))
    (.mul (.mul (.atom [-48, 0, -12] []) (.atom nCA_30 eCA_30)) (.atom nCM2_02 eCM2_02))) (.mul
    (.atom [-96, 48, -72, 12, -12] []) (.atom nCA_22 eCA_22))) (.mul (.atom [0, 0, 384, 0, 192, 0,
    24] []) (.atom nCA_21 eCA_21))) (.mul (.mul (.atom [-48, 0, -12] []) (.atom nCA_21 eCA_21))
    (.atom nCM2_11 eCM2_11))) (.mul (.atom [0, 0, 2304, 384, 2880, 288, 1296, 72, 252, 6, 18] [])
    (.atom nCA_20 eCA_20))) (.mul (.mul (.atom [-48, 0, -12] []) (.atom nCA_20 eCA_20)) (.atom
    nCM2_12 eCM2_12))) (.mul (.mul (.atom [0, 192, 0, 96, 0, 12] []) (.atom nCA_20 eCA_20)) (.atom
    nCM1_11 eCM1_11))) (.mul (.mul (.atom [0, 192, 0, 96, 0, 12] []) (.atom nCA_20 eCA_20)) (.atom
    nCM1_02 eCM1_02))) (.mul (.atom [0, -384, 192, -192, 96, -24, 12] []) (.atom nCA_12 eCA_12)))
    (.mul (.mul (.atom [-48, 0, -12] []) (.atom nCA_12 eCA_12)) (.atom nCM2_20 eCM2_20))) (.mul
    (.atom [0, 0, 2304, -384, 2880, -288, 1296, -72, 252, -6, 18] []) (.atom nCA_11 eCA_11))) (.mul
    (.mul (.atom [-48, 0, -12] []) (.atom nCA_11 eCA_11)) (.atom nCM2_21 eCM2_21))) (.mul (.mul
    (.atom [0, 192, 0, 96, 0, 12] []) (.atom nCA_11 eCA_11)) (.atom nCM1_20 eCM1_20))) (.mul (.mul
    (.atom [0, 192, 0, 96, 0, 12] []) (.atom nCA_11 eCA_11)) (.atom nCM1_11 eCM1_11))) (.mul (.mul
    (.atom [96, 48, 24, 12] []) (.atom nCA_11 eCA_11)) (.atom nCA_20 eCA_20))) (.mul (.atom [-48,
    24, -12, 6] []) (.pow (.atom nCA_11 eCA_11) 2))) (.mul (.atom [0, 0, 768, -384, 960, -288, 432,
    -72, 84, -6, 6] []) (.atom nCA_02 eCA_02))) (.mul (.mul (.atom [-48, 0, -12] []) (.atom nCA_02
    eCA_02)) (.atom nCM2_30 eCM2_30))) (.mul (.mul (.atom [0, 192, 0, 96, 0, 12] []) (.atom nCA_02
    eCA_02)) (.atom nCM1_20 eCM1_20))) (.mul (.mul (.atom [-96, 48, -24, 12] []) (.atom nCA_02
    eCA_02)) (.atom nCA_20 eCA_20)))

@[tmio M, powerlib_domain] theorem T1_32_val {s : ℝ} (hs : 0 < s) :
    T1_32 s = TV1_32 s := by
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cT1_32_val (by decide +kernel)
  simp only [cT1_32_val, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [CA_02, CA_11, CA_12, CA_20, CA_21, CA_22, CA_30, CA_31, CM1_02, CM1_11, CM1_12, CM1_20,
    CM1_21, CM1_30, CM2_02, CM2_11, CM2_12, CM2_20, CM2_21, CM2_22, CM2_30, CM2_31, Sa2_a2_l2_32,
    Sa2_b2_l0_32, Sa2_c3_32, Sa2_l0_l0_l3_32, Sa3_c2_32, Sa3_l0_l2_32, Sa4_l3_32, Sb3_l0_l0_32,
    Sc2_l0_l0_l0_32, Sc4_l0_32, Sl0_l0_l0_l0_l2_32, T1_32, TV1_32]
  linear_combination (1 / 12 : ℝ) * h

/-- The certificate expression of `T1_40_val`. -/
def cT1_40_val : PExpr := (.add (.add (.add (.add (.add (.add (.atom [0, 0, 0, 512, -256, 768, -256,
    448, -96, 128, -16, 18, -1, 1] []) (.mul (.atom [-6] []) (.atom nTV1_40 eTV1_40))) (.mul (.atom
    [0, -96, 0, -48, 0, -6] []) (.atom nCM2_30 eCM2_30))) (.mul (.atom [0, 0, 192, 0, 144, 0, 36, 0,
    3] []) (.atom nCM1_20 eCM1_20))) (.mul (.atom [-48, 24, -36, 6, -6] []) (.atom nCA_30 eCA_30)))
    (.mul (.atom [0, -192, 96, -96, 48, -12, 6] []) (.atom nCA_20 eCA_20))) (.mul (.mul (.atom [-24,
    0, -6] []) (.atom nCA_20 eCA_20)) (.atom nCM2_20 eCM2_20)))

@[tmio M, powerlib_domain] theorem T1_40_val {s : ℝ} (hs : 0 < s) :
    T1_40 s = TV1_40 s := by
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cT1_40_val (by decide +kernel)
  simp only [cT1_40_val, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [CA_20, CA_30, CM1_20, CM2_20, CM2_30, Sa2_c2_40, Sa2_l0_l2_40, Sa3_l3_40, Sb2_l0_l0_40,
    Sc3_l0_40, Sl0_l0_l0_l3_40, T1_40, TV1_40]
  linear_combination (1 / 6 : ℝ) * h

/-- The certificate expression of `T1_41_val`. -/
def cT1_41_val : PExpr := (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add
    (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.atom [0, 0, 0, 0, 6144, -5120,
    7680, -6400, 3840, -3200, 960, -800, 120, -100, 6, -5] []) (.mul (.atom [-24] []) (.atom nTV1_41
    eTV1_41))) (.mul (.atom [0, -384, 0, -192, 0, -24] []) (.atom nCM2_40 eCM2_40))) (.mul (.atom
    [0, -384, 0, -192, 0, -24] []) (.atom nCM2_31 eCM2_31))) (.mul (.atom [0, 0, 0, 3072, 0, 3072,
    0, 1152, 0, 192, 0, 12] []) (.atom nCM2_20 eCM2_20))) (.mul (.atom [0, 0, 0, 1024, 0, 1024, 0,
    384, 0, 64, 0, 4] []) (.atom nCM2_11 eCM2_11))) (.mul (.atom [0, 0, 1536, 0, 1152, 0, 288, 0,
    24] []) (.atom nCM1_30 eCM1_30))) (.mul (.atom [0, 0, 768, 0, 576, 0, 144, 0, 12] []) (.atom
    nCM1_21 eCM1_21))) (.mul (.atom [-192, -96, -144, -24, -24] []) (.atom nCA_40 eCA_40))) (.mul
    (.atom [-192, 96, -144, 24, -24] []) (.atom nCA_31 eCA_31))) (.mul (.atom [0, 0, 768, 0, 384, 0,
    48] []) (.atom nCA_30 eCA_30))) (.mul (.mul (.atom [-96, 0, -24] []) (.atom nCA_30 eCA_30))
    (.atom nCM2_11 eCM2_11))) (.mul (.atom [0, -768, 384, -384, 192, -48, 24] []) (.atom nCA_21
    eCA_21))) (.mul (.mul (.atom [-96, 0, -24] []) (.atom nCA_21 eCA_21)) (.atom nCM2_20 eCM2_20)))
    (.mul (.atom [0, 0, 4608, -768, 5760, -576, 2592, -144, 504, -12, 36] []) (.atom nCA_20
    eCA_20))) (.mul (.mul (.atom [-96, 0, -24] []) (.atom nCA_20 eCA_20)) (.atom nCM2_21 eCM2_21)))
    (.mul (.mul (.atom [0, 384, 0, 192, 0, 24] []) (.atom nCA_20 eCA_20)) (.atom nCM1_20 eCM1_20)))
    (.mul (.mul (.atom [0, 384, 0, 192, 0, 24] []) (.atom nCA_20 eCA_20)) (.atom nCM1_11 eCM1_11)))
    (.mul (.atom [96, 48, 24, 12] []) (.pow (.atom nCA_20 eCA_20) 2))) (.mul (.atom [0, 0, 1536,
    -768, 1920, -576, 864, -144, 168, -12, 12] []) (.atom nCA_11 eCA_11))) (.mul (.mul (.atom [-96,
    0, -24] []) (.atom nCA_11 eCA_11)) (.atom nCM2_30 eCM2_30))) (.mul (.mul (.atom [0, 384, 0, 192,
    0, 24] []) (.atom nCA_11 eCA_11)) (.atom nCM1_20 eCM1_20))) (.mul (.mul (.atom [-192, 96, -48,
    24] []) (.atom nCA_11 eCA_11)) (.atom nCA_20 eCA_20)))

@[tmio M, powerlib_domain] theorem T1_41_val {s : ℝ} (hs : 0 < s) :
    T1_41 s = TV1_41 s := by
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cT1_41_val (by decide +kernel)
  simp only [cT1_41_val, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [CA_11, CA_20, CA_21, CA_30, CA_31, CA_40, CM1_11, CM1_20, CM1_21, CM1_30, CM2_11,
    CM2_20, CM2_21, CM2_30, CM2_31, CM2_40, Sa2_a2_l2_41, Sa2_b2_l0_41, Sa2_c3_41, Sa2_l0_l0_l3_41,
    Sa3_c2_41, Sa3_l0_l2_41, Sa4_l3_41, Sb3_l0_l0_41, Sc2_l0_l0_l0_41, Sc4_l0_41,
    Sl0_l0_l0_l0_l2_41, T1_41, TV1_41]
  linear_combination (1 / 24 : ℝ) * h

/-- The certificate expression of `T1_50_val`. -/
def cT1_50_val : PExpr := (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.atom
    [0, 0, 0, 0, 2048, -1024, 2560, -1280, 1280, -640, 320, -160, 40, -20, 2, -1] []) (.mul (.atom
    [-24] []) (.atom nTV1_50 eTV1_50))) (.mul (.atom [0, -384, 0, -192, 0, -24] []) (.atom nCM2_40
    eCM2_40))) (.mul (.atom [0, 0, 0, 1024, 0, 1024, 0, 384, 0, 64, 0, 4] []) (.atom nCM2_20
    eCM2_20))) (.mul (.atom [0, 0, 768, 0, 576, 0, 144, 0, 12] []) (.atom nCM1_30 eCM1_30))) (.mul
    (.atom [-192, 96, -144, 24, -24] []) (.atom nCA_40 eCA_40))) (.mul (.atom [0, -768, 384, -384,
    192, -48, 24] []) (.atom nCA_30 eCA_30))) (.mul (.mul (.atom [-96, 0, -24] []) (.atom nCA_30
    eCA_30)) (.atom nCM2_20 eCM2_20))) (.mul (.atom [0, 0, 1536, -768, 1920, -576, 864, -144, 168,
    -12, 12] []) (.atom nCA_20 eCA_20))) (.mul (.mul (.atom [-96, 0, -24] []) (.atom nCA_20 eCA_20))
    (.atom nCM2_30 eCM2_30))) (.mul (.mul (.atom [0, 384, 0, 192, 0, 24] []) (.atom nCA_20 eCA_20))
    (.atom nCM1_20 eCM1_20))) (.mul (.atom [-96, 48, -24, 12] []) (.pow (.atom nCA_20 eCA_20) 2)))

@[tmio M, powerlib_domain] theorem T1_50_val {s : ℝ} (hs : 0 < s) :
    T1_50 s = TV1_50 s := by
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cT1_50_val (by decide +kernel)
  simp only [cT1_50_val, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [CA_20, CA_30, CA_40, CM1_20, CM1_30, CM2_20, CM2_30, CM2_40, Sa2_a2_l2_50,
    Sa2_b2_l0_50, Sa2_c3_50, Sa2_l0_l0_l3_50, Sa3_c2_50, Sa3_l0_l2_50, Sa4_l3_50, Sb3_l0_l0_50,
    Sc2_l0_l0_l0_50, Sc4_l0_50, Sl0_l0_l0_l0_l2_50, T1_50, TV1_50]
  linear_combination (1 / 24 : ℝ) * h

/-- The certificate expression of `T2_02_val`. -/
def cT2_02_val : PExpr := (.add (.atom [0, 0, -16, 0, -8, 0, -1] []) (.mul (.atom [-2] []) (.atom
    nTV2_02 eTV2_02)))

@[tmio M, powerlib_domain] theorem T2_02_val {s : ℝ} (hs : 0 < s) :
    T2_02 s = TV2_02 s := by
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cT2_02_val (by decide +kernel)
  simp only [cT2_02_val, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [Sl0_l0_02, T2_02, TV2_02]
  linear_combination (1 / 2 : ℝ) * h

/-- The certificate expression of `T2_03_val`. -/
def cT2_03_val : PExpr := (.add (.mul (.atom [-1] []) (.atom nTV2_03 eTV2_03)) (.mul (.atom [0, -4,
    0, -1] []) (.atom nCA_02 eCA_02)))

@[tmio M, powerlib_domain] theorem T2_03_val {s : ℝ} (hs : 0 < s) :
    T2_03 s = TV2_03 s := by
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cT2_03_val (by decide +kernel)
  simp only [cT2_03_val, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [CA_02, Sa2_l0_03, T2_03, TV2_03]
  linear_combination (1 / 1 : ℝ) * h

/-- The certificate expression of `T2_04_val`. -/
def cT2_04_val : PExpr := (.add (.add (.add (.atom [0, 0, 0, 0, 256, 0, 256, 0, 96, 0, 16, 0, 1] [])
    (.mul (.atom [-24] []) (.atom nTV2_04 eTV2_04))) (.mul (.atom [0, -96, 0, -24] []) (.atom nCA_03
    eCA_03))) (.mul (.atom [-12] []) (.pow (.atom nCA_02 eCA_02) 2)))

@[tmio M, powerlib_domain] theorem T2_04_val {s : ℝ} (hs : 0 < s) :
    T2_04 s = TV2_04 s := by
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cT2_04_val (by decide +kernel)
  simp only [cT2_04_val, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [CA_02, CA_03, Sa2_a2_04, Sa3_l0_04, Sl0_l0_l0_l0_04, T2_04, TV2_04]
  linear_combination (1 / 24 : ℝ) * h

/-- The certificate expression of `T2_05_val`. -/
def cT2_05_val : PExpr := (.add (.add (.add (.mul (.atom [-6] []) (.atom nTV2_05 eTV2_05)) (.mul
    (.atom [0, -24, 0, -6] []) (.atom nCA_04 eCA_04))) (.mul (.atom [0, 0, 0, 64, 0, 48, 0, 12, 0,
    1] []) (.atom nCA_02 eCA_02))) (.mul (.mul (.atom [-6] []) (.atom nCA_02 eCA_02)) (.atom nCA_03
    eCA_03)))

@[tmio M, powerlib_domain] theorem T2_05_val {s : ℝ} (hs : 0 < s) :
    T2_05 s = TV2_05 s := by
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cT2_05_val (by decide +kernel)
  simp only [cT2_05_val, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [CA_02, CA_03, CA_04, Sa2_a3_05, Sa2_l0_l0_l0_05, Sa4_l0_05, T2_05, TV2_05]
  linear_combination (1 / 6 : ℝ) * h

/-- The certificate expression of `T2_11_val`. -/
def cT2_11_val : PExpr := (.add (.atom [0, 0, -16, 0, -8, 0, -1] []) (.mul (.atom [-1] []) (.atom
    nTV2_11 eTV2_11)))

@[tmio M, powerlib_domain] theorem T2_11_val {s : ℝ} (hs : 0 < s) :
    T2_11 s = TV2_11 s := by
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cT2_11_val (by decide +kernel)
  simp only [cT2_11_val, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [Sl0_l0_11, T2_11, TV2_11]
  linear_combination (1 / 1 : ℝ) * h

/-- The certificate expression of `T2_12_val`. -/
def cT2_12_val : PExpr := (.add (.add (.mul (.atom [-1] []) (.atom nTV2_12 eTV2_12)) (.mul (.atom
    [0, -4, 0, -1] []) (.atom nCA_11 eCA_11))) (.mul (.atom [0, -4, 0, -1] []) (.atom nCA_02
    eCA_02)))

@[tmio M, powerlib_domain] theorem T2_12_val {s : ℝ} (hs : 0 < s) :
    T2_12 s = TV2_12 s := by
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cT2_12_val (by decide +kernel)
  simp only [cT2_12_val, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [CA_02, CA_11, Sa2_l0_12, T2_12, TV2_12]
  linear_combination (1 / 1 : ℝ) * h

/-- The certificate expression of `T2_13_val`. -/
def cT2_13_val : PExpr := (.add (.add (.add (.add (.atom [0, 0, 0, 0, 256, 0, 256, 0, 96, 0, 16, 0,
    1] []) (.mul (.atom [-6] []) (.atom nTV2_13 eTV2_13))) (.mul (.atom [0, -24, 0, -6] []) (.atom
    nCA_12 eCA_12))) (.mul (.atom [0, -24, 0, -6] []) (.atom nCA_03 eCA_03))) (.mul (.mul (.atom
    [-6] []) (.atom nCA_02 eCA_02)) (.atom nCA_11 eCA_11)))

@[tmio M, powerlib_domain] theorem T2_13_val {s : ℝ} (hs : 0 < s) :
    T2_13 s = TV2_13 s := by
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cT2_13_val (by decide +kernel)
  simp only [cT2_13_val, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [CA_02, CA_03, CA_11, CA_12, Sa2_a2_13, Sa3_l0_13, Sl0_l0_l0_l0_13, T2_13, TV2_13]
  linear_combination (1 / 6 : ℝ) * h

/-- The certificate expression of `T2_14_val`. -/
def cT2_14_val : PExpr := (.add (.add (.add (.add (.add (.add (.mul (.atom [-6] []) (.atom nTV2_14
    eTV2_14)) (.mul (.atom [0, -24, 0, -6] []) (.atom nCA_13 eCA_13))) (.mul (.atom [0, 0, 0, 64, 0,
    48, 0, 12, 0, 1] []) (.atom nCA_11 eCA_11))) (.mul (.atom [0, -24, 0, -6] []) (.atom nCA_04
    eCA_04))) (.mul (.mul (.atom [-6] []) (.atom nCA_03 eCA_03)) (.atom nCA_11 eCA_11))) (.mul
    (.atom [0, 0, 0, 192, 0, 144, 0, 36, 0, 3] []) (.atom nCA_02 eCA_02))) (.mul (.mul (.atom [-6]
    []) (.atom nCA_02 eCA_02)) (.atom nCA_12 eCA_12)))

@[tmio M, powerlib_domain] theorem T2_14_val {s : ℝ} (hs : 0 < s) :
    T2_14 s = TV2_14 s := by
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cT2_14_val (by decide +kernel)
  simp only [cT2_14_val, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [CA_02, CA_03, CA_04, CA_11, CA_12, CA_13, Sa2_a3_14, Sa2_l0_l0_l0_14, Sa4_l0_14, T2_14,
    TV2_14]
  linear_combination (1 / 6 : ℝ) * h

/-- The certificate expression of `T2_20_val`. -/
def cT2_20_val : PExpr := (.add (.atom [0, 0, -16, 0, -8, 0, -1] []) (.mul (.atom [-2] []) (.atom
    nTV2_20 eTV2_20)))

@[tmio M, powerlib_domain] theorem T2_20_val {s : ℝ} (hs : 0 < s) :
    T2_20 s = TV2_20 s := by
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cT2_20_val (by decide +kernel)
  simp only [cT2_20_val, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [Sl0_l0_20, T2_20, TV2_20]
  linear_combination (1 / 2 : ℝ) * h

/-- The certificate expression of `T2_21_val`. -/
def cT2_21_val : PExpr := (.add (.add (.mul (.atom [-1] []) (.atom nTV2_21 eTV2_21)) (.mul (.atom
    [0, -4, 0, -1] []) (.atom nCA_20 eCA_20))) (.mul (.atom [0, -4, 0, -1] []) (.atom nCA_11
    eCA_11)))

@[tmio M, powerlib_domain] theorem T2_21_val {s : ℝ} (hs : 0 < s) :
    T2_21 s = TV2_21 s := by
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cT2_21_val (by decide +kernel)
  simp only [cT2_21_val, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [CA_11, CA_20, Sa2_l0_21, T2_21, TV2_21]
  linear_combination (1 / 1 : ℝ) * h

/-- The certificate expression of `T2_22_val`. -/
def cT2_22_val : PExpr := (.add (.add (.add (.add (.add (.atom [0, 0, 0, 0, 256, 0, 256, 0, 96, 0,
    16, 0, 1] []) (.mul (.atom [-4] []) (.atom nTV2_22 eTV2_22))) (.mul (.atom [0, -16, 0, -4] [])
    (.atom nCA_21 eCA_21))) (.mul (.atom [0, -16, 0, -4] []) (.atom nCA_12 eCA_12))) (.mul (.atom
    [-2] []) (.pow (.atom nCA_11 eCA_11) 2))) (.mul (.mul (.atom [-4] []) (.atom nCA_02 eCA_02))
    (.atom nCA_20 eCA_20)))

@[tmio M, powerlib_domain] theorem T2_22_val {s : ℝ} (hs : 0 < s) :
    T2_22 s = TV2_22 s := by
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cT2_22_val (by decide +kernel)
  simp only [cT2_22_val, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [CA_02, CA_11, CA_12, CA_20, CA_21, Sa2_a2_22, Sa3_l0_22, Sl0_l0_l0_l0_22, T2_22,
    TV2_22]
  linear_combination (1 / 4 : ℝ) * h

/-- The certificate expression of `T2_23_val`. -/
def cT2_23_val : PExpr := (.add (.add (.add (.add (.add (.add (.add (.add (.mul (.atom [-6] [])
    (.atom nTV2_23 eTV2_23)) (.mul (.atom [0, -24, 0, -6] []) (.atom nCA_22 eCA_22))) (.mul (.atom
    [0, 0, 0, 64, 0, 48, 0, 12, 0, 1] []) (.atom nCA_20 eCA_20))) (.mul (.atom [0, -24, 0, -6] [])
    (.atom nCA_13 eCA_13))) (.mul (.atom [0, 0, 0, 192, 0, 144, 0, 36, 0, 3] []) (.atom nCA_11
    eCA_11))) (.mul (.mul (.atom [-6] []) (.atom nCA_11 eCA_11)) (.atom nCA_12 eCA_12))) (.mul (.mul
    (.atom [-6] []) (.atom nCA_03 eCA_03)) (.atom nCA_20 eCA_20))) (.mul (.atom [0, 0, 0, 192, 0,
    144, 0, 36, 0, 3] []) (.atom nCA_02 eCA_02))) (.mul (.mul (.atom [-6] []) (.atom nCA_02 eCA_02))
    (.atom nCA_21 eCA_21)))

@[tmio M, powerlib_domain] theorem T2_23_val {s : ℝ} (hs : 0 < s) :
    T2_23 s = TV2_23 s := by
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cT2_23_val (by decide +kernel)
  simp only [cT2_23_val, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [CA_02, CA_03, CA_11, CA_12, CA_13, CA_20, CA_21, CA_22, Sa2_a3_23, Sa2_l0_l0_l0_23,
    Sa4_l0_23, T2_23, TV2_23]
  linear_combination (1 / 6 : ℝ) * h

/-- The certificate expression of `T2_30_val`. -/
def cT2_30_val : PExpr := (.add (.mul (.atom [-1] []) (.atom nTV2_30 eTV2_30)) (.mul (.atom [0, -4,
    0, -1] []) (.atom nCA_20 eCA_20)))

@[tmio M, powerlib_domain] theorem T2_30_val {s : ℝ} (hs : 0 < s) :
    T2_30 s = TV2_30 s := by
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cT2_30_val (by decide +kernel)
  simp only [cT2_30_val, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [CA_20, Sa2_l0_30, T2_30, TV2_30]
  linear_combination (1 / 1 : ℝ) * h

/-- The certificate expression of `T2_31_val`. -/
def cT2_31_val : PExpr := (.add (.add (.add (.add (.atom [0, 0, 0, 0, 256, 0, 256, 0, 96, 0, 16, 0,
    1] []) (.mul (.atom [-6] []) (.atom nTV2_31 eTV2_31))) (.mul (.atom [0, -24, 0, -6] []) (.atom
    nCA_30 eCA_30))) (.mul (.atom [0, -24, 0, -6] []) (.atom nCA_21 eCA_21))) (.mul (.mul (.atom
    [-6] []) (.atom nCA_11 eCA_11)) (.atom nCA_20 eCA_20)))

@[tmio M, powerlib_domain] theorem T2_31_val {s : ℝ} (hs : 0 < s) :
    T2_31 s = TV2_31 s := by
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cT2_31_val (by decide +kernel)
  simp only [cT2_31_val, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [CA_11, CA_20, CA_21, CA_30, Sa2_a2_31, Sa3_l0_31, Sl0_l0_l0_l0_31, T2_31, TV2_31]
  linear_combination (1 / 6 : ℝ) * h

/-- The certificate expression of `T2_32_val`. -/
def cT2_32_val : PExpr := (.add (.add (.add (.add (.add (.add (.add (.add (.mul (.atom [-6] [])
    (.atom nTV2_32 eTV2_32)) (.mul (.atom [0, -24, 0, -6] []) (.atom nCA_31 eCA_31))) (.mul (.atom
    [0, -24, 0, -6] []) (.atom nCA_22 eCA_22))) (.mul (.atom [0, 0, 0, 192, 0, 144, 0, 36, 0, 3] [])
    (.atom nCA_20 eCA_20))) (.mul (.mul (.atom [-6] []) (.atom nCA_12 eCA_12)) (.atom nCA_20
    eCA_20))) (.mul (.atom [0, 0, 0, 192, 0, 144, 0, 36, 0, 3] []) (.atom nCA_11 eCA_11))) (.mul
    (.mul (.atom [-6] []) (.atom nCA_11 eCA_11)) (.atom nCA_21 eCA_21))) (.mul (.atom [0, 0, 0, 64,
    0, 48, 0, 12, 0, 1] []) (.atom nCA_02 eCA_02))) (.mul (.mul (.atom [-6] []) (.atom nCA_02
    eCA_02)) (.atom nCA_30 eCA_30)))

@[tmio M, powerlib_domain] theorem T2_32_val {s : ℝ} (hs : 0 < s) :
    T2_32 s = TV2_32 s := by
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cT2_32_val (by decide +kernel)
  simp only [cT2_32_val, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [CA_02, CA_11, CA_12, CA_20, CA_21, CA_22, CA_30, CA_31, Sa2_a3_32, Sa2_l0_l0_l0_32,
    Sa4_l0_32, T2_32, TV2_32]
  linear_combination (1 / 6 : ℝ) * h

/-- The certificate expression of `T2_40_val`. -/
def cT2_40_val : PExpr := (.add (.add (.add (.atom [0, 0, 0, 0, 256, 0, 256, 0, 96, 0, 16, 0, 1] [])
    (.mul (.atom [-24] []) (.atom nTV2_40 eTV2_40))) (.mul (.atom [0, -96, 0, -24] []) (.atom nCA_30
    eCA_30))) (.mul (.atom [-12] []) (.pow (.atom nCA_20 eCA_20) 2)))

@[tmio M, powerlib_domain] theorem T2_40_val {s : ℝ} (hs : 0 < s) :
    T2_40 s = TV2_40 s := by
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cT2_40_val (by decide +kernel)
  simp only [cT2_40_val, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [CA_20, CA_30, Sa2_a2_40, Sa3_l0_40, Sl0_l0_l0_l0_40, T2_40, TV2_40]
  linear_combination (1 / 24 : ℝ) * h

/-- The certificate expression of `T2_41_val`. -/
def cT2_41_val : PExpr := (.add (.add (.add (.add (.add (.add (.mul (.atom [-6] []) (.atom nTV2_41
    eTV2_41)) (.mul (.atom [0, -24, 0, -6] []) (.atom nCA_40 eCA_40))) (.mul (.atom [0, -24, 0, -6]
    []) (.atom nCA_31 eCA_31))) (.mul (.atom [0, 0, 0, 192, 0, 144, 0, 36, 0, 3] []) (.atom nCA_20
    eCA_20))) (.mul (.mul (.atom [-6] []) (.atom nCA_20 eCA_20)) (.atom nCA_21 eCA_21))) (.mul
    (.atom [0, 0, 0, 64, 0, 48, 0, 12, 0, 1] []) (.atom nCA_11 eCA_11))) (.mul (.mul (.atom [-6] [])
    (.atom nCA_11 eCA_11)) (.atom nCA_30 eCA_30)))

@[tmio M, powerlib_domain] theorem T2_41_val {s : ℝ} (hs : 0 < s) :
    T2_41 s = TV2_41 s := by
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cT2_41_val (by decide +kernel)
  simp only [cT2_41_val, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [CA_11, CA_20, CA_21, CA_30, CA_31, CA_40, Sa2_a3_41, Sa2_l0_l0_l0_41, Sa4_l0_41, T2_41,
    TV2_41]
  linear_combination (1 / 6 : ℝ) * h

/-- The certificate expression of `T2_50_val`. -/
def cT2_50_val : PExpr := (.add (.add (.add (.mul (.atom [-6] []) (.atom nTV2_50 eTV2_50)) (.mul
    (.atom [0, -24, 0, -6] []) (.atom nCA_40 eCA_40))) (.mul (.atom [0, 0, 0, 64, 0, 48, 0, 12, 0,
    1] []) (.atom nCA_20 eCA_20))) (.mul (.mul (.atom [-6] []) (.atom nCA_20 eCA_20)) (.atom nCA_30
    eCA_30)))

@[tmio M, powerlib_domain] theorem T2_50_val {s : ℝ} (hs : 0 < s) :
    T2_50 s = TV2_50 s := by
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cT2_50_val (by decide +kernel)
  simp only [cT2_50_val, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [CA_20, CA_30, CA_40, Sa2_a3_50, Sa2_l0_l0_l0_50, Sa4_l0_50, T2_50, TV2_50]
  linear_combination (1 / 6 : ℝ) * h

/-- The certificate expression of `T3_03_val`. -/
def cT3_03_val : PExpr := (.add (.atom [0, 0, 0, -64, 0, -48, 0, -12, 0, -1] []) (.mul (.atom [-6]
    []) (.atom nTV3_03 eTV3_03)))

@[tmio M, powerlib_domain] theorem T3_03_val {s : ℝ} (hs : 0 < s) :
    T3_03 s = TV3_03 s := by
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cT3_03_val (by decide +kernel)
  simp only [cT3_03_val, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [Sl0_l0_l0_03, T3_03, TV3_03]
  linear_combination (1 / 6 : ℝ) * h

/-- The certificate expression of `T3_04_val`. -/
def cT3_04_val : PExpr := (.add (.mul (.atom [-2] []) (.atom nTV3_04 eTV3_04)) (.mul (.atom [0, 0,
    -16, 0, -8, 0, -1] []) (.atom nCA_02 eCA_02)))

@[tmio M, powerlib_domain] theorem T3_04_val {s : ℝ} (hs : 0 < s) :
    T3_04 s = TV3_04 s := by
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cT3_04_val (by decide +kernel)
  simp only [cT3_04_val, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [CA_02, Sa2_l0_l0_04, T3_04, TV3_04]
  linear_combination (1 / 2 : ℝ) * h

/-- The certificate expression of `T3_05_val`. -/
def cT3_05_val : PExpr := (.add (.add (.add (.atom [0, 0, 0, 0, 0, 1024, 0, 1280, 0, 640, 0, 160, 0,
    20, 0, 1] []) (.mul (.atom [-120] []) (.atom nTV3_05 eTV3_05))) (.mul (.atom [0, 0, -960, 0,
    -480, 0, -60] []) (.atom nCA_03 eCA_03))) (.mul (.atom [0, -240, 0, -60] []) (.pow (.atom nCA_02
    eCA_02) 2)))

@[tmio M, powerlib_domain] theorem T3_05_val {s : ℝ} (hs : 0 < s) :
    T3_05 s = TV3_05 s := by
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cT3_05_val (by decide +kernel)
  simp only [cT3_05_val, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [CA_02, CA_03, Sa2_a2_l0_05, Sa3_l0_l0_05, Sl0_l0_l0_l0_l0_05, T3_05, TV3_05]
  linear_combination (1 / 120 : ℝ) * h

/-- The certificate expression of `T3_12_val`. -/
def cT3_12_val : PExpr := (.add (.atom [0, 0, 0, -64, 0, -48, 0, -12, 0, -1] []) (.mul (.atom [-2]
    []) (.atom nTV3_12 eTV3_12)))

@[tmio M, powerlib_domain] theorem T3_12_val {s : ℝ} (hs : 0 < s) :
    T3_12 s = TV3_12 s := by
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cT3_12_val (by decide +kernel)
  simp only [cT3_12_val, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [Sl0_l0_l0_12, T3_12, TV3_12]
  linear_combination (1 / 2 : ℝ) * h

/-- The certificate expression of `T3_13_val`. -/
def cT3_13_val : PExpr := (.add (.add (.mul (.atom [-2] []) (.atom nTV3_13 eTV3_13)) (.mul (.atom
    [0, 0, -16, 0, -8, 0, -1] []) (.atom nCA_11 eCA_11))) (.mul (.atom [0, 0, -32, 0, -16, 0, -2]
    []) (.atom nCA_02 eCA_02)))

@[tmio M, powerlib_domain] theorem T3_13_val {s : ℝ} (hs : 0 < s) :
    T3_13 s = TV3_13 s := by
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cT3_13_val (by decide +kernel)
  simp only [cT3_13_val, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [CA_02, CA_11, Sa2_l0_l0_13, T3_13, TV3_13]
  linear_combination (1 / 2 : ℝ) * h

/-- The certificate expression of `T3_14_val`. -/
def cT3_14_val : PExpr := (.add (.add (.add (.add (.add (.atom [0, 0, 0, 0, 0, 1024, 0, 1280, 0,
    640, 0, 160, 0, 20, 0, 1] []) (.mul (.atom [-24] []) (.atom nTV3_14 eTV3_14))) (.mul (.atom [0,
    0, -192, 0, -96, 0, -12] []) (.atom nCA_12 eCA_12))) (.mul (.atom [0, 0, -384, 0, -192, 0, -24]
    []) (.atom nCA_03 eCA_03))) (.mul (.mul (.atom [0, -96, 0, -24] []) (.atom nCA_02 eCA_02))
    (.atom nCA_11 eCA_11))) (.mul (.atom [0, -48, 0, -12] []) (.pow (.atom nCA_02 eCA_02) 2)))

@[tmio M, powerlib_domain] theorem T3_14_val {s : ℝ} (hs : 0 < s) :
    T3_14 s = TV3_14 s := by
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cT3_14_val (by decide +kernel)
  simp only [cT3_14_val, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [CA_02, CA_03, CA_11, CA_12, Sa2_a2_l0_14, Sa3_l0_l0_14, Sl0_l0_l0_l0_l0_14, T3_14,
    TV3_14]
  linear_combination (1 / 24 : ℝ) * h

/-- The certificate expression of `T3_21_val`. -/
def cT3_21_val : PExpr := (.add (.atom [0, 0, 0, -64, 0, -48, 0, -12, 0, -1] []) (.mul (.atom [-2]
    []) (.atom nTV3_21 eTV3_21)))

@[tmio M, powerlib_domain] theorem T3_21_val {s : ℝ} (hs : 0 < s) :
    T3_21 s = TV3_21 s := by
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cT3_21_val (by decide +kernel)
  simp only [cT3_21_val, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [Sl0_l0_l0_21, T3_21, TV3_21]
  linear_combination (1 / 2 : ℝ) * h

/-- The certificate expression of `T3_22_val`. -/
def cT3_22_val : PExpr := (.add (.add (.add (.mul (.atom [-2] []) (.atom nTV3_22 eTV3_22)) (.mul
    (.atom [0, 0, -16, 0, -8, 0, -1] []) (.atom nCA_20 eCA_20))) (.mul (.atom [0, 0, -32, 0, -16, 0,
    -2] []) (.atom nCA_11 eCA_11))) (.mul (.atom [0, 0, -16, 0, -8, 0, -1] []) (.atom nCA_02
    eCA_02)))

@[tmio M, powerlib_domain] theorem T3_22_val {s : ℝ} (hs : 0 < s) :
    T3_22 s = TV3_22 s := by
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cT3_22_val (by decide +kernel)
  simp only [cT3_22_val, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [CA_02, CA_11, CA_20, Sa2_l0_l0_22, T3_22, TV3_22]
  linear_combination (1 / 2 : ℝ) * h

/-- The certificate expression of `T3_23_val`. -/
def cT3_23_val : PExpr := (.add (.add (.add (.add (.add (.add (.add (.atom [0, 0, 0, 0, 0, 1024, 0,
    1280, 0, 640, 0, 160, 0, 20, 0, 1] []) (.mul (.atom [-12] []) (.atom nTV3_23 eTV3_23))) (.mul
    (.atom [0, 0, -96, 0, -48, 0, -6] []) (.atom nCA_21 eCA_21))) (.mul (.atom [0, 0, -192, 0, -96,
    0, -12] []) (.atom nCA_12 eCA_12))) (.mul (.atom [0, -24, 0, -6] []) (.pow (.atom nCA_11 eCA_11)
    2))) (.mul (.atom [0, 0, -96, 0, -48, 0, -6] []) (.atom nCA_03 eCA_03))) (.mul (.mul (.atom [0,
    -48, 0, -12] []) (.atom nCA_02 eCA_02)) (.atom nCA_20 eCA_20))) (.mul (.mul (.atom [0, -48, 0,
    -12] []) (.atom nCA_02 eCA_02)) (.atom nCA_11 eCA_11)))

@[tmio M, powerlib_domain] theorem T3_23_val {s : ℝ} (hs : 0 < s) :
    T3_23 s = TV3_23 s := by
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cT3_23_val (by decide +kernel)
  simp only [cT3_23_val, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [CA_02, CA_03, CA_11, CA_12, CA_20, CA_21, Sa2_a2_l0_23, Sa3_l0_l0_23,
    Sl0_l0_l0_l0_l0_23, T3_23, TV3_23]
  linear_combination (1 / 12 : ℝ) * h

/-- The certificate expression of `T3_30_val`. -/
def cT3_30_val : PExpr := (.add (.atom [0, 0, 0, -64, 0, -48, 0, -12, 0, -1] []) (.mul (.atom [-6]
    []) (.atom nTV3_30 eTV3_30)))

@[tmio M, powerlib_domain] theorem T3_30_val {s : ℝ} (hs : 0 < s) :
    T3_30 s = TV3_30 s := by
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cT3_30_val (by decide +kernel)
  simp only [cT3_30_val, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [Sl0_l0_l0_30, T3_30, TV3_30]
  linear_combination (1 / 6 : ℝ) * h

/-- The certificate expression of `T3_31_val`. -/
def cT3_31_val : PExpr := (.add (.add (.mul (.atom [-2] []) (.atom nTV3_31 eTV3_31)) (.mul (.atom
    [0, 0, -32, 0, -16, 0, -2] []) (.atom nCA_20 eCA_20))) (.mul (.atom [0, 0, -16, 0, -8, 0, -1]
    []) (.atom nCA_11 eCA_11)))

@[tmio M, powerlib_domain] theorem T3_31_val {s : ℝ} (hs : 0 < s) :
    T3_31 s = TV3_31 s := by
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cT3_31_val (by decide +kernel)
  simp only [cT3_31_val, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [CA_11, CA_20, Sa2_l0_l0_31, T3_31, TV3_31]
  linear_combination (1 / 2 : ℝ) * h

/-- The certificate expression of `T3_32_val`. -/
def cT3_32_val : PExpr := (.add (.add (.add (.add (.add (.add (.add (.atom [0, 0, 0, 0, 0, 1024, 0,
    1280, 0, 640, 0, 160, 0, 20, 0, 1] []) (.mul (.atom [-12] []) (.atom nTV3_32 eTV3_32))) (.mul
    (.atom [0, 0, -96, 0, -48, 0, -6] []) (.atom nCA_30 eCA_30))) (.mul (.atom [0, 0, -192, 0, -96,
    0, -12] []) (.atom nCA_21 eCA_21))) (.mul (.atom [0, 0, -96, 0, -48, 0, -6] []) (.atom nCA_12
    eCA_12))) (.mul (.mul (.atom [0, -48, 0, -12] []) (.atom nCA_11 eCA_11)) (.atom nCA_20 eCA_20)))
    (.mul (.atom [0, -24, 0, -6] []) (.pow (.atom nCA_11 eCA_11) 2))) (.mul (.mul (.atom [0, -48, 0,
    -12] []) (.atom nCA_02 eCA_02)) (.atom nCA_20 eCA_20)))

@[tmio M, powerlib_domain] theorem T3_32_val {s : ℝ} (hs : 0 < s) :
    T3_32 s = TV3_32 s := by
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cT3_32_val (by decide +kernel)
  simp only [cT3_32_val, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [CA_02, CA_11, CA_12, CA_20, CA_21, CA_30, Sa2_a2_l0_32, Sa3_l0_l0_32,
    Sl0_l0_l0_l0_l0_32, T3_32, TV3_32]
  linear_combination (1 / 12 : ℝ) * h

/-- The certificate expression of `T3_40_val`. -/
def cT3_40_val : PExpr := (.add (.mul (.atom [-2] []) (.atom nTV3_40 eTV3_40)) (.mul (.atom [0, 0,
    -16, 0, -8, 0, -1] []) (.atom nCA_20 eCA_20)))

@[tmio M, powerlib_domain] theorem T3_40_val {s : ℝ} (hs : 0 < s) :
    T3_40 s = TV3_40 s := by
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cT3_40_val (by decide +kernel)
  simp only [cT3_40_val, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [CA_20, Sa2_l0_l0_40, T3_40, TV3_40]
  linear_combination (1 / 2 : ℝ) * h

/-- The certificate expression of `T3_41_val`. -/
def cT3_41_val : PExpr := (.add (.add (.add (.add (.add (.atom [0, 0, 0, 0, 0, 1024, 0, 1280, 0,
    640, 0, 160, 0, 20, 0, 1] []) (.mul (.atom [-24] []) (.atom nTV3_41 eTV3_41))) (.mul (.atom [0,
    0, -384, 0, -192, 0, -24] []) (.atom nCA_30 eCA_30))) (.mul (.atom [0, 0, -192, 0, -96, 0, -12]
    []) (.atom nCA_21 eCA_21))) (.mul (.atom [0, -48, 0, -12] []) (.pow (.atom nCA_20 eCA_20) 2)))
    (.mul (.mul (.atom [0, -96, 0, -24] []) (.atom nCA_11 eCA_11)) (.atom nCA_20 eCA_20)))

@[tmio M, powerlib_domain] theorem T3_41_val {s : ℝ} (hs : 0 < s) :
    T3_41 s = TV3_41 s := by
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cT3_41_val (by decide +kernel)
  simp only [cT3_41_val, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [CA_11, CA_20, CA_21, CA_30, Sa2_a2_l0_41, Sa3_l0_l0_41, Sl0_l0_l0_l0_l0_41, T3_41,
    TV3_41]
  linear_combination (1 / 24 : ℝ) * h

/-- The certificate expression of `T3_50_val`. -/
def cT3_50_val : PExpr := (.add (.add (.add (.atom [0, 0, 0, 0, 0, 1024, 0, 1280, 0, 640, 0, 160, 0,
    20, 0, 1] []) (.mul (.atom [-120] []) (.atom nTV3_50 eTV3_50))) (.mul (.atom [0, 0, -960, 0,
    -480, 0, -60] []) (.atom nCA_30 eCA_30))) (.mul (.atom [0, -240, 0, -60] []) (.pow (.atom nCA_20
    eCA_20) 2)))

@[tmio M, powerlib_domain] theorem T3_50_val {s : ℝ} (hs : 0 < s) :
    T3_50 s = TV3_50 s := by
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cT3_50_val (by decide +kernel)
  simp only [cT3_50_val, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [CA_20, CA_30, Sa2_a2_l0_50, Sa3_l0_l0_50, Sl0_l0_l0_l0_l0_50, T3_50, TV3_50]
  linear_combination (1 / 120 : ℝ) * h


end Bautin
end VSM
end powerlib.GFM.Line
