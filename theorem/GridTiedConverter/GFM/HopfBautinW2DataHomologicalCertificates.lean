import theorem.GridTiedConverter.GFM.HopfBautinW2DataJetCertificates

/-! # The line `w = 2` of the zero-current Hopf boundary, part `HomologicalCertificates`

Part `HomologicalCertificates` of the proof split of
`theorem.GridTiedConverter.GFM.HopfBautinW2Data`. The data are exact rational functions of `s`
(integer numerators over products of powers of `bases`); the certificate modules prove the
identities between them from `Dynamics.PolyCertificate.PExpr` certificate expressions whose value
the kernel evaluates (`PExpr.val_eq_zero`, `decide +kernel`), or by `field_simp` and `ring`.

Source: proof split of `theorem.GridTiedConverter.GFM.HopfBautinW2Data`; the model boundary, the
literature and the complete results are stated in the header of
`theorem.GridTiedConverter.GFM.HopfBautinW2DataManifold`.

Results
* `Hom2_02_eq` … `Hom3_40_eq` (24 theorems; e.g. `Hom2_02_eq`: `Hom2_02 s = 0`)
* `cHom2_03_eq` … `cHom3_40_eq` (23 definitions; e.g. `cHom2_03_eq`: The certificate expression of
  `Hom2_03_eq`.)
* `cjet_c30` — The certificate expression of `jet_c30`.

Scope.
* One proof step of `theorem.GridTiedConverter.GFM.HopfBautinW2Data`; the model boundary is stated
  in `theorem.GridTiedConverter.GFM.HopfBautinW2DataManifold`.
-/

noncomputable section
namespace powerlib.GFM.Line.VSM
namespace BautinW2
open powerlib.Dynamics.PolyCertificate Dynamics.Degenerate.PlanarFocus

@[tmio M, powerlib_domain] theorem Hom2_02_eq {s : ℝ} (hs : 0 < s) :
    Hom2_02 s = 0 := by
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cHom2_02_eq (by decide +kernel)
  simp only [cHom2_02_eq, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [CM1_02, CM1_11, CM2_02, Hom2_02, JA_02, JB_02, T2_02_val hs, TV2_02]
  linear_combination (1 / 1 : ℝ) * h

/-- The certificate expression of `Hom2_03_eq`. -/
def cHom2_03_eq : PExpr := (.add (.add (.add (.add (.add (.add (.add (.mul (.atom [-1] []) (.atom
    nTV2_03 eTV2_03)) (.mul (.atom [6, 4, 2] []) (.atom nJB_03 eJB_03))) (.mul (.atom [6, -4, 2] [])
    (.atom nJA_03 eJA_03))) (.mul (.atom [-2] []) (.atom nCM2_03 eCM2_03))) (.mul (.atom [-1] [])
    (.atom nCM1_12 eCM1_12))) (.mul (.mul (.atom [1] []) (.atom nCM1_11 eCM1_11)) (.atom nJA_02
    eJA_02))) (.mul (.atom [0, 1] []) (.atom nCM1_03 eCM1_03))) (.mul (.mul (.atom [2] []) (.atom
    nCM1_02 eCM1_02)) (.atom nJB_02 eJB_02)))

@[tmio M, powerlib_domain] theorem Hom2_03_eq {s : ℝ} (hs : 0 < s) :
    Hom2_03 s = 0 := by
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cHom2_03_eq (by decide +kernel)
  simp only [cHom2_03_eq, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [CM1_02, CM1_03, CM1_11, CM1_12, CM2_03, Hom2_03, JA_02, JA_03, JB_02, JB_03, T2_03_val
    hs, TV2_03]
  linear_combination (1 / 1 : ℝ) * h

/-- The certificate expression of `Hom2_04_eq`. -/
def cHom2_04_eq : PExpr := (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (.atom [-1]
    []) (.atom nTV2_04 eTV2_04)) (.mul (.atom [6, 4, 2] []) (.atom nJB_04 eJB_04))) (.mul (.atom [6,
    -4, 2] []) (.atom nJA_04 eJA_04))) (.mul (.atom [-2] []) (.atom nCM2_04 eCM2_04))) (.mul (.atom
    [-1] []) (.atom nCM1_13 eCM1_13))) (.mul (.mul (.atom [1] []) (.atom nCM1_12 eCM1_12)) (.atom
    nJA_02 eJA_02))) (.mul (.mul (.atom [1] []) (.atom nCM1_11 eCM1_11)) (.atom nJA_03 eJA_03)))
    (.mul (.atom [0, 1] []) (.atom nCM1_04 eCM1_04))) (.mul (.mul (.atom [3] []) (.atom nCM1_03
    eCM1_03)) (.atom nJB_02 eJB_02))) (.mul (.mul (.atom [2] []) (.atom nCM1_02 eCM1_02)) (.atom
    nJB_03 eJB_03)))

@[tmio M, powerlib_domain] theorem Hom2_04_eq {s : ℝ} (hs : 0 < s) :
    Hom2_04 s = 0 := by
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cHom2_04_eq (by decide +kernel)
  simp only [cHom2_04_eq, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [CM1_02, CM1_03, CM1_04, CM1_11, CM1_12, CM1_13, CM2_04, Hom2_04, JA_02, JA_03, JA_04,
    JB_02, JB_03, JB_04, T2_04_val hs, TV2_04]
  linear_combination (1 / 1 : ℝ) * h

/-- The certificate expression of `Hom2_11_eq`. -/
def cHom2_11_eq : PExpr := (.add (.add (.add (.add (.add (.add (.mul (.atom [-1] []) (.atom nTV2_11
    eTV2_11)) (.mul (.atom [6, 4, 2] []) (.atom nJB_11 eJB_11))) (.mul (.atom [6, -4, 2] []) (.atom
    nJA_11 eJA_11))) (.mul (.atom [-2] []) (.atom nCM2_11 eCM2_11))) (.mul (.atom [-2] []) (.atom
    nCM1_20 eCM1_20))) (.mul (.atom [0, 1] []) (.atom nCM1_11 eCM1_11))) (.mul (.atom [2] []) (.atom
    nCM1_02 eCM1_02)))

@[tmio M, powerlib_domain] theorem Hom2_11_eq {s : ℝ} (hs : 0 < s) :
    Hom2_11 s = 0 := by
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cHom2_11_eq (by decide +kernel)
  simp only [cHom2_11_eq, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [CM1_02, CM1_11, CM1_20, CM2_11, Hom2_11, JA_11, JB_11, T2_11_val hs, TV2_11]
  linear_combination (1 / 1 : ℝ) * h

/-- The certificate expression of `Hom2_12_eq`. -/
def cHom2_12_eq : PExpr := (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (.atom
    [-1] []) (.atom nTV2_12 eTV2_12)) (.mul (.atom [6, 4, 2] []) (.atom nJB_12 eJB_12))) (.mul
    (.atom [6, -4, 2] []) (.atom nJA_12 eJA_12))) (.mul (.atom [-2] []) (.atom nCM2_12 eCM2_12)))
    (.mul (.atom [-2] []) (.atom nCM1_21 eCM1_21))) (.mul (.mul (.atom [2] []) (.atom nCM1_20
    eCM1_20)) (.atom nJA_02 eJA_02))) (.mul (.atom [0, 1] []) (.atom nCM1_12 eCM1_12))) (.mul (.mul
    (.atom [1] []) (.atom nCM1_11 eCM1_11)) (.atom nJB_02 eJB_02))) (.mul (.mul (.atom [1] [])
    (.atom nCM1_11 eCM1_11)) (.atom nJA_11 eJA_11))) (.mul (.atom [3] []) (.atom nCM1_03 eCM1_03)))
    (.mul (.mul (.atom [2] []) (.atom nCM1_02 eCM1_02)) (.atom nJB_11 eJB_11)))

@[tmio M, powerlib_domain] theorem Hom2_12_eq {s : ℝ} (hs : 0 < s) :
    Hom2_12 s = 0 := by
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cHom2_12_eq (by decide +kernel)
  simp only [cHom2_12_eq, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [CM1_02, CM1_03, CM1_11, CM1_12, CM1_20, CM1_21, CM2_12, Hom2_12, JA_02, JA_11, JA_12,
    JB_02, JB_11, JB_12, T2_12_val hs, TV2_12]
  linear_combination (1 / 1 : ℝ) * h

/-- The certificate expression of `Hom2_13_eq`. -/
def cHom2_13_eq : PExpr := (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add
    (.add (.add (.mul (.atom [-1] []) (.atom nTV2_13 eTV2_13)) (.mul (.atom [6, 4, 2] []) (.atom
    nJB_13 eJB_13))) (.mul (.atom [6, -4, 2] []) (.atom nJA_13 eJA_13))) (.mul (.atom [-2] [])
    (.atom nCM2_13 eCM2_13))) (.mul (.atom [-2] []) (.atom nCM1_22 eCM1_22))) (.mul (.mul (.atom [2]
    []) (.atom nCM1_21 eCM1_21)) (.atom nJA_02 eJA_02))) (.mul (.mul (.atom [2] []) (.atom nCM1_20
    eCM1_20)) (.atom nJA_03 eJA_03))) (.mul (.atom [0, 1] []) (.atom nCM1_13 eCM1_13))) (.mul (.mul
    (.atom [2] []) (.atom nCM1_12 eCM1_12)) (.atom nJB_02 eJB_02))) (.mul (.mul (.atom [1] [])
    (.atom nCM1_12 eCM1_12)) (.atom nJA_11 eJA_11))) (.mul (.mul (.atom [1] []) (.atom nCM1_11
    eCM1_11)) (.atom nJB_03 eJB_03))) (.mul (.mul (.atom [1] []) (.atom nCM1_11 eCM1_11)) (.atom
    nJA_12 eJA_12))) (.mul (.atom [4] []) (.atom nCM1_04 eCM1_04))) (.mul (.mul (.atom [3] [])
    (.atom nCM1_03 eCM1_03)) (.atom nJB_11 eJB_11))) (.mul (.mul (.atom [2] []) (.atom nCM1_02
    eCM1_02)) (.atom nJB_12 eJB_12)))

@[tmio M, powerlib_domain] theorem Hom2_13_eq {s : ℝ} (hs : 0 < s) :
    Hom2_13 s = 0 := by
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cHom2_13_eq (by decide +kernel)
  simp only [cHom2_13_eq, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [CM1_02, CM1_03, CM1_04, CM1_11, CM1_12, CM1_13, CM1_20, CM1_21, CM1_22, CM2_13,
    Hom2_13, JA_02, JA_03, JA_11, JA_12, JA_13, JB_02, JB_03, JB_11, JB_12, JB_13, T2_13_val hs,
    TV2_13]
  linear_combination (1 / 1 : ℝ) * h

/-- The certificate expression of `Hom2_20_eq`. -/
def cHom2_20_eq : PExpr := (.add (.add (.add (.add (.add (.mul (.atom [-1] []) (.atom nTV2_20
    eTV2_20)) (.mul (.atom [6, 4, 2] []) (.atom nJB_20 eJB_20))) (.mul (.atom [6, -4, 2] []) (.atom
    nJA_20 eJA_20))) (.mul (.atom [-2] []) (.atom nCM2_20 eCM2_20))) (.mul (.atom [0, 1] []) (.atom
    nCM1_20 eCM1_20))) (.mul (.atom [1] []) (.atom nCM1_11 eCM1_11)))

@[tmio M, powerlib_domain] theorem Hom2_20_eq {s : ℝ} (hs : 0 < s) :
    Hom2_20 s = 0 := by
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cHom2_20_eq (by decide +kernel)
  simp only [cHom2_20_eq, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [CM1_11, CM1_20, CM2_20, Hom2_20, JA_20, JB_20, T2_20_val hs, TV2_20]
  linear_combination (1 / 1 : ℝ) * h

/-- The certificate expression of `Hom2_21_eq`. -/
def cHom2_21_eq : PExpr := (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (.atom
    [-1] []) (.atom nTV2_21 eTV2_21)) (.mul (.atom [6, 4, 2] []) (.atom nJB_21 eJB_21))) (.mul
    (.atom [6, -4, 2] []) (.atom nJA_21 eJA_21))) (.mul (.atom [-2] []) (.atom nCM2_21 eCM2_21)))
    (.mul (.atom [-3] []) (.atom nCM1_30 eCM1_30))) (.mul (.atom [0, 1] []) (.atom nCM1_21
    eCM1_21))) (.mul (.mul (.atom [2] []) (.atom nCM1_20 eCM1_20)) (.atom nJA_11 eJA_11))) (.mul
    (.atom [2] []) (.atom nCM1_12 eCM1_12))) (.mul (.mul (.atom [1] []) (.atom nCM1_11 eCM1_11))
    (.atom nJB_11 eJB_11))) (.mul (.mul (.atom [1] []) (.atom nCM1_11 eCM1_11)) (.atom nJA_20
    eJA_20))) (.mul (.mul (.atom [2] []) (.atom nCM1_02 eCM1_02)) (.atom nJB_20 eJB_20)))

@[tmio M, powerlib_domain] theorem Hom2_21_eq {s : ℝ} (hs : 0 < s) :
    Hom2_21 s = 0 := by
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cHom2_21_eq (by decide +kernel)
  simp only [cHom2_21_eq, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [CM1_02, CM1_11, CM1_12, CM1_20, CM1_21, CM1_30, CM2_21, Hom2_21, JA_11, JA_20, JA_21,
    JB_11, JB_20, JB_21, T2_21_val hs, TV2_21]
  linear_combination (1 / 1 : ℝ) * h

/-- The certificate expression of `Hom2_22_eq`. -/
def cHom2_22_eq : PExpr := (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add
    (.add (.add (.add (.add (.mul (.atom [-1] []) (.atom nTV2_22 eTV2_22)) (.mul (.atom [6, 4, 2]
    []) (.atom nJB_22 eJB_22))) (.mul (.atom [6, -4, 2] []) (.atom nJA_22 eJA_22))) (.mul (.atom
    [-2] []) (.atom nCM2_22 eCM2_22))) (.mul (.atom [-3] []) (.atom nCM1_31 eCM1_31))) (.mul (.mul
    (.atom [3] []) (.atom nCM1_30 eCM1_30)) (.atom nJA_02 eJA_02))) (.mul (.atom [0, 1] []) (.atom
    nCM1_22 eCM1_22))) (.mul (.mul (.atom [1] []) (.atom nCM1_21 eCM1_21)) (.atom nJB_02 eJB_02)))
    (.mul (.mul (.atom [2] []) (.atom nCM1_21 eCM1_21)) (.atom nJA_11 eJA_11))) (.mul (.mul (.atom
    [2] []) (.atom nCM1_20 eCM1_20)) (.atom nJA_12 eJA_12))) (.mul (.atom [3] []) (.atom nCM1_13
    eCM1_13))) (.mul (.mul (.atom [2] []) (.atom nCM1_12 eCM1_12)) (.atom nJB_11 eJB_11))) (.mul
    (.mul (.atom [1] []) (.atom nCM1_12 eCM1_12)) (.atom nJA_20 eJA_20))) (.mul (.mul (.atom [1] [])
    (.atom nCM1_11 eCM1_11)) (.atom nJB_12 eJB_12))) (.mul (.mul (.atom [1] []) (.atom nCM1_11
    eCM1_11)) (.atom nJA_21 eJA_21))) (.mul (.mul (.atom [3] []) (.atom nCM1_03 eCM1_03)) (.atom
    nJB_20 eJB_20))) (.mul (.mul (.atom [2] []) (.atom nCM1_02 eCM1_02)) (.atom nJB_21 eJB_21)))

@[tmio M, powerlib_domain] theorem Hom2_22_eq {s : ℝ} (hs : 0 < s) :
    Hom2_22 s = 0 := by
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cHom2_22_eq (by decide +kernel)
  simp only [cHom2_22_eq, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [CM1_02, CM1_03, CM1_11, CM1_12, CM1_13, CM1_20, CM1_21, CM1_22, CM1_30, CM1_31, CM2_22,
    Hom2_22, JA_02, JA_11, JA_12, JA_20, JA_21, JA_22, JB_02, JB_11, JB_12, JB_20, JB_21, JB_22,
    T2_22_val hs, TV2_22]
  linear_combination (1 / 1 : ℝ) * h

/-- The certificate expression of `Hom2_30_eq`. -/
def cHom2_30_eq : PExpr := (.add (.add (.add (.add (.add (.add (.add (.mul (.atom [-1] []) (.atom
    nTV2_30 eTV2_30)) (.mul (.atom [6, 4, 2] []) (.atom nJB_30 eJB_30))) (.mul (.atom [6, -4, 2] [])
    (.atom nJA_30 eJA_30))) (.mul (.atom [-2] []) (.atom nCM2_30 eCM2_30))) (.mul (.atom [0, 1] [])
    (.atom nCM1_30 eCM1_30))) (.mul (.atom [1] []) (.atom nCM1_21 eCM1_21))) (.mul (.mul (.atom [2]
    []) (.atom nCM1_20 eCM1_20)) (.atom nJA_20 eJA_20))) (.mul (.mul (.atom [1] []) (.atom nCM1_11
    eCM1_11)) (.atom nJB_20 eJB_20)))

@[tmio M, powerlib_domain] theorem Hom2_30_eq {s : ℝ} (hs : 0 < s) :
    Hom2_30 s = 0 := by
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cHom2_30_eq (by decide +kernel)
  simp only [cHom2_30_eq, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [CM1_11, CM1_20, CM1_21, CM1_30, CM2_30, Hom2_30, JA_20, JA_30, JB_20, JB_30, T2_30_val
    hs, TV2_30]
  linear_combination (1 / 1 : ℝ) * h

/-- The certificate expression of `Hom2_31_eq`. -/
def cHom2_31_eq : PExpr := (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add
    (.add (.add (.mul (.atom [-1] []) (.atom nTV2_31 eTV2_31)) (.mul (.atom [6, 4, 2] []) (.atom
    nJB_31 eJB_31))) (.mul (.atom [6, -4, 2] []) (.atom nJA_31 eJA_31))) (.mul (.atom [-2] [])
    (.atom nCM2_31 eCM2_31))) (.mul (.atom [-4] []) (.atom nCM1_40 eCM1_40))) (.mul (.atom [0, 1]
    []) (.atom nCM1_31 eCM1_31))) (.mul (.mul (.atom [3] []) (.atom nCM1_30 eCM1_30)) (.atom nJA_11
    eJA_11))) (.mul (.atom [2] []) (.atom nCM1_22 eCM1_22))) (.mul (.mul (.atom [1] []) (.atom
    nCM1_21 eCM1_21)) (.atom nJB_11 eJB_11))) (.mul (.mul (.atom [2] []) (.atom nCM1_21 eCM1_21))
    (.atom nJA_20 eJA_20))) (.mul (.mul (.atom [2] []) (.atom nCM1_20 eCM1_20)) (.atom nJA_21
    eJA_21))) (.mul (.mul (.atom [2] []) (.atom nCM1_12 eCM1_12)) (.atom nJB_20 eJB_20))) (.mul
    (.mul (.atom [1] []) (.atom nCM1_11 eCM1_11)) (.atom nJB_21 eJB_21))) (.mul (.mul (.atom [1] [])
    (.atom nCM1_11 eCM1_11)) (.atom nJA_30 eJA_30))) (.mul (.mul (.atom [2] []) (.atom nCM1_02
    eCM1_02)) (.atom nJB_30 eJB_30)))

@[tmio M, powerlib_domain] theorem Hom2_31_eq {s : ℝ} (hs : 0 < s) :
    Hom2_31 s = 0 := by
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cHom2_31_eq (by decide +kernel)
  simp only [cHom2_31_eq, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [CM1_02, CM1_11, CM1_12, CM1_20, CM1_21, CM1_22, CM1_30, CM1_31, CM1_40, CM2_31,
    Hom2_31, JA_11, JA_20, JA_21, JA_30, JA_31, JB_11, JB_20, JB_21, JB_30, JB_31, T2_31_val hs,
    TV2_31]
  linear_combination (1 / 1 : ℝ) * h

/-- The certificate expression of `Hom2_40_eq`. -/
def cHom2_40_eq : PExpr := (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (.atom [-1]
    []) (.atom nTV2_40 eTV2_40)) (.mul (.atom [6, 4, 2] []) (.atom nJB_40 eJB_40))) (.mul (.atom [6,
    -4, 2] []) (.atom nJA_40 eJA_40))) (.mul (.atom [-2] []) (.atom nCM2_40 eCM2_40))) (.mul (.atom
    [0, 1] []) (.atom nCM1_40 eCM1_40))) (.mul (.atom [1] []) (.atom nCM1_31 eCM1_31))) (.mul (.mul
    (.atom [3] []) (.atom nCM1_30 eCM1_30)) (.atom nJA_20 eJA_20))) (.mul (.mul (.atom [1] [])
    (.atom nCM1_21 eCM1_21)) (.atom nJB_20 eJB_20))) (.mul (.mul (.atom [2] []) (.atom nCM1_20
    eCM1_20)) (.atom nJA_30 eJA_30))) (.mul (.mul (.atom [1] []) (.atom nCM1_11 eCM1_11)) (.atom
    nJB_30 eJB_30)))

@[tmio M, powerlib_domain] theorem Hom2_40_eq {s : ℝ} (hs : 0 < s) :
    Hom2_40 s = 0 := by
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cHom2_40_eq (by decide +kernel)
  simp only [cHom2_40_eq, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [CM1_11, CM1_20, CM1_21, CM1_30, CM1_31, CM1_40, CM2_40, Hom2_40, JA_20, JA_30, JA_40,
    JB_20, JB_30, JB_40, T2_40_val hs, TV2_40]
  linear_combination (1 / 1 : ℝ) * h

/-- The certificate expression of `Hom3_02_eq`. -/
def cHom3_02_eq : PExpr := (.add (.add (.add (.add (.mul (.atom [-3, 5, 1, 1] []) (.atom nJB_02
    eJB_02)) (.mul (.atom [3, 5, -1, 1] []) (.atom nJA_02 eJA_02))) (.mul (.atom [-1] []) (.atom
    nCM2_11 eCM2_11))) (.mul (.mul (.atom [-1] []) (.atom nA11 eA11)) (.atom nCM2_02 eCM2_02)))
    (.mul (.mul (.atom [-1] []) (.atom nA10 eA10)) (.atom nCM1_02 eCM1_02)))

@[tmio M, powerlib_domain] theorem Hom3_02_eq {s : ℝ} (hs : 0 < s) :
    Hom3_02 s = 0 := by
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cHom3_02_eq (by decide +kernel)
  simp only [cHom3_02_eq, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [A10, A11, CM1_02, CM2_02, CM2_11, Hom3_02, JA_02, JB_02, T3_02]
  linear_combination (1 / 1 : ℝ) * h

/-- The certificate expression of `Hom3_03_eq`. -/
def cHom3_03_eq : PExpr := (.add (.add (.add (.add (.add (.add (.add (.mul (.atom [-1] []) (.atom
    nTV3_03 eTV3_03)) (.mul (.atom [-3, 5, 1, 1] []) (.atom nJB_03 eJB_03))) (.mul (.atom [3, 5, -1,
    1] []) (.atom nJA_03 eJA_03))) (.mul (.atom [-1] []) (.atom nCM2_12 eCM2_12))) (.mul (.mul
    (.atom [1] []) (.atom nCM2_11 eCM2_11)) (.atom nJA_02 eJA_02))) (.mul (.mul (.atom [2] [])
    (.atom nCM2_02 eCM2_02)) (.atom nJB_02 eJB_02))) (.mul (.mul (.atom [-1] []) (.atom nA11 eA11))
    (.atom nCM2_03 eCM2_03))) (.mul (.mul (.atom [-1] []) (.atom nA10 eA10)) (.atom nCM1_03
    eCM1_03)))

@[tmio M, powerlib_domain] theorem Hom3_03_eq {s : ℝ} (hs : 0 < s) :
    Hom3_03 s = 0 := by
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cHom3_03_eq (by decide +kernel)
  simp only [cHom3_03_eq, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [A10, A11, CM1_03, CM2_02, CM2_03, CM2_11, CM2_12, Hom3_03, JA_02, JA_03, JB_02, JB_03,
    T3_03_val hs, TV3_03]
  linear_combination (1 / 1 : ℝ) * h

/-- The certificate expression of `Hom3_04_eq`. -/
def cHom3_04_eq : PExpr := (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (.atom [-1]
    []) (.atom nTV3_04 eTV3_04)) (.mul (.atom [-3, 5, 1, 1] []) (.atom nJB_04 eJB_04))) (.mul (.atom
    [3, 5, -1, 1] []) (.atom nJA_04 eJA_04))) (.mul (.atom [-1] []) (.atom nCM2_13 eCM2_13))) (.mul
    (.mul (.atom [1] []) (.atom nCM2_12 eCM2_12)) (.atom nJA_02 eJA_02))) (.mul (.mul (.atom [1] [])
    (.atom nCM2_11 eCM2_11)) (.atom nJA_03 eJA_03))) (.mul (.mul (.atom [3] []) (.atom nCM2_03
    eCM2_03)) (.atom nJB_02 eJB_02))) (.mul (.mul (.atom [2] []) (.atom nCM2_02 eCM2_02)) (.atom
    nJB_03 eJB_03))) (.mul (.mul (.atom [-1] []) (.atom nA11 eA11)) (.atom nCM2_04 eCM2_04))) (.mul
    (.mul (.atom [-1] []) (.atom nA10 eA10)) (.atom nCM1_04 eCM1_04)))

@[tmio M, powerlib_domain] theorem Hom3_04_eq {s : ℝ} (hs : 0 < s) :
    Hom3_04 s = 0 := by
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cHom3_04_eq (by decide +kernel)
  simp only [cHom3_04_eq, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [A10, A11, CM1_04, CM2_02, CM2_03, CM2_04, CM2_11, CM2_12, CM2_13, Hom3_04, JA_02,
    JA_03, JA_04, JB_02, JB_03, JB_04, T3_04_val hs, TV3_04]
  linear_combination (1 / 1 : ℝ) * h

/-- The certificate expression of `Hom3_11_eq`. -/
def cHom3_11_eq : PExpr := (.add (.add (.add (.add (.add (.mul (.atom [-3, 5, 1, 1] []) (.atom
    nJB_11 eJB_11)) (.mul (.atom [3, 5, -1, 1] []) (.atom nJA_11 eJA_11))) (.mul (.atom [-2] [])
    (.atom nCM2_20 eCM2_20))) (.mul (.atom [2] []) (.atom nCM2_02 eCM2_02))) (.mul (.mul (.atom [-1]
    []) (.atom nA11 eA11)) (.atom nCM2_11 eCM2_11))) (.mul (.mul (.atom [-1] []) (.atom nA10 eA10))
    (.atom nCM1_11 eCM1_11)))

@[tmio M, powerlib_domain] theorem Hom3_11_eq {s : ℝ} (hs : 0 < s) :
    Hom3_11 s = 0 := by
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cHom3_11_eq (by decide +kernel)
  simp only [cHom3_11_eq, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [A10, A11, CM1_11, CM2_02, CM2_11, CM2_20, Hom3_11, JA_11, JB_11, T3_11]
  linear_combination (1 / 1 : ℝ) * h

/-- The certificate expression of `Hom3_12_eq`. -/
def cHom3_12_eq : PExpr := (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (.atom
    [-1] []) (.atom nTV3_12 eTV3_12)) (.mul (.atom [-3, 5, 1, 1] []) (.atom nJB_12 eJB_12))) (.mul
    (.atom [3, 5, -1, 1] []) (.atom nJA_12 eJA_12))) (.mul (.atom [-2] []) (.atom nCM2_21 eCM2_21)))
    (.mul (.mul (.atom [2] []) (.atom nCM2_20 eCM2_20)) (.atom nJA_02 eJA_02))) (.mul (.mul (.atom
    [1] []) (.atom nCM2_11 eCM2_11)) (.atom nJB_02 eJB_02))) (.mul (.mul (.atom [1] []) (.atom
    nCM2_11 eCM2_11)) (.atom nJA_11 eJA_11))) (.mul (.atom [3] []) (.atom nCM2_03 eCM2_03))) (.mul
    (.mul (.atom [2] []) (.atom nCM2_02 eCM2_02)) (.atom nJB_11 eJB_11))) (.mul (.mul (.atom [-1]
    []) (.atom nA11 eA11)) (.atom nCM2_12 eCM2_12))) (.mul (.mul (.atom [-1] []) (.atom nA10 eA10))
    (.atom nCM1_12 eCM1_12)))

@[tmio M, powerlib_domain] theorem Hom3_12_eq {s : ℝ} (hs : 0 < s) :
    Hom3_12 s = 0 := by
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cHom3_12_eq (by decide +kernel)
  simp only [cHom3_12_eq, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [A10, A11, CM1_12, CM2_02, CM2_03, CM2_11, CM2_12, CM2_20, CM2_21, Hom3_12, JA_02,
    JA_11, JA_12, JB_02, JB_11, JB_12, T3_12_val hs, TV3_12]
  linear_combination (1 / 1 : ℝ) * h

/-- The certificate expression of `Hom3_13_eq`. -/
def cHom3_13_eq : PExpr := (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add
    (.add (.add (.mul (.atom [-1] []) (.atom nTV3_13 eTV3_13)) (.mul (.atom [-3, 5, 1, 1] []) (.atom
    nJB_13 eJB_13))) (.mul (.atom [3, 5, -1, 1] []) (.atom nJA_13 eJA_13))) (.mul (.atom [-2] [])
    (.atom nCM2_22 eCM2_22))) (.mul (.mul (.atom [2] []) (.atom nCM2_21 eCM2_21)) (.atom nJA_02
    eJA_02))) (.mul (.mul (.atom [2] []) (.atom nCM2_20 eCM2_20)) (.atom nJA_03 eJA_03))) (.mul
    (.mul (.atom [2] []) (.atom nCM2_12 eCM2_12)) (.atom nJB_02 eJB_02))) (.mul (.mul (.atom [1] [])
    (.atom nCM2_12 eCM2_12)) (.atom nJA_11 eJA_11))) (.mul (.mul (.atom [1] []) (.atom nCM2_11
    eCM2_11)) (.atom nJB_03 eJB_03))) (.mul (.mul (.atom [1] []) (.atom nCM2_11 eCM2_11)) (.atom
    nJA_12 eJA_12))) (.mul (.atom [4] []) (.atom nCM2_04 eCM2_04))) (.mul (.mul (.atom [3] [])
    (.atom nCM2_03 eCM2_03)) (.atom nJB_11 eJB_11))) (.mul (.mul (.atom [2] []) (.atom nCM2_02
    eCM2_02)) (.atom nJB_12 eJB_12))) (.mul (.mul (.atom [-1] []) (.atom nA11 eA11)) (.atom nCM2_13
    eCM2_13))) (.mul (.mul (.atom [-1] []) (.atom nA10 eA10)) (.atom nCM1_13 eCM1_13)))

@[tmio M, powerlib_domain] theorem Hom3_13_eq {s : ℝ} (hs : 0 < s) :
    Hom3_13 s = 0 := by
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cHom3_13_eq (by decide +kernel)
  simp only [cHom3_13_eq, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [A10, A11, CM1_13, CM2_02, CM2_03, CM2_04, CM2_11, CM2_12, CM2_13, CM2_20, CM2_21,
    CM2_22, Hom3_13, JA_02, JA_03, JA_11, JA_12, JA_13, JB_02, JB_03, JB_11, JB_12, JB_13, T3_13_val
    hs, TV3_13]
  linear_combination (1 / 1 : ℝ) * h

/-- The certificate expression of `Hom3_20_eq`. -/
def cHom3_20_eq : PExpr := (.add (.add (.add (.add (.mul (.atom [-3, 5, 1, 1] []) (.atom nJB_20
    eJB_20)) (.mul (.atom [3, 5, -1, 1] []) (.atom nJA_20 eJA_20))) (.mul (.atom [1] []) (.atom
    nCM2_11 eCM2_11))) (.mul (.mul (.atom [-1] []) (.atom nA11 eA11)) (.atom nCM2_20 eCM2_20)))
    (.mul (.mul (.atom [-1] []) (.atom nA10 eA10)) (.atom nCM1_20 eCM1_20)))

@[tmio M, powerlib_domain] theorem Hom3_20_eq {s : ℝ} (hs : 0 < s) :
    Hom3_20 s = 0 := by
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cHom3_20_eq (by decide +kernel)
  simp only [cHom3_20_eq, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [A10, A11, CM1_20, CM2_11, CM2_20, Hom3_20, JA_20, JB_20, T3_20]
  linear_combination (1 / 1 : ℝ) * h

/-- The certificate expression of `Hom3_21_eq`. -/
def cHom3_21_eq : PExpr := (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (.atom
    [-1] []) (.atom nTV3_21 eTV3_21)) (.mul (.atom [-3, 5, 1, 1] []) (.atom nJB_21 eJB_21))) (.mul
    (.atom [3, 5, -1, 1] []) (.atom nJA_21 eJA_21))) (.mul (.atom [-3] []) (.atom nCM2_30 eCM2_30)))
    (.mul (.mul (.atom [2] []) (.atom nCM2_20 eCM2_20)) (.atom nJA_11 eJA_11))) (.mul (.atom [2] [])
    (.atom nCM2_12 eCM2_12))) (.mul (.mul (.atom [1] []) (.atom nCM2_11 eCM2_11)) (.atom nJB_11
    eJB_11))) (.mul (.mul (.atom [1] []) (.atom nCM2_11 eCM2_11)) (.atom nJA_20 eJA_20))) (.mul
    (.mul (.atom [2] []) (.atom nCM2_02 eCM2_02)) (.atom nJB_20 eJB_20))) (.mul (.mul (.atom [-1]
    []) (.atom nA11 eA11)) (.atom nCM2_21 eCM2_21))) (.mul (.mul (.atom [-1] []) (.atom nA10 eA10))
    (.atom nCM1_21 eCM1_21)))

@[tmio M, powerlib_domain] theorem Hom3_21_eq {s : ℝ} (hs : 0 < s) :
    Hom3_21 s = 0 := by
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cHom3_21_eq (by decide +kernel)
  simp only [cHom3_21_eq, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [A10, A11, CM1_21, CM2_02, CM2_11, CM2_12, CM2_20, CM2_21, CM2_30, Hom3_21, JA_11,
    JA_20, JA_21, JB_11, JB_20, JB_21, T3_21_val hs, TV3_21]
  linear_combination (1 / 1 : ℝ) * h

/-- The certificate expression of `Hom3_22_eq`. -/
def cHom3_22_eq : PExpr := (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add
    (.add (.add (.add (.add (.mul (.atom [-1] []) (.atom nTV3_22 eTV3_22)) (.mul (.atom [-3, 5, 1,
    1] []) (.atom nJB_22 eJB_22))) (.mul (.atom [3, 5, -1, 1] []) (.atom nJA_22 eJA_22))) (.mul
    (.atom [-3] []) (.atom nCM2_31 eCM2_31))) (.mul (.mul (.atom [3] []) (.atom nCM2_30 eCM2_30))
    (.atom nJA_02 eJA_02))) (.mul (.mul (.atom [1] []) (.atom nCM2_21 eCM2_21)) (.atom nJB_02
    eJB_02))) (.mul (.mul (.atom [2] []) (.atom nCM2_21 eCM2_21)) (.atom nJA_11 eJA_11))) (.mul
    (.mul (.atom [2] []) (.atom nCM2_20 eCM2_20)) (.atom nJA_12 eJA_12))) (.mul (.atom [3] [])
    (.atom nCM2_13 eCM2_13))) (.mul (.mul (.atom [2] []) (.atom nCM2_12 eCM2_12)) (.atom nJB_11
    eJB_11))) (.mul (.mul (.atom [1] []) (.atom nCM2_12 eCM2_12)) (.atom nJA_20 eJA_20))) (.mul
    (.mul (.atom [1] []) (.atom nCM2_11 eCM2_11)) (.atom nJB_12 eJB_12))) (.mul (.mul (.atom [1] [])
    (.atom nCM2_11 eCM2_11)) (.atom nJA_21 eJA_21))) (.mul (.mul (.atom [3] []) (.atom nCM2_03
    eCM2_03)) (.atom nJB_20 eJB_20))) (.mul (.mul (.atom [2] []) (.atom nCM2_02 eCM2_02)) (.atom
    nJB_21 eJB_21))) (.mul (.mul (.atom [-1] []) (.atom nA11 eA11)) (.atom nCM2_22 eCM2_22))) (.mul
    (.mul (.atom [-1] []) (.atom nA10 eA10)) (.atom nCM1_22 eCM1_22)))

@[tmio M, powerlib_domain] theorem Hom3_22_eq {s : ℝ} (hs : 0 < s) :
    Hom3_22 s = 0 := by
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cHom3_22_eq (by decide +kernel)
  simp only [cHom3_22_eq, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [A10, A11, CM1_22, CM2_02, CM2_03, CM2_11, CM2_12, CM2_13, CM2_20, CM2_21, CM2_22,
    CM2_30, CM2_31, Hom3_22, JA_02, JA_11, JA_12, JA_20, JA_21, JA_22, JB_02, JB_11, JB_12, JB_20,
    JB_21, JB_22, T3_22_val hs, TV3_22]
  linear_combination (1 / 1 : ℝ) * h

/-- The certificate expression of `Hom3_30_eq`. -/
def cHom3_30_eq : PExpr := (.add (.add (.add (.add (.add (.add (.add (.mul (.atom [-1] []) (.atom
    nTV3_30 eTV3_30)) (.mul (.atom [-3, 5, 1, 1] []) (.atom nJB_30 eJB_30))) (.mul (.atom [3, 5, -1,
    1] []) (.atom nJA_30 eJA_30))) (.mul (.atom [1] []) (.atom nCM2_21 eCM2_21))) (.mul (.mul (.atom
    [2] []) (.atom nCM2_20 eCM2_20)) (.atom nJA_20 eJA_20))) (.mul (.mul (.atom [1] []) (.atom
    nCM2_11 eCM2_11)) (.atom nJB_20 eJB_20))) (.mul (.mul (.atom [-1] []) (.atom nA11 eA11)) (.atom
    nCM2_30 eCM2_30))) (.mul (.mul (.atom [-1] []) (.atom nA10 eA10)) (.atom nCM1_30 eCM1_30)))

@[tmio M, powerlib_domain] theorem Hom3_30_eq {s : ℝ} (hs : 0 < s) :
    Hom3_30 s = 0 := by
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cHom3_30_eq (by decide +kernel)
  simp only [cHom3_30_eq, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [A10, A11, CM1_30, CM2_11, CM2_20, CM2_21, CM2_30, Hom3_30, JA_20, JA_30, JB_20, JB_30,
    T3_30_val hs, TV3_30]
  linear_combination (1 / 1 : ℝ) * h

/-- The certificate expression of `Hom3_31_eq`. -/
def cHom3_31_eq : PExpr := (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add
    (.add (.add (.mul (.atom [-1] []) (.atom nTV3_31 eTV3_31)) (.mul (.atom [-3, 5, 1, 1] []) (.atom
    nJB_31 eJB_31))) (.mul (.atom [3, 5, -1, 1] []) (.atom nJA_31 eJA_31))) (.mul (.atom [-4] [])
    (.atom nCM2_40 eCM2_40))) (.mul (.mul (.atom [3] []) (.atom nCM2_30 eCM2_30)) (.atom nJA_11
    eJA_11))) (.mul (.atom [2] []) (.atom nCM2_22 eCM2_22))) (.mul (.mul (.atom [1] []) (.atom
    nCM2_21 eCM2_21)) (.atom nJB_11 eJB_11))) (.mul (.mul (.atom [2] []) (.atom nCM2_21 eCM2_21))
    (.atom nJA_20 eJA_20))) (.mul (.mul (.atom [2] []) (.atom nCM2_20 eCM2_20)) (.atom nJA_21
    eJA_21))) (.mul (.mul (.atom [2] []) (.atom nCM2_12 eCM2_12)) (.atom nJB_20 eJB_20))) (.mul
    (.mul (.atom [1] []) (.atom nCM2_11 eCM2_11)) (.atom nJB_21 eJB_21))) (.mul (.mul (.atom [1] [])
    (.atom nCM2_11 eCM2_11)) (.atom nJA_30 eJA_30))) (.mul (.mul (.atom [2] []) (.atom nCM2_02
    eCM2_02)) (.atom nJB_30 eJB_30))) (.mul (.mul (.atom [-1] []) (.atom nA11 eA11)) (.atom nCM2_31
    eCM2_31))) (.mul (.mul (.atom [-1] []) (.atom nA10 eA10)) (.atom nCM1_31 eCM1_31)))

@[tmio M, powerlib_domain] theorem Hom3_31_eq {s : ℝ} (hs : 0 < s) :
    Hom3_31 s = 0 := by
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cHom3_31_eq (by decide +kernel)
  simp only [cHom3_31_eq, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [A10, A11, CM1_31, CM2_02, CM2_11, CM2_12, CM2_20, CM2_21, CM2_22, CM2_30, CM2_31,
    CM2_40, Hom3_31, JA_11, JA_20, JA_21, JA_30, JA_31, JB_11, JB_20, JB_21, JB_30, JB_31, T3_31_val
    hs, TV3_31]
  linear_combination (1 / 1 : ℝ) * h

/-- The certificate expression of `Hom3_40_eq`. -/
def cHom3_40_eq : PExpr := (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (.atom [-1]
    []) (.atom nTV3_40 eTV3_40)) (.mul (.atom [-3, 5, 1, 1] []) (.atom nJB_40 eJB_40))) (.mul (.atom
    [3, 5, -1, 1] []) (.atom nJA_40 eJA_40))) (.mul (.atom [1] []) (.atom nCM2_31 eCM2_31))) (.mul
    (.mul (.atom [3] []) (.atom nCM2_30 eCM2_30)) (.atom nJA_20 eJA_20))) (.mul (.mul (.atom [1] [])
    (.atom nCM2_21 eCM2_21)) (.atom nJB_20 eJB_20))) (.mul (.mul (.atom [2] []) (.atom nCM2_20
    eCM2_20)) (.atom nJA_30 eJA_30))) (.mul (.mul (.atom [1] []) (.atom nCM2_11 eCM2_11)) (.atom
    nJB_30 eJB_30))) (.mul (.mul (.atom [-1] []) (.atom nA11 eA11)) (.atom nCM2_40 eCM2_40))) (.mul
    (.mul (.atom [-1] []) (.atom nA10 eA10)) (.atom nCM1_40 eCM1_40)))

@[tmio M, powerlib_domain] theorem Hom3_40_eq {s : ℝ} (hs : 0 < s) :
    Hom3_40 s = 0 := by
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cHom3_40_eq (by decide +kernel)
  simp only [cHom3_40_eq, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [A10, A11, CM1_40, CM2_11, CM2_20, CM2_21, CM2_30, CM2_31, CM2_40, Hom3_40, JA_20,
    JA_30, JA_40, JB_20, JB_30, JB_40, T3_40_val hs, TV3_40]
  linear_combination (1 / 1 : ℝ) * h

/-- The certificate expression of `jet_c30`. -/
def cjet_c30 : PExpr := (.add (.add (.add (.mul (.atom [-3] []) (.atom nLY_c30 eLY_c30)) (.mul
    (.atom [2] []) (.atom nJB_20 eJB_20))) (.mul (.atom [4] []) (.atom nJB_02 eJB_02))) (.mul (.atom
    [2] []) (.atom nJA_11 eJA_11)))


end BautinW2
end VSM
end powerlib.GFM.Line
