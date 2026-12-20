import theorem.GridTiedConverter.GFM.HopfBautinW3DataTruncationCertificates

/-! # The line `w = 3` of the zero-current Hopf boundary, part `HomologicalCertificates`

Part `HomologicalCertificates` of the proof split of
`theorem.GridTiedConverter.GFM.HopfBautinW3Data`. The data are exact rational functions of `s`
(integer numerators over products of powers of `bases`); the certificate modules prove the
identities between them from `Dynamics.PolyCertificate.PExpr` certificate expressions whose value
the kernel evaluates (`PExpr.val_eq_zero`, `decide +kernel`), or by `field_simp` and `ring`.

Source: proof split of `theorem.GridTiedConverter.GFM.HopfBautinW3Data`; the model boundary, the
literature and the complete results are stated in the header of
`theorem.GridTiedConverter.GFM.HopfBautinW3DataManifold`.

Results
* `cJA_20_eq` … `cJA_05_eq` (18 definitions; e.g. `cJA_20_eq`: The certificate expression of
  `JA_20_eq`.)
* `JA_20_eq` … `JA_05_eq` (18 theorems; e.g. `JA_20_eq`:
  `JA_20 s = PV0_1 s * T1_20 s + PV0_2 s * T2_20 s + PV0_3 s * T3_20 s`)
* `cJB_20_eq` … `cJB_05_eq` (18 definitions; e.g. `cJB_20_eq`: The certificate expression of
  `JB_20_eq`.)
* `JB_20_eq` … `JB_05_eq` (18 theorems; e.g. `JB_20_eq`:
  `JB_20 s = PV1_1 s * T1_20 s + PV1_2 s * T2_20 s + PV1_3 s * T3_20 s`)
* `cHom2_02_eq` … `cHom3_40_eq` (24 definitions; e.g. `cHom2_02_eq`: The certificate expression of
  `Hom2_02_eq`.)
* `Hom2_02_eq` … `Hom3_40_eq` (24 theorems; e.g. `Hom2_02_eq`: `Hom2_02 s = 0`)

Scope.
* One proof step of `theorem.GridTiedConverter.GFM.HopfBautinW3Data`; the model boundary is stated
  in `theorem.GridTiedConverter.GFM.HopfBautinW3DataManifold`.
-/

noncomputable section
namespace powerlib.GFM.Line.VSM
namespace BautinW3
open powerlib.Dynamics.PolyCertificate Dynamics.Degenerate.PlanarFocus

/-- The certificate expression of `JA_20_eq`. -/
def cJA_20_eq : PExpr := (.add (.add (.mul (.mul (.atom [-1] []) (.atom nPV0_2 ePV0_2)) (.atom
    nTV2_20 eTV2_20)) (.mul (.mul (.atom [-1] []) (.atom nPV0_1 ePV0_1)) (.atom nTV1_20 eTV1_20)))
    (.mul (.atom [1] []) (.atom nJA_20 eJA_20)))

@[tmio M, powerlib_domain] theorem JA_20_eq {s : ℝ} (hs : 0 < s) :
    JA_20 s = PV0_1 s * T1_20 s + PV0_2 s * T2_20 s + PV0_3 s * T3_20 s := by
  rw [T1_20_val hs, T2_20_val hs]
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cJA_20_eq (by decide +kernel)
  simp only [cJA_20_eq, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [JA_20, PV0_1, PV0_2, T3_20, TV1_20, TV2_20]
  linear_combination (1 / 1 : ℝ) * h

/-- The certificate expression of `JB_20_eq`. -/
def cJB_20_eq : PExpr := (.add (.add (.mul (.mul (.atom [-1] []) (.atom nPV1_2 ePV1_2)) (.atom
    nTV2_20 eTV2_20)) (.mul (.mul (.atom [-1] []) (.atom nPV1_1 ePV1_1)) (.atom nTV1_20 eTV1_20)))
    (.mul (.atom [1] []) (.atom nJB_20 eJB_20)))

@[tmio M, powerlib_domain] theorem JB_20_eq {s : ℝ} (hs : 0 < s) :
    JB_20 s = PV1_1 s * T1_20 s + PV1_2 s * T2_20 s + PV1_3 s * T3_20 s := by
  rw [T1_20_val hs, T2_20_val hs]
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cJB_20_eq (by decide +kernel)
  simp only [cJB_20_eq, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [JB_20, PV1_1, PV1_2, T3_20, TV1_20, TV2_20]
  linear_combination (1 / 1 : ℝ) * h

/-- The certificate expression of `JA_11_eq`. -/
def cJA_11_eq : PExpr := (.add (.add (.mul (.mul (.atom [-1] []) (.atom nPV0_2 ePV0_2)) (.atom
    nTV2_11 eTV2_11)) (.mul (.mul (.atom [-1] []) (.atom nPV0_1 ePV0_1)) (.atom nTV1_11 eTV1_11)))
    (.mul (.atom [1] []) (.atom nJA_11 eJA_11)))

@[tmio M, powerlib_domain] theorem JA_11_eq {s : ℝ} (hs : 0 < s) :
    JA_11 s = PV0_1 s * T1_11 s + PV0_2 s * T2_11 s + PV0_3 s * T3_11 s := by
  rw [T1_11_val hs, T2_11_val hs]
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cJA_11_eq (by decide +kernel)
  simp only [cJA_11_eq, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [JA_11, PV0_1, PV0_2, T3_11, TV1_11, TV2_11]
  linear_combination (1 / 1 : ℝ) * h

/-- The certificate expression of `JB_11_eq`. -/
def cJB_11_eq : PExpr := (.add (.add (.mul (.mul (.atom [-1] []) (.atom nPV1_2 ePV1_2)) (.atom
    nTV2_11 eTV2_11)) (.mul (.mul (.atom [-1] []) (.atom nPV1_1 ePV1_1)) (.atom nTV1_11 eTV1_11)))
    (.mul (.atom [1] []) (.atom nJB_11 eJB_11)))

@[tmio M, powerlib_domain] theorem JB_11_eq {s : ℝ} (hs : 0 < s) :
    JB_11 s = PV1_1 s * T1_11 s + PV1_2 s * T2_11 s + PV1_3 s * T3_11 s := by
  rw [T1_11_val hs, T2_11_val hs]
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cJB_11_eq (by decide +kernel)
  simp only [cJB_11_eq, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [JB_11, PV1_1, PV1_2, T3_11, TV1_11, TV2_11]
  linear_combination (1 / 1 : ℝ) * h

/-- The certificate expression of `JA_02_eq`. -/
def cJA_02_eq : PExpr := (.add (.add (.mul (.mul (.atom [-1] []) (.atom nPV0_2 ePV0_2)) (.atom
    nTV2_02 eTV2_02)) (.mul (.mul (.atom [-1] []) (.atom nPV0_1 ePV0_1)) (.atom nTV1_02 eTV1_02)))
    (.mul (.atom [1] []) (.atom nJA_02 eJA_02)))

@[tmio M, powerlib_domain] theorem JA_02_eq {s : ℝ} (hs : 0 < s) :
    JA_02 s = PV0_1 s * T1_02 s + PV0_2 s * T2_02 s + PV0_3 s * T3_02 s := by
  rw [T1_02_val hs, T2_02_val hs]
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cJA_02_eq (by decide +kernel)
  simp only [cJA_02_eq, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [JA_02, PV0_1, PV0_2, T3_02, TV1_02, TV2_02]
  linear_combination (1 / 1 : ℝ) * h

/-- The certificate expression of `JB_02_eq`. -/
def cJB_02_eq : PExpr := (.add (.add (.mul (.mul (.atom [-1] []) (.atom nPV1_2 ePV1_2)) (.atom
    nTV2_02 eTV2_02)) (.mul (.mul (.atom [-1] []) (.atom nPV1_1 ePV1_1)) (.atom nTV1_02 eTV1_02)))
    (.mul (.atom [1] []) (.atom nJB_02 eJB_02)))

@[tmio M, powerlib_domain] theorem JB_02_eq {s : ℝ} (hs : 0 < s) :
    JB_02 s = PV1_1 s * T1_02 s + PV1_2 s * T2_02 s + PV1_3 s * T3_02 s := by
  rw [T1_02_val hs, T2_02_val hs]
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cJB_02_eq (by decide +kernel)
  simp only [cJB_02_eq, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [JB_02, PV1_1, PV1_2, T3_02, TV1_02, TV2_02]
  linear_combination (1 / 1 : ℝ) * h

/-- The certificate expression of `JA_30_eq`. -/
def cJA_30_eq : PExpr := (.add (.add (.add (.mul (.mul (.atom [-1] []) (.atom nPV0_3 ePV0_3)) (.atom
    nTV3_30 eTV3_30)) (.mul (.mul (.atom [-1] []) (.atom nPV0_2 ePV0_2)) (.atom nTV2_30 eTV2_30)))
    (.mul (.mul (.atom [-1] []) (.atom nPV0_1 ePV0_1)) (.atom nTV1_30 eTV1_30))) (.mul (.atom [1]
    []) (.atom nJA_30 eJA_30)))

@[tmio M, powerlib_domain] theorem JA_30_eq {s : ℝ} (hs : 0 < s) :
    JA_30 s = PV0_1 s * T1_30 s + PV0_2 s * T2_30 s + PV0_3 s * T3_30 s := by
  rw [T1_30_val hs, T2_30_val hs, T3_30_val hs]
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cJA_30_eq (by decide +kernel)
  simp only [cJA_30_eq, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [JA_30, PV0_1, PV0_2, PV0_3, TV1_30, TV2_30, TV3_30]
  linear_combination (1 / 1 : ℝ) * h

/-- The certificate expression of `JB_30_eq`. -/
def cJB_30_eq : PExpr := (.add (.add (.add (.mul (.mul (.atom [-1] []) (.atom nPV1_3 ePV1_3)) (.atom
    nTV3_30 eTV3_30)) (.mul (.mul (.atom [-1] []) (.atom nPV1_2 ePV1_2)) (.atom nTV2_30 eTV2_30)))
    (.mul (.mul (.atom [-1] []) (.atom nPV1_1 ePV1_1)) (.atom nTV1_30 eTV1_30))) (.mul (.atom [1]
    []) (.atom nJB_30 eJB_30)))

@[tmio M, powerlib_domain] theorem JB_30_eq {s : ℝ} (hs : 0 < s) :
    JB_30 s = PV1_1 s * T1_30 s + PV1_2 s * T2_30 s + PV1_3 s * T3_30 s := by
  rw [T1_30_val hs, T2_30_val hs, T3_30_val hs]
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cJB_30_eq (by decide +kernel)
  simp only [cJB_30_eq, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [JB_30, PV1_1, PV1_2, PV1_3, TV1_30, TV2_30, TV3_30]
  linear_combination (1 / 1 : ℝ) * h

/-- The certificate expression of `JA_21_eq`. -/
def cJA_21_eq : PExpr := (.add (.add (.add (.mul (.mul (.atom [-1] []) (.atom nPV0_3 ePV0_3)) (.atom
    nTV3_21 eTV3_21)) (.mul (.mul (.atom [-1] []) (.atom nPV0_2 ePV0_2)) (.atom nTV2_21 eTV2_21)))
    (.mul (.mul (.atom [-1] []) (.atom nPV0_1 ePV0_1)) (.atom nTV1_21 eTV1_21))) (.mul (.atom [1]
    []) (.atom nJA_21 eJA_21)))

@[tmio M, powerlib_domain] theorem JA_21_eq {s : ℝ} (hs : 0 < s) :
    JA_21 s = PV0_1 s * T1_21 s + PV0_2 s * T2_21 s + PV0_3 s * T3_21 s := by
  rw [T1_21_val hs, T2_21_val hs, T3_21_val hs]
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cJA_21_eq (by decide +kernel)
  simp only [cJA_21_eq, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [JA_21, PV0_1, PV0_2, PV0_3, TV1_21, TV2_21, TV3_21]
  linear_combination (1 / 1 : ℝ) * h

/-- The certificate expression of `JB_21_eq`. -/
def cJB_21_eq : PExpr := (.add (.add (.add (.mul (.mul (.atom [-1] []) (.atom nPV1_3 ePV1_3)) (.atom
    nTV3_21 eTV3_21)) (.mul (.mul (.atom [-1] []) (.atom nPV1_2 ePV1_2)) (.atom nTV2_21 eTV2_21)))
    (.mul (.mul (.atom [-1] []) (.atom nPV1_1 ePV1_1)) (.atom nTV1_21 eTV1_21))) (.mul (.atom [1]
    []) (.atom nJB_21 eJB_21)))

@[tmio M, powerlib_domain] theorem JB_21_eq {s : ℝ} (hs : 0 < s) :
    JB_21 s = PV1_1 s * T1_21 s + PV1_2 s * T2_21 s + PV1_3 s * T3_21 s := by
  rw [T1_21_val hs, T2_21_val hs, T3_21_val hs]
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cJB_21_eq (by decide +kernel)
  simp only [cJB_21_eq, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [JB_21, PV1_1, PV1_2, PV1_3, TV1_21, TV2_21, TV3_21]
  linear_combination (1 / 1 : ℝ) * h

/-- The certificate expression of `JA_12_eq`. -/
def cJA_12_eq : PExpr := (.add (.add (.add (.mul (.mul (.atom [-1] []) (.atom nPV0_3 ePV0_3)) (.atom
    nTV3_12 eTV3_12)) (.mul (.mul (.atom [-1] []) (.atom nPV0_2 ePV0_2)) (.atom nTV2_12 eTV2_12)))
    (.mul (.mul (.atom [-1] []) (.atom nPV0_1 ePV0_1)) (.atom nTV1_12 eTV1_12))) (.mul (.atom [1]
    []) (.atom nJA_12 eJA_12)))

@[tmio M, powerlib_domain] theorem JA_12_eq {s : ℝ} (hs : 0 < s) :
    JA_12 s = PV0_1 s * T1_12 s + PV0_2 s * T2_12 s + PV0_3 s * T3_12 s := by
  rw [T1_12_val hs, T2_12_val hs, T3_12_val hs]
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cJA_12_eq (by decide +kernel)
  simp only [cJA_12_eq, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [JA_12, PV0_1, PV0_2, PV0_3, TV1_12, TV2_12, TV3_12]
  linear_combination (1 / 1 : ℝ) * h

/-- The certificate expression of `JB_12_eq`. -/
def cJB_12_eq : PExpr := (.add (.add (.add (.mul (.mul (.atom [-1] []) (.atom nPV1_3 ePV1_3)) (.atom
    nTV3_12 eTV3_12)) (.mul (.mul (.atom [-1] []) (.atom nPV1_2 ePV1_2)) (.atom nTV2_12 eTV2_12)))
    (.mul (.mul (.atom [-1] []) (.atom nPV1_1 ePV1_1)) (.atom nTV1_12 eTV1_12))) (.mul (.atom [1]
    []) (.atom nJB_12 eJB_12)))

@[tmio M, powerlib_domain] theorem JB_12_eq {s : ℝ} (hs : 0 < s) :
    JB_12 s = PV1_1 s * T1_12 s + PV1_2 s * T2_12 s + PV1_3 s * T3_12 s := by
  rw [T1_12_val hs, T2_12_val hs, T3_12_val hs]
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cJB_12_eq (by decide +kernel)
  simp only [cJB_12_eq, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [JB_12, PV1_1, PV1_2, PV1_3, TV1_12, TV2_12, TV3_12]
  linear_combination (1 / 1 : ℝ) * h

/-- The certificate expression of `JA_03_eq`. -/
def cJA_03_eq : PExpr := (.add (.add (.add (.mul (.mul (.atom [-1] []) (.atom nPV0_3 ePV0_3)) (.atom
    nTV3_03 eTV3_03)) (.mul (.mul (.atom [-1] []) (.atom nPV0_2 ePV0_2)) (.atom nTV2_03 eTV2_03)))
    (.mul (.mul (.atom [-1] []) (.atom nPV0_1 ePV0_1)) (.atom nTV1_03 eTV1_03))) (.mul (.atom [1]
    []) (.atom nJA_03 eJA_03)))

@[tmio M, powerlib_domain] theorem JA_03_eq {s : ℝ} (hs : 0 < s) :
    JA_03 s = PV0_1 s * T1_03 s + PV0_2 s * T2_03 s + PV0_3 s * T3_03 s := by
  rw [T1_03_val hs, T2_03_val hs, T3_03_val hs]
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cJA_03_eq (by decide +kernel)
  simp only [cJA_03_eq, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [JA_03, PV0_1, PV0_2, PV0_3, TV1_03, TV2_03, TV3_03]
  linear_combination (1 / 1 : ℝ) * h

/-- The certificate expression of `JB_03_eq`. -/
def cJB_03_eq : PExpr := (.add (.add (.add (.mul (.mul (.atom [-1] []) (.atom nPV1_3 ePV1_3)) (.atom
    nTV3_03 eTV3_03)) (.mul (.mul (.atom [-1] []) (.atom nPV1_2 ePV1_2)) (.atom nTV2_03 eTV2_03)))
    (.mul (.mul (.atom [-1] []) (.atom nPV1_1 ePV1_1)) (.atom nTV1_03 eTV1_03))) (.mul (.atom [1]
    []) (.atom nJB_03 eJB_03)))

@[tmio M, powerlib_domain] theorem JB_03_eq {s : ℝ} (hs : 0 < s) :
    JB_03 s = PV1_1 s * T1_03 s + PV1_2 s * T2_03 s + PV1_3 s * T3_03 s := by
  rw [T1_03_val hs, T2_03_val hs, T3_03_val hs]
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cJB_03_eq (by decide +kernel)
  simp only [cJB_03_eq, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [JB_03, PV1_1, PV1_2, PV1_3, TV1_03, TV2_03, TV3_03]
  linear_combination (1 / 1 : ℝ) * h

/-- The certificate expression of `JA_40_eq`. -/
def cJA_40_eq : PExpr := (.add (.add (.add (.mul (.mul (.atom [-1] []) (.atom nPV0_3 ePV0_3)) (.atom
    nTV3_40 eTV3_40)) (.mul (.mul (.atom [-1] []) (.atom nPV0_2 ePV0_2)) (.atom nTV2_40 eTV2_40)))
    (.mul (.mul (.atom [-1] []) (.atom nPV0_1 ePV0_1)) (.atom nTV1_40 eTV1_40))) (.mul (.atom [1]
    []) (.atom nJA_40 eJA_40)))

@[tmio M, powerlib_domain] theorem JA_40_eq {s : ℝ} (hs : 0 < s) :
    JA_40 s = PV0_1 s * T1_40 s + PV0_2 s * T2_40 s + PV0_3 s * T3_40 s := by
  rw [T1_40_val hs, T2_40_val hs, T3_40_val hs]
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cJA_40_eq (by decide +kernel)
  simp only [cJA_40_eq, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [JA_40, PV0_1, PV0_2, PV0_3, TV1_40, TV2_40, TV3_40]
  linear_combination (1 / 1 : ℝ) * h

/-- The certificate expression of `JB_40_eq`. -/
def cJB_40_eq : PExpr := (.add (.add (.add (.mul (.mul (.atom [-1] []) (.atom nPV1_3 ePV1_3)) (.atom
    nTV3_40 eTV3_40)) (.mul (.mul (.atom [-1] []) (.atom nPV1_2 ePV1_2)) (.atom nTV2_40 eTV2_40)))
    (.mul (.mul (.atom [-1] []) (.atom nPV1_1 ePV1_1)) (.atom nTV1_40 eTV1_40))) (.mul (.atom [1]
    []) (.atom nJB_40 eJB_40)))

@[tmio M, powerlib_domain] theorem JB_40_eq {s : ℝ} (hs : 0 < s) :
    JB_40 s = PV1_1 s * T1_40 s + PV1_2 s * T2_40 s + PV1_3 s * T3_40 s := by
  rw [T1_40_val hs, T2_40_val hs, T3_40_val hs]
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cJB_40_eq (by decide +kernel)
  simp only [cJB_40_eq, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [JB_40, PV1_1, PV1_2, PV1_3, TV1_40, TV2_40, TV3_40]
  linear_combination (1 / 1 : ℝ) * h

/-- The certificate expression of `JA_31_eq`. -/
def cJA_31_eq : PExpr := (.add (.add (.add (.mul (.mul (.atom [-1] []) (.atom nPV0_3 ePV0_3)) (.atom
    nTV3_31 eTV3_31)) (.mul (.mul (.atom [-1] []) (.atom nPV0_2 ePV0_2)) (.atom nTV2_31 eTV2_31)))
    (.mul (.mul (.atom [-1] []) (.atom nPV0_1 ePV0_1)) (.atom nTV1_31 eTV1_31))) (.mul (.atom [1]
    []) (.atom nJA_31 eJA_31)))

@[tmio M, powerlib_domain] theorem JA_31_eq {s : ℝ} (hs : 0 < s) :
    JA_31 s = PV0_1 s * T1_31 s + PV0_2 s * T2_31 s + PV0_3 s * T3_31 s := by
  rw [T1_31_val hs, T2_31_val hs, T3_31_val hs]
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cJA_31_eq (by decide +kernel)
  simp only [cJA_31_eq, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [JA_31, PV0_1, PV0_2, PV0_3, TV1_31, TV2_31, TV3_31]
  linear_combination (1 / 1 : ℝ) * h

/-- The certificate expression of `JB_31_eq`. -/
def cJB_31_eq : PExpr := (.add (.add (.add (.mul (.mul (.atom [-1] []) (.atom nPV1_3 ePV1_3)) (.atom
    nTV3_31 eTV3_31)) (.mul (.mul (.atom [-1] []) (.atom nPV1_2 ePV1_2)) (.atom nTV2_31 eTV2_31)))
    (.mul (.mul (.atom [-1] []) (.atom nPV1_1 ePV1_1)) (.atom nTV1_31 eTV1_31))) (.mul (.atom [1]
    []) (.atom nJB_31 eJB_31)))

@[tmio M, powerlib_domain] theorem JB_31_eq {s : ℝ} (hs : 0 < s) :
    JB_31 s = PV1_1 s * T1_31 s + PV1_2 s * T2_31 s + PV1_3 s * T3_31 s := by
  rw [T1_31_val hs, T2_31_val hs, T3_31_val hs]
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cJB_31_eq (by decide +kernel)
  simp only [cJB_31_eq, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [JB_31, PV1_1, PV1_2, PV1_3, TV1_31, TV2_31, TV3_31]
  linear_combination (1 / 1 : ℝ) * h

/-- The certificate expression of `JA_22_eq`. -/
def cJA_22_eq : PExpr := (.add (.add (.add (.mul (.mul (.atom [-1] []) (.atom nPV0_3 ePV0_3)) (.atom
    nTV3_22 eTV3_22)) (.mul (.mul (.atom [-1] []) (.atom nPV0_2 ePV0_2)) (.atom nTV2_22 eTV2_22)))
    (.mul (.mul (.atom [-1] []) (.atom nPV0_1 ePV0_1)) (.atom nTV1_22 eTV1_22))) (.mul (.atom [1]
    []) (.atom nJA_22 eJA_22)))

@[tmio M, powerlib_domain] theorem JA_22_eq {s : ℝ} (hs : 0 < s) :
    JA_22 s = PV0_1 s * T1_22 s + PV0_2 s * T2_22 s + PV0_3 s * T3_22 s := by
  rw [T1_22_val hs, T2_22_val hs, T3_22_val hs]
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cJA_22_eq (by decide +kernel)
  simp only [cJA_22_eq, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [JA_22, PV0_1, PV0_2, PV0_3, TV1_22, TV2_22, TV3_22]
  linear_combination (1 / 1 : ℝ) * h

/-- The certificate expression of `JB_22_eq`. -/
def cJB_22_eq : PExpr := (.add (.add (.add (.mul (.mul (.atom [-1] []) (.atom nPV1_3 ePV1_3)) (.atom
    nTV3_22 eTV3_22)) (.mul (.mul (.atom [-1] []) (.atom nPV1_2 ePV1_2)) (.atom nTV2_22 eTV2_22)))
    (.mul (.mul (.atom [-1] []) (.atom nPV1_1 ePV1_1)) (.atom nTV1_22 eTV1_22))) (.mul (.atom [1]
    []) (.atom nJB_22 eJB_22)))

@[tmio M, powerlib_domain] theorem JB_22_eq {s : ℝ} (hs : 0 < s) :
    JB_22 s = PV1_1 s * T1_22 s + PV1_2 s * T2_22 s + PV1_3 s * T3_22 s := by
  rw [T1_22_val hs, T2_22_val hs, T3_22_val hs]
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cJB_22_eq (by decide +kernel)
  simp only [cJB_22_eq, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [JB_22, PV1_1, PV1_2, PV1_3, TV1_22, TV2_22, TV3_22]
  linear_combination (1 / 1 : ℝ) * h

/-- The certificate expression of `JA_13_eq`. -/
def cJA_13_eq : PExpr := (.add (.add (.add (.mul (.mul (.atom [-1] []) (.atom nPV0_3 ePV0_3)) (.atom
    nTV3_13 eTV3_13)) (.mul (.mul (.atom [-1] []) (.atom nPV0_2 ePV0_2)) (.atom nTV2_13 eTV2_13)))
    (.mul (.mul (.atom [-1] []) (.atom nPV0_1 ePV0_1)) (.atom nTV1_13 eTV1_13))) (.mul (.atom [1]
    []) (.atom nJA_13 eJA_13)))

@[tmio M, powerlib_domain] theorem JA_13_eq {s : ℝ} (hs : 0 < s) :
    JA_13 s = PV0_1 s * T1_13 s + PV0_2 s * T2_13 s + PV0_3 s * T3_13 s := by
  rw [T1_13_val hs, T2_13_val hs, T3_13_val hs]
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cJA_13_eq (by decide +kernel)
  simp only [cJA_13_eq, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [JA_13, PV0_1, PV0_2, PV0_3, TV1_13, TV2_13, TV3_13]
  linear_combination (1 / 1 : ℝ) * h

/-- The certificate expression of `JB_13_eq`. -/
def cJB_13_eq : PExpr := (.add (.add (.add (.mul (.mul (.atom [-1] []) (.atom nPV1_3 ePV1_3)) (.atom
    nTV3_13 eTV3_13)) (.mul (.mul (.atom [-1] []) (.atom nPV1_2 ePV1_2)) (.atom nTV2_13 eTV2_13)))
    (.mul (.mul (.atom [-1] []) (.atom nPV1_1 ePV1_1)) (.atom nTV1_13 eTV1_13))) (.mul (.atom [1]
    []) (.atom nJB_13 eJB_13)))

@[tmio M, powerlib_domain] theorem JB_13_eq {s : ℝ} (hs : 0 < s) :
    JB_13 s = PV1_1 s * T1_13 s + PV1_2 s * T2_13 s + PV1_3 s * T3_13 s := by
  rw [T1_13_val hs, T2_13_val hs, T3_13_val hs]
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cJB_13_eq (by decide +kernel)
  simp only [cJB_13_eq, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [JB_13, PV1_1, PV1_2, PV1_3, TV1_13, TV2_13, TV3_13]
  linear_combination (1 / 1 : ℝ) * h

/-- The certificate expression of `JA_04_eq`. -/
def cJA_04_eq : PExpr := (.add (.add (.add (.mul (.mul (.atom [-1] []) (.atom nPV0_3 ePV0_3)) (.atom
    nTV3_04 eTV3_04)) (.mul (.mul (.atom [-1] []) (.atom nPV0_2 ePV0_2)) (.atom nTV2_04 eTV2_04)))
    (.mul (.mul (.atom [-1] []) (.atom nPV0_1 ePV0_1)) (.atom nTV1_04 eTV1_04))) (.mul (.atom [1]
    []) (.atom nJA_04 eJA_04)))

@[tmio M, powerlib_domain] theorem JA_04_eq {s : ℝ} (hs : 0 < s) :
    JA_04 s = PV0_1 s * T1_04 s + PV0_2 s * T2_04 s + PV0_3 s * T3_04 s := by
  rw [T1_04_val hs, T2_04_val hs, T3_04_val hs]
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cJA_04_eq (by decide +kernel)
  simp only [cJA_04_eq, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [JA_04, PV0_1, PV0_2, PV0_3, TV1_04, TV2_04, TV3_04]
  linear_combination (1 / 1 : ℝ) * h

/-- The certificate expression of `JB_04_eq`. -/
def cJB_04_eq : PExpr := (.add (.add (.add (.mul (.mul (.atom [-1] []) (.atom nPV1_3 ePV1_3)) (.atom
    nTV3_04 eTV3_04)) (.mul (.mul (.atom [-1] []) (.atom nPV1_2 ePV1_2)) (.atom nTV2_04 eTV2_04)))
    (.mul (.mul (.atom [-1] []) (.atom nPV1_1 ePV1_1)) (.atom nTV1_04 eTV1_04))) (.mul (.atom [1]
    []) (.atom nJB_04 eJB_04)))

@[tmio M, powerlib_domain] theorem JB_04_eq {s : ℝ} (hs : 0 < s) :
    JB_04 s = PV1_1 s * T1_04 s + PV1_2 s * T2_04 s + PV1_3 s * T3_04 s := by
  rw [T1_04_val hs, T2_04_val hs, T3_04_val hs]
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cJB_04_eq (by decide +kernel)
  simp only [cJB_04_eq, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [JB_04, PV1_1, PV1_2, PV1_3, TV1_04, TV2_04, TV3_04]
  linear_combination (1 / 1 : ℝ) * h

/-- The certificate expression of `JA_50_eq`. -/
def cJA_50_eq : PExpr := (.add (.add (.add (.mul (.mul (.atom [-1] []) (.atom nPV0_3 ePV0_3)) (.atom
    nTV3_50 eTV3_50)) (.mul (.mul (.atom [-1] []) (.atom nPV0_2 ePV0_2)) (.atom nTV2_50 eTV2_50)))
    (.mul (.mul (.atom [-1] []) (.atom nPV0_1 ePV0_1)) (.atom nTV1_50 eTV1_50))) (.mul (.atom [1]
    []) (.atom nJA_50 eJA_50)))

@[tmio M, powerlib_domain] theorem JA_50_eq {s : ℝ} (hs : 0 < s) :
    JA_50 s = PV0_1 s * T1_50 s + PV0_2 s * T2_50 s + PV0_3 s * T3_50 s := by
  rw [T1_50_val hs, T2_50_val hs, T3_50_val hs]
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cJA_50_eq (by decide +kernel)
  simp only [cJA_50_eq, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [JA_50, PV0_1, PV0_2, PV0_3, TV1_50, TV2_50, TV3_50]
  linear_combination (1 / 1 : ℝ) * h

/-- The certificate expression of `JB_50_eq`. -/
def cJB_50_eq : PExpr := (.add (.add (.add (.mul (.mul (.atom [-1] []) (.atom nPV1_3 ePV1_3)) (.atom
    nTV3_50 eTV3_50)) (.mul (.mul (.atom [-1] []) (.atom nPV1_2 ePV1_2)) (.atom nTV2_50 eTV2_50)))
    (.mul (.mul (.atom [-1] []) (.atom nPV1_1 ePV1_1)) (.atom nTV1_50 eTV1_50))) (.mul (.atom [1]
    []) (.atom nJB_50 eJB_50)))

@[tmio M, powerlib_domain] theorem JB_50_eq {s : ℝ} (hs : 0 < s) :
    JB_50 s = PV1_1 s * T1_50 s + PV1_2 s * T2_50 s + PV1_3 s * T3_50 s := by
  rw [T1_50_val hs, T2_50_val hs, T3_50_val hs]
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cJB_50_eq (by decide +kernel)
  simp only [cJB_50_eq, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [JB_50, PV1_1, PV1_2, PV1_3, TV1_50, TV2_50, TV3_50]
  linear_combination (1 / 1 : ℝ) * h

/-- The certificate expression of `JA_41_eq`. -/
def cJA_41_eq : PExpr := (.add (.add (.add (.mul (.mul (.atom [-1] []) (.atom nPV0_3 ePV0_3)) (.atom
    nTV3_41 eTV3_41)) (.mul (.mul (.atom [-1] []) (.atom nPV0_2 ePV0_2)) (.atom nTV2_41 eTV2_41)))
    (.mul (.mul (.atom [-1] []) (.atom nPV0_1 ePV0_1)) (.atom nTV1_41 eTV1_41))) (.mul (.atom [1]
    []) (.atom nJA_41 eJA_41)))

@[tmio M, powerlib_domain] theorem JA_41_eq {s : ℝ} (hs : 0 < s) :
    JA_41 s = PV0_1 s * T1_41 s + PV0_2 s * T2_41 s + PV0_3 s * T3_41 s := by
  rw [T1_41_val hs, T2_41_val hs, T3_41_val hs]
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cJA_41_eq (by decide +kernel)
  simp only [cJA_41_eq, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [JA_41, PV0_1, PV0_2, PV0_3, TV1_41, TV2_41, TV3_41]
  linear_combination (1 / 1 : ℝ) * h

/-- The certificate expression of `JB_41_eq`. -/
def cJB_41_eq : PExpr := (.add (.add (.add (.mul (.mul (.atom [-1] []) (.atom nPV1_3 ePV1_3)) (.atom
    nTV3_41 eTV3_41)) (.mul (.mul (.atom [-1] []) (.atom nPV1_2 ePV1_2)) (.atom nTV2_41 eTV2_41)))
    (.mul (.mul (.atom [-1] []) (.atom nPV1_1 ePV1_1)) (.atom nTV1_41 eTV1_41))) (.mul (.atom [1]
    []) (.atom nJB_41 eJB_41)))

@[tmio M, powerlib_domain] theorem JB_41_eq {s : ℝ} (hs : 0 < s) :
    JB_41 s = PV1_1 s * T1_41 s + PV1_2 s * T2_41 s + PV1_3 s * T3_41 s := by
  rw [T1_41_val hs, T2_41_val hs, T3_41_val hs]
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cJB_41_eq (by decide +kernel)
  simp only [cJB_41_eq, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [JB_41, PV1_1, PV1_2, PV1_3, TV1_41, TV2_41, TV3_41]
  linear_combination (1 / 1 : ℝ) * h

/-- The certificate expression of `JA_32_eq`. -/
def cJA_32_eq : PExpr := (.add (.add (.add (.mul (.mul (.atom [-1] []) (.atom nPV0_3 ePV0_3)) (.atom
    nTV3_32 eTV3_32)) (.mul (.mul (.atom [-1] []) (.atom nPV0_2 ePV0_2)) (.atom nTV2_32 eTV2_32)))
    (.mul (.mul (.atom [-1] []) (.atom nPV0_1 ePV0_1)) (.atom nTV1_32 eTV1_32))) (.mul (.atom [1]
    []) (.atom nJA_32 eJA_32)))

@[tmio M, powerlib_domain] theorem JA_32_eq {s : ℝ} (hs : 0 < s) :
    JA_32 s = PV0_1 s * T1_32 s + PV0_2 s * T2_32 s + PV0_3 s * T3_32 s := by
  rw [T1_32_val hs, T2_32_val hs, T3_32_val hs]
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cJA_32_eq (by decide +kernel)
  simp only [cJA_32_eq, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [JA_32, PV0_1, PV0_2, PV0_3, TV1_32, TV2_32, TV3_32]
  linear_combination (1 / 1 : ℝ) * h

/-- The certificate expression of `JB_32_eq`. -/
def cJB_32_eq : PExpr := (.add (.add (.add (.mul (.mul (.atom [-1] []) (.atom nPV1_3 ePV1_3)) (.atom
    nTV3_32 eTV3_32)) (.mul (.mul (.atom [-1] []) (.atom nPV1_2 ePV1_2)) (.atom nTV2_32 eTV2_32)))
    (.mul (.mul (.atom [-1] []) (.atom nPV1_1 ePV1_1)) (.atom nTV1_32 eTV1_32))) (.mul (.atom [1]
    []) (.atom nJB_32 eJB_32)))

@[tmio M, powerlib_domain] theorem JB_32_eq {s : ℝ} (hs : 0 < s) :
    JB_32 s = PV1_1 s * T1_32 s + PV1_2 s * T2_32 s + PV1_3 s * T3_32 s := by
  rw [T1_32_val hs, T2_32_val hs, T3_32_val hs]
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cJB_32_eq (by decide +kernel)
  simp only [cJB_32_eq, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [JB_32, PV1_1, PV1_2, PV1_3, TV1_32, TV2_32, TV3_32]
  linear_combination (1 / 1 : ℝ) * h

/-- The certificate expression of `JA_23_eq`. -/
def cJA_23_eq : PExpr := (.add (.add (.add (.mul (.mul (.atom [-1] []) (.atom nPV0_3 ePV0_3)) (.atom
    nTV3_23 eTV3_23)) (.mul (.mul (.atom [-1] []) (.atom nPV0_2 ePV0_2)) (.atom nTV2_23 eTV2_23)))
    (.mul (.mul (.atom [-1] []) (.atom nPV0_1 ePV0_1)) (.atom nTV1_23 eTV1_23))) (.mul (.atom [1]
    []) (.atom nJA_23 eJA_23)))

@[tmio M, powerlib_domain] theorem JA_23_eq {s : ℝ} (hs : 0 < s) :
    JA_23 s = PV0_1 s * T1_23 s + PV0_2 s * T2_23 s + PV0_3 s * T3_23 s := by
  rw [T1_23_val hs, T2_23_val hs, T3_23_val hs]
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cJA_23_eq (by decide +kernel)
  simp only [cJA_23_eq, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [JA_23, PV0_1, PV0_2, PV0_3, TV1_23, TV2_23, TV3_23]
  linear_combination (1 / 1 : ℝ) * h

/-- The certificate expression of `JB_23_eq`. -/
def cJB_23_eq : PExpr := (.add (.add (.add (.mul (.mul (.atom [-1] []) (.atom nPV1_3 ePV1_3)) (.atom
    nTV3_23 eTV3_23)) (.mul (.mul (.atom [-1] []) (.atom nPV1_2 ePV1_2)) (.atom nTV2_23 eTV2_23)))
    (.mul (.mul (.atom [-1] []) (.atom nPV1_1 ePV1_1)) (.atom nTV1_23 eTV1_23))) (.mul (.atom [1]
    []) (.atom nJB_23 eJB_23)))

@[tmio M, powerlib_domain] theorem JB_23_eq {s : ℝ} (hs : 0 < s) :
    JB_23 s = PV1_1 s * T1_23 s + PV1_2 s * T2_23 s + PV1_3 s * T3_23 s := by
  rw [T1_23_val hs, T2_23_val hs, T3_23_val hs]
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cJB_23_eq (by decide +kernel)
  simp only [cJB_23_eq, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [JB_23, PV1_1, PV1_2, PV1_3, TV1_23, TV2_23, TV3_23]
  linear_combination (1 / 1 : ℝ) * h

/-- The certificate expression of `JA_14_eq`. -/
def cJA_14_eq : PExpr := (.add (.add (.add (.mul (.mul (.atom [-1] []) (.atom nPV0_3 ePV0_3)) (.atom
    nTV3_14 eTV3_14)) (.mul (.mul (.atom [-1] []) (.atom nPV0_2 ePV0_2)) (.atom nTV2_14 eTV2_14)))
    (.mul (.mul (.atom [-1] []) (.atom nPV0_1 ePV0_1)) (.atom nTV1_14 eTV1_14))) (.mul (.atom [1]
    []) (.atom nJA_14 eJA_14)))

@[tmio M, powerlib_domain] theorem JA_14_eq {s : ℝ} (hs : 0 < s) :
    JA_14 s = PV0_1 s * T1_14 s + PV0_2 s * T2_14 s + PV0_3 s * T3_14 s := by
  rw [T1_14_val hs, T2_14_val hs, T3_14_val hs]
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cJA_14_eq (by decide +kernel)
  simp only [cJA_14_eq, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [JA_14, PV0_1, PV0_2, PV0_3, TV1_14, TV2_14, TV3_14]
  linear_combination (1 / 1 : ℝ) * h

/-- The certificate expression of `JB_14_eq`. -/
def cJB_14_eq : PExpr := (.add (.add (.add (.mul (.mul (.atom [-1] []) (.atom nPV1_3 ePV1_3)) (.atom
    nTV3_14 eTV3_14)) (.mul (.mul (.atom [-1] []) (.atom nPV1_2 ePV1_2)) (.atom nTV2_14 eTV2_14)))
    (.mul (.mul (.atom [-1] []) (.atom nPV1_1 ePV1_1)) (.atom nTV1_14 eTV1_14))) (.mul (.atom [1]
    []) (.atom nJB_14 eJB_14)))

@[tmio M, powerlib_domain] theorem JB_14_eq {s : ℝ} (hs : 0 < s) :
    JB_14 s = PV1_1 s * T1_14 s + PV1_2 s * T2_14 s + PV1_3 s * T3_14 s := by
  rw [T1_14_val hs, T2_14_val hs, T3_14_val hs]
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cJB_14_eq (by decide +kernel)
  simp only [cJB_14_eq, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [JB_14, PV1_1, PV1_2, PV1_3, TV1_14, TV2_14, TV3_14]
  linear_combination (1 / 1 : ℝ) * h

/-- The certificate expression of `JA_05_eq`. -/
def cJA_05_eq : PExpr := (.add (.add (.add (.mul (.mul (.atom [-1] []) (.atom nPV0_3 ePV0_3)) (.atom
    nTV3_05 eTV3_05)) (.mul (.mul (.atom [-1] []) (.atom nPV0_2 ePV0_2)) (.atom nTV2_05 eTV2_05)))
    (.mul (.mul (.atom [-1] []) (.atom nPV0_1 ePV0_1)) (.atom nTV1_05 eTV1_05))) (.mul (.atom [1]
    []) (.atom nJA_05 eJA_05)))

@[tmio M, powerlib_domain] theorem JA_05_eq {s : ℝ} (hs : 0 < s) :
    JA_05 s = PV0_1 s * T1_05 s + PV0_2 s * T2_05 s + PV0_3 s * T3_05 s := by
  rw [T1_05_val hs, T2_05_val hs, T3_05_val hs]
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cJA_05_eq (by decide +kernel)
  simp only [cJA_05_eq, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [JA_05, PV0_1, PV0_2, PV0_3, TV1_05, TV2_05, TV3_05]
  linear_combination (1 / 1 : ℝ) * h

/-- The certificate expression of `JB_05_eq`. -/
def cJB_05_eq : PExpr := (.add (.add (.add (.mul (.mul (.atom [-1] []) (.atom nPV1_3 ePV1_3)) (.atom
    nTV3_05 eTV3_05)) (.mul (.mul (.atom [-1] []) (.atom nPV1_2 ePV1_2)) (.atom nTV2_05 eTV2_05)))
    (.mul (.mul (.atom [-1] []) (.atom nPV1_1 ePV1_1)) (.atom nTV1_05 eTV1_05))) (.mul (.atom [1]
    []) (.atom nJB_05 eJB_05)))

@[tmio M, powerlib_domain] theorem JB_05_eq {s : ℝ} (hs : 0 < s) :
    JB_05 s = PV1_1 s * T1_05 s + PV1_2 s * T2_05 s + PV1_3 s * T3_05 s := by
  rw [T1_05_val hs, T2_05_val hs, T3_05_val hs]
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cJB_05_eq (by decide +kernel)
  simp only [cJB_05_eq, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [JB_05, PV1_1, PV1_2, PV1_3, TV1_05, TV2_05, TV3_05]
  linear_combination (1 / 1 : ℝ) * h

/-- The certificate expression of `Hom2_02_eq`. -/
def cHom2_02_eq : PExpr := (.add (.add (.add (.add (.add (.mul (.atom [-1] []) (.atom nTV2_02
    eTV2_02)) (.mul (.atom [24, 6, 3] []) (.atom nJB_02 eJB_02))) (.mul (.atom [24, -6, 3] [])
    (.atom nJA_02 eJA_02))) (.mul (.atom [-3] []) (.atom nCM2_02 eCM2_02))) (.mul (.atom [-1] [])
    (.atom nCM1_11 eCM1_11))) (.mul (.atom [0, 1] []) (.atom nCM1_02 eCM1_02)))

@[tmio M, powerlib_domain] theorem Hom2_02_eq {s : ℝ} (hs : 0 < s) :
    Hom2_02 s = 0 := by
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cHom2_02_eq (by decide +kernel)
  simp only [cHom2_02_eq, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [CM1_02, CM1_11, CM2_02, Hom2_02, JA_02, JB_02, T2_02_val hs, TV2_02]
  linear_combination (1 / 1 : ℝ) * h

/-- The certificate expression of `Hom2_03_eq`. -/
def cHom2_03_eq : PExpr := (.add (.add (.add (.add (.add (.add (.add (.mul (.atom [-1] []) (.atom
    nTV2_03 eTV2_03)) (.mul (.atom [24, 6, 3] []) (.atom nJB_03 eJB_03))) (.mul (.atom [24, -6, 3]
    []) (.atom nJA_03 eJA_03))) (.mul (.atom [-3] []) (.atom nCM2_03 eCM2_03))) (.mul (.atom [-1]
    []) (.atom nCM1_12 eCM1_12))) (.mul (.mul (.atom [1] []) (.atom nCM1_11 eCM1_11)) (.atom nJA_02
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
    []) (.atom nTV2_04 eTV2_04)) (.mul (.atom [24, 6, 3] []) (.atom nJB_04 eJB_04))) (.mul (.atom
    [24, -6, 3] []) (.atom nJA_04 eJA_04))) (.mul (.atom [-3] []) (.atom nCM2_04 eCM2_04))) (.mul
    (.atom [-1] []) (.atom nCM1_13 eCM1_13))) (.mul (.mul (.atom [1] []) (.atom nCM1_12 eCM1_12))
    (.atom nJA_02 eJA_02))) (.mul (.mul (.atom [1] []) (.atom nCM1_11 eCM1_11)) (.atom nJA_03
    eJA_03))) (.mul (.atom [0, 1] []) (.atom nCM1_04 eCM1_04))) (.mul (.mul (.atom [3] []) (.atom
    nCM1_03 eCM1_03)) (.atom nJB_02 eJB_02))) (.mul (.mul (.atom [2] []) (.atom nCM1_02 eCM1_02))
    (.atom nJB_03 eJB_03)))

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
    eTV2_11)) (.mul (.atom [24, 6, 3] []) (.atom nJB_11 eJB_11))) (.mul (.atom [24, -6, 3] [])
    (.atom nJA_11 eJA_11))) (.mul (.atom [-3] []) (.atom nCM2_11 eCM2_11))) (.mul (.atom [-2] [])
    (.atom nCM1_20 eCM1_20))) (.mul (.atom [0, 1] []) (.atom nCM1_11 eCM1_11))) (.mul (.atom [2] [])
    (.atom nCM1_02 eCM1_02)))

@[tmio M, powerlib_domain] theorem Hom2_11_eq {s : ℝ} (hs : 0 < s) :
    Hom2_11 s = 0 := by
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cHom2_11_eq (by decide +kernel)
  simp only [cHom2_11_eq, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [CM1_02, CM1_11, CM1_20, CM2_11, Hom2_11, JA_11, JB_11, T2_11_val hs, TV2_11]
  linear_combination (1 / 1 : ℝ) * h

/-- The certificate expression of `Hom2_12_eq`. -/
def cHom2_12_eq : PExpr := (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (.atom
    [-1] []) (.atom nTV2_12 eTV2_12)) (.mul (.atom [24, 6, 3] []) (.atom nJB_12 eJB_12))) (.mul
    (.atom [24, -6, 3] []) (.atom nJA_12 eJA_12))) (.mul (.atom [-3] []) (.atom nCM2_12 eCM2_12)))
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
    (.add (.add (.mul (.atom [-1] []) (.atom nTV2_13 eTV2_13)) (.mul (.atom [24, 6, 3] []) (.atom
    nJB_13 eJB_13))) (.mul (.atom [24, -6, 3] []) (.atom nJA_13 eJA_13))) (.mul (.atom [-3] [])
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
    eTV2_20)) (.mul (.atom [24, 6, 3] []) (.atom nJB_20 eJB_20))) (.mul (.atom [24, -6, 3] [])
    (.atom nJA_20 eJA_20))) (.mul (.atom [-3] []) (.atom nCM2_20 eCM2_20))) (.mul (.atom [0, 1] [])
    (.atom nCM1_20 eCM1_20))) (.mul (.atom [1] []) (.atom nCM1_11 eCM1_11)))

@[tmio M, powerlib_domain] theorem Hom2_20_eq {s : ℝ} (hs : 0 < s) :
    Hom2_20 s = 0 := by
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cHom2_20_eq (by decide +kernel)
  simp only [cHom2_20_eq, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [CM1_11, CM1_20, CM2_20, Hom2_20, JA_20, JB_20, T2_20_val hs, TV2_20]
  linear_combination (1 / 1 : ℝ) * h

/-- The certificate expression of `Hom2_21_eq`. -/
def cHom2_21_eq : PExpr := (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (.atom
    [-1] []) (.atom nTV2_21 eTV2_21)) (.mul (.atom [24, 6, 3] []) (.atom nJB_21 eJB_21))) (.mul
    (.atom [24, -6, 3] []) (.atom nJA_21 eJA_21))) (.mul (.atom [-3] []) (.atom nCM2_21 eCM2_21)))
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
    (.add (.add (.add (.add (.mul (.atom [-1] []) (.atom nTV2_22 eTV2_22)) (.mul (.atom [24, 6, 3]
    []) (.atom nJB_22 eJB_22))) (.mul (.atom [24, -6, 3] []) (.atom nJA_22 eJA_22))) (.mul (.atom
    [-3] []) (.atom nCM2_22 eCM2_22))) (.mul (.atom [-3] []) (.atom nCM1_31 eCM1_31))) (.mul (.mul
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
    nTV2_30 eTV2_30)) (.mul (.atom [24, 6, 3] []) (.atom nJB_30 eJB_30))) (.mul (.atom [24, -6, 3]
    []) (.atom nJA_30 eJA_30))) (.mul (.atom [-3] []) (.atom nCM2_30 eCM2_30))) (.mul (.atom [0, 1]
    []) (.atom nCM1_30 eCM1_30))) (.mul (.atom [1] []) (.atom nCM1_21 eCM1_21))) (.mul (.mul (.atom
    [2] []) (.atom nCM1_20 eCM1_20)) (.atom nJA_20 eJA_20))) (.mul (.mul (.atom [1] []) (.atom
    nCM1_11 eCM1_11)) (.atom nJB_20 eJB_20)))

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
    (.add (.add (.mul (.atom [-1] []) (.atom nTV2_31 eTV2_31)) (.mul (.atom [24, 6, 3] []) (.atom
    nJB_31 eJB_31))) (.mul (.atom [24, -6, 3] []) (.atom nJA_31 eJA_31))) (.mul (.atom [-3] [])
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
    []) (.atom nTV2_40 eTV2_40)) (.mul (.atom [24, 6, 3] []) (.atom nJB_40 eJB_40))) (.mul (.atom
    [24, -6, 3] []) (.atom nJA_40 eJA_40))) (.mul (.atom [-3] []) (.atom nCM2_40 eCM2_40))) (.mul
    (.atom [0, 1] []) (.atom nCM1_40 eCM1_40))) (.mul (.atom [1] []) (.atom nCM1_31 eCM1_31))) (.mul
    (.mul (.atom [3] []) (.atom nCM1_30 eCM1_30)) (.atom nJA_20 eJA_20))) (.mul (.mul (.atom [1] [])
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
def cHom3_02_eq : PExpr := (.add (.add (.add (.add (.mul (.atom [-8, 10, 1, 1] []) (.atom nJB_02
    eJB_02)) (.mul (.atom [8, 10, -1, 1] []) (.atom nJA_02 eJA_02))) (.mul (.atom [-1] []) (.atom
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
    nTV3_03 eTV3_03)) (.mul (.atom [-8, 10, 1, 1] []) (.atom nJB_03 eJB_03))) (.mul (.atom [8, 10,
    -1, 1] []) (.atom nJA_03 eJA_03))) (.mul (.atom [-1] []) (.atom nCM2_12 eCM2_12))) (.mul (.mul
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
    []) (.atom nTV3_04 eTV3_04)) (.mul (.atom [-8, 10, 1, 1] []) (.atom nJB_04 eJB_04))) (.mul
    (.atom [8, 10, -1, 1] []) (.atom nJA_04 eJA_04))) (.mul (.atom [-1] []) (.atom nCM2_13
    eCM2_13))) (.mul (.mul (.atom [1] []) (.atom nCM2_12 eCM2_12)) (.atom nJA_02 eJA_02))) (.mul
    (.mul (.atom [1] []) (.atom nCM2_11 eCM2_11)) (.atom nJA_03 eJA_03))) (.mul (.mul (.atom [3] [])
    (.atom nCM2_03 eCM2_03)) (.atom nJB_02 eJB_02))) (.mul (.mul (.atom [2] []) (.atom nCM2_02
    eCM2_02)) (.atom nJB_03 eJB_03))) (.mul (.mul (.atom [-1] []) (.atom nA11 eA11)) (.atom nCM2_04
    eCM2_04))) (.mul (.mul (.atom [-1] []) (.atom nA10 eA10)) (.atom nCM1_04 eCM1_04)))

@[tmio M, powerlib_domain] theorem Hom3_04_eq {s : ℝ} (hs : 0 < s) :
    Hom3_04 s = 0 := by
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cHom3_04_eq (by decide +kernel)
  simp only [cHom3_04_eq, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [A10, A11, CM1_04, CM2_02, CM2_03, CM2_04, CM2_11, CM2_12, CM2_13, Hom3_04, JA_02,
    JA_03, JA_04, JB_02, JB_03, JB_04, T3_04_val hs, TV3_04]
  linear_combination (1 / 1 : ℝ) * h

/-- The certificate expression of `Hom3_11_eq`. -/
def cHom3_11_eq : PExpr := (.add (.add (.add (.add (.add (.mul (.atom [-8, 10, 1, 1] []) (.atom
    nJB_11 eJB_11)) (.mul (.atom [8, 10, -1, 1] []) (.atom nJA_11 eJA_11))) (.mul (.atom [-2] [])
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
    [-1] []) (.atom nTV3_12 eTV3_12)) (.mul (.atom [-8, 10, 1, 1] []) (.atom nJB_12 eJB_12))) (.mul
    (.atom [8, 10, -1, 1] []) (.atom nJA_12 eJA_12))) (.mul (.atom [-2] []) (.atom nCM2_21
    eCM2_21))) (.mul (.mul (.atom [2] []) (.atom nCM2_20 eCM2_20)) (.atom nJA_02 eJA_02))) (.mul
    (.mul (.atom [1] []) (.atom nCM2_11 eCM2_11)) (.atom nJB_02 eJB_02))) (.mul (.mul (.atom [1] [])
    (.atom nCM2_11 eCM2_11)) (.atom nJA_11 eJA_11))) (.mul (.atom [3] []) (.atom nCM2_03 eCM2_03)))
    (.mul (.mul (.atom [2] []) (.atom nCM2_02 eCM2_02)) (.atom nJB_11 eJB_11))) (.mul (.mul (.atom
    [-1] []) (.atom nA11 eA11)) (.atom nCM2_12 eCM2_12))) (.mul (.mul (.atom [-1] []) (.atom nA10
    eA10)) (.atom nCM1_12 eCM1_12)))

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
    (.add (.add (.mul (.atom [-1] []) (.atom nTV3_13 eTV3_13)) (.mul (.atom [-8, 10, 1, 1] [])
    (.atom nJB_13 eJB_13))) (.mul (.atom [8, 10, -1, 1] []) (.atom nJA_13 eJA_13))) (.mul (.atom
    [-2] []) (.atom nCM2_22 eCM2_22))) (.mul (.mul (.atom [2] []) (.atom nCM2_21 eCM2_21)) (.atom
    nJA_02 eJA_02))) (.mul (.mul (.atom [2] []) (.atom nCM2_20 eCM2_20)) (.atom nJA_03 eJA_03)))
    (.mul (.mul (.atom [2] []) (.atom nCM2_12 eCM2_12)) (.atom nJB_02 eJB_02))) (.mul (.mul (.atom
    [1] []) (.atom nCM2_12 eCM2_12)) (.atom nJA_11 eJA_11))) (.mul (.mul (.atom [1] []) (.atom
    nCM2_11 eCM2_11)) (.atom nJB_03 eJB_03))) (.mul (.mul (.atom [1] []) (.atom nCM2_11 eCM2_11))
    (.atom nJA_12 eJA_12))) (.mul (.atom [4] []) (.atom nCM2_04 eCM2_04))) (.mul (.mul (.atom [3]
    []) (.atom nCM2_03 eCM2_03)) (.atom nJB_11 eJB_11))) (.mul (.mul (.atom [2] []) (.atom nCM2_02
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
def cHom3_20_eq : PExpr := (.add (.add (.add (.add (.mul (.atom [-8, 10, 1, 1] []) (.atom nJB_20
    eJB_20)) (.mul (.atom [8, 10, -1, 1] []) (.atom nJA_20 eJA_20))) (.mul (.atom [1] []) (.atom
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
    [-1] []) (.atom nTV3_21 eTV3_21)) (.mul (.atom [-8, 10, 1, 1] []) (.atom nJB_21 eJB_21))) (.mul
    (.atom [8, 10, -1, 1] []) (.atom nJA_21 eJA_21))) (.mul (.atom [-3] []) (.atom nCM2_30
    eCM2_30))) (.mul (.mul (.atom [2] []) (.atom nCM2_20 eCM2_20)) (.atom nJA_11 eJA_11))) (.mul
    (.atom [2] []) (.atom nCM2_12 eCM2_12))) (.mul (.mul (.atom [1] []) (.atom nCM2_11 eCM2_11))
    (.atom nJB_11 eJB_11))) (.mul (.mul (.atom [1] []) (.atom nCM2_11 eCM2_11)) (.atom nJA_20
    eJA_20))) (.mul (.mul (.atom [2] []) (.atom nCM2_02 eCM2_02)) (.atom nJB_20 eJB_20))) (.mul
    (.mul (.atom [-1] []) (.atom nA11 eA11)) (.atom nCM2_21 eCM2_21))) (.mul (.mul (.atom [-1] [])
    (.atom nA10 eA10)) (.atom nCM1_21 eCM1_21)))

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
    (.add (.add (.add (.add (.mul (.atom [-1] []) (.atom nTV3_22 eTV3_22)) (.mul (.atom [-8, 10, 1,
    1] []) (.atom nJB_22 eJB_22))) (.mul (.atom [8, 10, -1, 1] []) (.atom nJA_22 eJA_22))) (.mul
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
    nTV3_30 eTV3_30)) (.mul (.atom [-8, 10, 1, 1] []) (.atom nJB_30 eJB_30))) (.mul (.atom [8, 10,
    -1, 1] []) (.atom nJA_30 eJA_30))) (.mul (.atom [1] []) (.atom nCM2_21 eCM2_21))) (.mul (.mul
    (.atom [2] []) (.atom nCM2_20 eCM2_20)) (.atom nJA_20 eJA_20))) (.mul (.mul (.atom [1] [])
    (.atom nCM2_11 eCM2_11)) (.atom nJB_20 eJB_20))) (.mul (.mul (.atom [-1] []) (.atom nA11 eA11))
    (.atom nCM2_30 eCM2_30))) (.mul (.mul (.atom [-1] []) (.atom nA10 eA10)) (.atom nCM1_30
    eCM1_30)))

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
    (.add (.add (.mul (.atom [-1] []) (.atom nTV3_31 eTV3_31)) (.mul (.atom [-8, 10, 1, 1] [])
    (.atom nJB_31 eJB_31))) (.mul (.atom [8, 10, -1, 1] []) (.atom nJA_31 eJA_31))) (.mul (.atom
    [-4] []) (.atom nCM2_40 eCM2_40))) (.mul (.mul (.atom [3] []) (.atom nCM2_30 eCM2_30)) (.atom
    nJA_11 eJA_11))) (.mul (.atom [2] []) (.atom nCM2_22 eCM2_22))) (.mul (.mul (.atom [1] [])
    (.atom nCM2_21 eCM2_21)) (.atom nJB_11 eJB_11))) (.mul (.mul (.atom [2] []) (.atom nCM2_21
    eCM2_21)) (.atom nJA_20 eJA_20))) (.mul (.mul (.atom [2] []) (.atom nCM2_20 eCM2_20)) (.atom
    nJA_21 eJA_21))) (.mul (.mul (.atom [2] []) (.atom nCM2_12 eCM2_12)) (.atom nJB_20 eJB_20)))
    (.mul (.mul (.atom [1] []) (.atom nCM2_11 eCM2_11)) (.atom nJB_21 eJB_21))) (.mul (.mul (.atom
    [1] []) (.atom nCM2_11 eCM2_11)) (.atom nJA_30 eJA_30))) (.mul (.mul (.atom [2] []) (.atom
    nCM2_02 eCM2_02)) (.atom nJB_30 eJB_30))) (.mul (.mul (.atom [-1] []) (.atom nA11 eA11)) (.atom
    nCM2_31 eCM2_31))) (.mul (.mul (.atom [-1] []) (.atom nA10 eA10)) (.atom nCM1_31 eCM1_31)))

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
    []) (.atom nTV3_40 eTV3_40)) (.mul (.atom [-8, 10, 1, 1] []) (.atom nJB_40 eJB_40))) (.mul
    (.atom [8, 10, -1, 1] []) (.atom nJA_40 eJA_40))) (.mul (.atom [1] []) (.atom nCM2_31 eCM2_31)))
    (.mul (.mul (.atom [3] []) (.atom nCM2_30 eCM2_30)) (.atom nJA_20 eJA_20))) (.mul (.mul (.atom
    [1] []) (.atom nCM2_21 eCM2_21)) (.atom nJB_20 eJB_20))) (.mul (.mul (.atom [2] []) (.atom
    nCM2_20 eCM2_20)) (.atom nJA_30 eJA_30))) (.mul (.mul (.atom [1] []) (.atom nCM2_11 eCM2_11))
    (.atom nJB_30 eJB_30))) (.mul (.mul (.atom [-1] []) (.atom nA11 eA11)) (.atom nCM2_40 eCM2_40)))
    (.mul (.mul (.atom [-1] []) (.atom nA10 eA10)) (.atom nCM1_40 eCM1_40)))

@[tmio M, powerlib_domain] theorem Hom3_40_eq {s : ℝ} (hs : 0 < s) :
    Hom3_40 s = 0 := by
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cHom3_40_eq (by decide +kernel)
  simp only [cHom3_40_eq, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [A10, A11, CM1_40, CM2_11, CM2_20, CM2_21, CM2_30, CM2_31, CM2_40, Hom3_40, JA_20,
    JA_30, JA_40, JB_20, JB_30, JB_40, T3_40_val hs, TV3_40]
  linear_combination (1 / 1 : ℝ) * h


end BautinW3
end VSM
end powerlib.GFM.Line
