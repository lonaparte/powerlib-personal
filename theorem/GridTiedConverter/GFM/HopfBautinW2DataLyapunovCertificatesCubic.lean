import theorem.GridTiedConverter.GFM.HopfBautinW2DataHomologicalCertificates

/-! # The line `w = 2` of the zero-current Hopf boundary, part `LyapunovCertificatesCubic`

Part `LyapunovCertificatesCubic` of the proof split of
`theorem.GridTiedConverter.GFM.HopfBautinW2Data`. The data are exact rational functions of `s`
(integer numerators over products of powers of `bases`); the certificate modules prove the
identities between them from `Dynamics.PolyCertificate.PExpr` certificate expressions whose value
the kernel evaluates (`PExpr.val_eq_zero`, `decide +kernel`), or by `field_simp` and `ring`.

Source: proof split of `theorem.GridTiedConverter.GFM.HopfBautinW2Data`; the model boundary, the
literature and the complete results are stated in the header of
`theorem.GridTiedConverter.GFM.HopfBautinW2DataManifold`.

Results
* `jet_c30` … `jet_c03` (4 theorems; e.g. `jet_c30`: `(jet s).c30 1 = LY_c30 s`)
* `cjet_c21` … `cjet_c03` (3 definitions; e.g. `cjet_c21`: The certificate expression of `jet_c21`.)
* `cjet_d40` … `cjet_d13` (4 definitions; e.g. `cjet_d40`: The certificate expression of `jet_d40`.)
* `jet_d40` … `jet_d13` (4 theorems; e.g. `jet_d40`: `(jet s).d40 1 = LY_d40 s`)

Scope.
* One proof step of `theorem.GridTiedConverter.GFM.HopfBautinW2Data`; the model boundary is stated
  in `theorem.GridTiedConverter.GFM.HopfBautinW2DataManifold`.
-/

noncomputable section
namespace powerlib.GFM.Line.VSM
namespace BautinW2
open powerlib.Dynamics.PolyCertificate Dynamics.Degenerate.PlanarFocus

@[tmio M, powerlib_domain] theorem jet_c30 {s : ℝ} (hs : 0 < s) :
    (jet s).c30 1 = LY_c30 s := by
  rw [Jet.c30]
  simp only [jet]
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cjet_c30 (by decide +kernel)
  simp only [cjet_c30, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [JA_11, JB_02, JB_20, LY_c30]
  linear_combination (1 / 3 : ℝ) * h

/-- The certificate expression of `jet_c21`. -/
def cjet_c21 : PExpr := (.add (.mul (.atom [-1] []) (.atom nLY_c21 eLY_c21)) (.mul (.atom [-2] [])
    (.atom nJA_20 eJA_20)))

@[tmio M, powerlib_domain] theorem jet_c21 {s : ℝ} (hs : 0 < s) :
    (jet s).c21 1 = LY_c21 s := by
  rw [Jet.c21]
  simp only [jet]
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cjet_c21 (by decide +kernel)
  simp only [cjet_c21, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [JA_20, LY_c21]
  linear_combination (1 / 1 : ℝ) * h

/-- The certificate expression of `jet_c12`. -/
def cjet_c12 : PExpr := (.add (.mul (.atom [-1] []) (.atom nLY_c12 eLY_c12)) (.mul (.atom [2] [])
    (.atom nJB_02 eJB_02)))

@[tmio M, powerlib_domain] theorem jet_c12 {s : ℝ} (hs : 0 < s) :
    (jet s).c12 1 = LY_c12 s := by
  rw [Jet.c12]
  simp only [jet]
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cjet_c12 (by decide +kernel)
  simp only [cjet_c12, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [JB_02, LY_c12]
  linear_combination (1 / 1 : ℝ) * h

/-- The certificate expression of `jet_c03`. -/
def cjet_c03 : PExpr := (.add (.add (.add (.mul (.atom [-3] []) (.atom nLY_c03 eLY_c03)) (.mul
    (.atom [-2] []) (.atom nJB_11 eJB_11))) (.mul (.atom [-4] []) (.atom nJA_20 eJA_20))) (.mul
    (.atom [-2] []) (.atom nJA_02 eJA_02)))

@[tmio M, powerlib_domain] theorem jet_c03 {s : ℝ} (hs : 0 < s) :
    (jet s).c03 1 = LY_c03 s := by
  rw [Jet.c03]
  simp only [jet]
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cjet_c03 (by decide +kernel)
  simp only [cjet_c03, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [JA_02, JA_20, JB_11, LY_c03]
  linear_combination (1 / 3 : ℝ) * h

/-- The certificate expression of `jet_d40`. -/
def cjet_d40 : PExpr := (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add
    (.add (.add (.mul (.atom [-2] []) (.atom nLY_d40 eLY_d40)) (.mul (.atom [1] []) (.atom nJB_30
    eJB_30))) (.mul (.atom [1] []) (.atom nJB_12 eJB_12))) (.mul (.atom [-1] []) (.pow (.atom nJB_11
    eJB_11) 2))) (.mul (.mul (.atom [2] []) (.atom nJB_02 eJB_02)) (.atom nJB_20 eJB_20))) (.mul
    (.atom [2] []) (.pow (.atom nJB_02 eJB_02) 2))) (.mul (.atom [1] []) (.atom nJA_21 eJA_21)))
    (.mul (.mul (.atom [-3] []) (.atom nJA_20 eJA_20)) (.atom nJB_11 eJB_11))) (.mul (.atom [-2] [])
    (.pow (.atom nJA_20 eJA_20) 2))) (.mul (.mul (.atom [1] []) (.atom nJA_11 eJA_11)) (.atom nJB_20
    eJB_20))) (.mul (.mul (.atom [3] []) (.atom nJA_11 eJA_11)) (.atom nJB_02 eJB_02))) (.mul (.atom
    [1] []) (.pow (.atom nJA_11 eJA_11) 2))) (.mul (.atom [1] []) (.atom nJA_03 eJA_03))) (.mul
    (.mul (.atom [-1] []) (.atom nJA_02 eJA_02)) (.atom nJB_11 eJB_11))) (.mul (.mul (.atom [-2] [])
    (.atom nJA_02 eJA_02)) (.atom nJA_20 eJA_20)))

@[tmio M, powerlib_domain] theorem jet_d40 {s : ℝ} (hs : 0 < s) :
    (jet s).d40 1 = LY_d40 s := by
  rw [Jet.d40]
  simp only [jet]
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cjet_d40 (by decide +kernel)
  simp only [cjet_d40, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [JA_02, JA_03, JA_11, JA_20, JA_21, JB_02, JB_11, JB_12, JB_20, JB_30, LY_d40]
  linear_combination (1 / 2 : ℝ) * h

/-- The certificate expression of `jet_d31`. -/
def cjet_d31 : PExpr := (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul
    (.atom [-4] []) (.atom nLY_d31 eLY_d31)) (.mul (.atom [1] []) (.atom nJB_21 eJB_21))) (.mul
    (.mul (.atom [-1] []) (.atom nJB_11 eJB_11)) (.atom nJB_20 eJB_20))) (.mul (.atom [3] []) (.atom
    nJB_03 eJB_03))) (.mul (.mul (.atom [-1] []) (.atom nJB_02 eJB_02)) (.atom nJB_11 eJB_11)))
    (.mul (.atom [-5] []) (.atom nJA_30 eJA_30))) (.mul (.mul (.atom [-2] []) (.atom nJA_20 eJA_20))
    (.atom nJB_20 eJB_20))) (.mul (.mul (.atom [-16] []) (.atom nJA_20 eJA_20)) (.atom nJB_02
    eJB_02))) (.mul (.atom [1] []) (.atom nJA_12 eJA_12))) (.mul (.mul (.atom [-7] []) (.atom nJA_11
    eJA_11)) (.atom nJA_20 eJA_20))) (.mul (.mul (.atom [2] []) (.atom nJA_02 eJA_02)) (.atom nJB_02
    eJB_02))) (.mul (.mul (.atom [1] []) (.atom nJA_02 eJA_02)) (.atom nJA_11 eJA_11)))

@[tmio M, powerlib_domain] theorem jet_d31 {s : ℝ} (hs : 0 < s) :
    (jet s).d31 1 = LY_d31 s := by
  rw [Jet.d31]
  simp only [jet]
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cjet_d31 (by decide +kernel)
  simp only [cjet_d31, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [JA_02, JA_11, JA_12, JA_20, JA_30, JB_02, JB_03, JB_11, JB_20, JB_21, LY_d31]
  linear_combination (1 / 4 : ℝ) * h

/-- The certificate expression of `jet_d22`. -/
def cjet_d22 : PExpr := (.add (.add (.add (.add (.add (.add (.add (.add (.mul (.atom [-1] []) (.atom
    nLY_d22 eLY_d22)) (.mul (.atom [1] []) (.atom nJB_12 eJB_12))) (.mul (.atom [-1] []) (.pow
    (.atom nJB_11 eJB_11) 2))) (.mul (.atom [2] []) (.pow (.atom nJB_02 eJB_02) 2))) (.mul (.mul
    (.atom [-2] []) (.atom nJA_20 eJA_20)) (.atom nJB_11 eJB_11))) (.mul (.mul (.atom [1] []) (.atom
    nJA_11 eJA_11)) (.atom nJB_02 eJB_02))) (.mul (.atom [1] []) (.atom nJA_03 eJA_03))) (.mul (.mul
    (.atom [-1] []) (.atom nJA_02 eJA_02)) (.atom nJB_11 eJB_11))) (.mul (.mul (.atom [-2] [])
    (.atom nJA_02 eJA_02)) (.atom nJA_20 eJA_20)))

@[tmio M, powerlib_domain] theorem jet_d22 {s : ℝ} (hs : 0 < s) :
    (jet s).d22 1 = LY_d22 s := by
  rw [Jet.d22]
  simp only [jet]
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cjet_d22 (by decide +kernel)
  simp only [cjet_d22, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [JA_02, JA_03, JA_11, JA_20, JB_02, JB_11, JB_12, LY_d22]
  linear_combination (1 / 1 : ℝ) * h

/-- The certificate expression of `jet_d13`. -/
def cjet_d13 : PExpr := (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul
    (.atom [-4] []) (.atom nLY_d13 eLY_d13)) (.mul (.atom [-1] []) (.atom nJB_21 eJB_21))) (.mul
    (.mul (.atom [1] []) (.atom nJB_11 eJB_11)) (.atom nJB_20 eJB_20))) (.mul (.atom [5] []) (.atom
    nJB_03 eJB_03))) (.mul (.mul (.atom [-7] []) (.atom nJB_02 eJB_02)) (.atom nJB_11 eJB_11)))
    (.mul (.atom [-3] []) (.atom nJA_30 eJA_30))) (.mul (.mul (.atom [2] []) (.atom nJA_20 eJA_20))
    (.atom nJB_20 eJB_20))) (.mul (.mul (.atom [-16] []) (.atom nJA_20 eJA_20)) (.atom nJB_02
    eJB_02))) (.mul (.atom [-1] []) (.atom nJA_12 eJA_12))) (.mul (.mul (.atom [-1] []) (.atom
    nJA_11 eJA_11)) (.atom nJA_20 eJA_20))) (.mul (.mul (.atom [-2] []) (.atom nJA_02 eJA_02))
    (.atom nJB_02 eJB_02))) (.mul (.mul (.atom [-1] []) (.atom nJA_02 eJA_02)) (.atom nJA_11
    eJA_11)))

@[tmio M, powerlib_domain] theorem jet_d13 {s : ℝ} (hs : 0 < s) :
    (jet s).d13 1 = LY_d13 s := by
  rw [Jet.d13]
  simp only [jet]
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cjet_d13 (by decide +kernel)
  simp only [cjet_d13, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [JA_02, JA_11, JA_12, JA_20, JA_30, JB_02, JB_03, JB_11, JB_20, JB_21, LY_d13]
  linear_combination (1 / 4 : ℝ) * h

end BautinW2
end VSM
end powerlib.GFM.Line
