import theorem.GridTiedConverter.GFM.HopfBautinW2DataLyapunovCertificatesCubic

/-! # The line `w = 2` of the zero-current Hopf boundary, part `LyapunovCertificatesQuintic`

Part `LyapunovCertificatesQuintic` of the proof split of
`theorem.GridTiedConverter.GFM.HopfBautinW2Data`. The data are exact rational functions of `s`
(integer numerators over products of powers of `bases`); the certificate modules prove the
identities between them from `Dynamics.PolyCertificate.PExpr` certificate expressions whose value
the kernel evaluates (`PExpr.val_eq_zero`, `decide +kernel`), or by `field_simp` and `ring`.

Source: proof split of `theorem.GridTiedConverter.GFM.HopfBautinW2Data`; the model boundary, the
literature and the complete results are stated in the header of
`theorem.GridTiedConverter.GFM.HopfBautinW2DataManifold`.

Results
* `cjet_r50` — The certificate expression of `jet_r50`.
* `jet_r50` — `(jet s).r50 1 = LY_r50 s`
* `cjet_r41` — The certificate expression of `jet_r41`.
* `jet_r41` — `(jet s).r41 1 = LY_r41 s`
* `cjet_r32` — The certificate expression of `jet_r32`.
* `jet_r32` — `(jet s).r32 1 = LY_r32 s`
* `cjet_r23` — The certificate expression of `jet_r23`.
* `jet_r23` — `(jet s).r23 1 = LY_r23 s`
* `cjet_r14` — The certificate expression of `jet_r14`.
* `jet_r14` — `(jet s).r14 1 = LY_r14 s`
* `cjet_r05` — The certificate expression of `jet_r05`.
* `jet_r05` — `(jet s).r05 1 = LY_r05 s`

Scope.
* One proof step of `theorem.GridTiedConverter.GFM.HopfBautinW2Data`; the model boundary is stated
  in `theorem.GridTiedConverter.GFM.HopfBautinW2DataManifold`.
-/

noncomputable section
namespace powerlib.GFM.Line.VSM
namespace BautinW2
open powerlib.Dynamics.PolyCertificate Dynamics.Degenerate.PlanarFocus

/-- The certificate expression of `jet_r50`. -/
def cjet_r50 : PExpr := (.add (.add (.add (.add (.add (.mul (.atom [-1] []) (.atom nLY_r50 eLY_r50))
    (.mul (.mul (.atom [1] []) (.atom nJB_30 eJB_30)) (.atom nLY_c21 eLY_c21))) (.mul (.mul (.atom
    [1] []) (.atom nJB_20 eJB_20)) (.atom nLY_d31 eLY_d31))) (.mul (.atom [2] []) (.atom nJA_40
    eJA_40))) (.mul (.mul (.atom [3] []) (.atom nJA_30 eJA_30)) (.atom nLY_c30 eLY_c30))) (.mul
    (.mul (.atom [4] []) (.atom nJA_20 eJA_20)) (.atom nLY_d40 eLY_d40)))

@[tmio M, powerlib_domain] theorem jet_r50 {s : ℝ} (hs : 0 < s) :
    (jet s).r50 1 = LY_r50 s := by
  rw [Jet5.r50, jet_c30 hs, jet_c21 hs, jet_d40 hs, jet_d31 hs]
  simp only [jet]
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cjet_r50 (by decide +kernel)
  simp only [cjet_r50, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [JA_20, JA_30, JA_40, JB_20, JB_30, LY_c21, LY_c30, LY_d31, LY_d40, LY_r50]
  linear_combination (1 / 1 : ℝ) * h

/-- The certificate expression of `jet_r41`. -/
def cjet_r41 : PExpr := (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (.atom
    [-1] []) (.atom nLY_r41 eLY_r41)) (.mul (.atom [2] []) (.atom nJB_40 eJB_40))) (.mul (.mul
    (.atom [2] []) (.atom nJB_30 eJB_30)) (.atom nLY_c12 eLY_c12))) (.mul (.mul (.atom [1] [])
    (.atom nJB_21 eJB_21)) (.atom nLY_c21 eLY_c21))) (.mul (.mul (.atom [2] []) (.atom nJB_20
    eJB_20)) (.atom nLY_d22 eLY_d22))) (.mul (.mul (.atom [1] []) (.atom nJB_11 eJB_11)) (.atom
    nLY_d31 eLY_d31))) (.mul (.atom [2] []) (.atom nJA_31 eJA_31))) (.mul (.mul (.atom [2] [])
    (.atom nJA_30 eJA_30)) (.atom nLY_c21 eLY_c21))) (.mul (.mul (.atom [3] []) (.atom nJA_21
    eJA_21)) (.atom nLY_c30 eLY_c30))) (.mul (.mul (.atom [3] []) (.atom nJA_20 eJA_20)) (.atom
    nLY_d31 eLY_d31))) (.mul (.mul (.atom [4] []) (.atom nJA_11 eJA_11)) (.atom nLY_d40 eLY_d40)))

@[tmio M, powerlib_domain] theorem jet_r41 {s : ℝ} (hs : 0 < s) :
    (jet s).r41 1 = LY_r41 s := by
  rw [Jet5.r41, jet_c30 hs, jet_c21 hs, jet_c12 hs, jet_d40 hs, jet_d31 hs, jet_d22 hs]
  simp only [jet]
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cjet_r41 (by decide +kernel)
  simp only [cjet_r41, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [JA_11, JA_20, JA_21, JA_30, JA_31, JB_11, JB_20, JB_21, JB_30, JB_40, LY_c12, LY_c21,
    LY_c30, LY_d22, LY_d31, LY_d40, LY_r41]
  linear_combination (1 / 1 : ℝ) * h

/-- The certificate expression of `jet_r32`. -/
def cjet_r32 : PExpr := (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add
    (.add (.add (.mul (.atom [-1] []) (.atom nLY_r32 eLY_r32)) (.mul (.atom [2] []) (.atom nJB_31
    eJB_31))) (.mul (.mul (.atom [3] []) (.atom nJB_30 eJB_30)) (.atom nLY_c03 eLY_c03))) (.mul
    (.mul (.atom [2] []) (.atom nJB_21 eJB_21)) (.atom nLY_c12 eLY_c12))) (.mul (.mul (.atom [3] [])
    (.atom nJB_20 eJB_20)) (.atom nLY_d13 eLY_d13))) (.mul (.mul (.atom [1] []) (.atom nJB_12
    eJB_12)) (.atom nLY_c21 eLY_c21))) (.mul (.mul (.atom [2] []) (.atom nJB_11 eJB_11)) (.atom
    nLY_d22 eLY_d22))) (.mul (.mul (.atom [1] []) (.atom nJB_02 eJB_02)) (.atom nLY_d31 eLY_d31)))
    (.mul (.mul (.atom [1] []) (.atom nJA_30 eJA_30)) (.atom nLY_c12 eLY_c12))) (.mul (.atom [2] [])
    (.atom nJA_22 eJA_22))) (.mul (.mul (.atom [2] []) (.atom nJA_21 eJA_21)) (.atom nLY_c21
    eLY_c21))) (.mul (.mul (.atom [2] []) (.atom nJA_20 eJA_20)) (.atom nLY_d22 eLY_d22))) (.mul
    (.mul (.atom [3] []) (.atom nJA_12 eJA_12)) (.atom nLY_c30 eLY_c30))) (.mul (.mul (.atom [3] [])
    (.atom nJA_11 eJA_11)) (.atom nLY_d31 eLY_d31))) (.mul (.mul (.atom [4] []) (.atom nJA_02
    eJA_02)) (.atom nLY_d40 eLY_d40)))

@[tmio M, powerlib_domain] theorem jet_r32 {s : ℝ} (hs : 0 < s) :
    (jet s).r32 1 = LY_r32 s := by
  rw [Jet5.r32, jet_c30 hs, jet_c21 hs, jet_c12 hs, jet_c03 hs, jet_d40 hs, jet_d31 hs, jet_d22 hs,
    jet_d13 hs]
  simp only [jet]
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cjet_r32 (by decide +kernel)
  simp only [cjet_r32, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [JA_02, JA_11, JA_12, JA_20, JA_21, JA_22, JA_30, JB_02, JB_11, JB_12, JB_20, JB_21,
    JB_30, JB_31, LY_c03, LY_c12, LY_c21, LY_c30, LY_d13, LY_d22, LY_d31, LY_d40, LY_r32]
  linear_combination (1 / 1 : ℝ) * h

/-- The certificate expression of `jet_r23`. -/
def cjet_r23 : PExpr := (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add
    (.add (.mul (.atom [-1] []) (.atom nLY_r23 eLY_r23)) (.mul (.atom [2] []) (.atom nJB_22
    eJB_22))) (.mul (.mul (.atom [3] []) (.atom nJB_21 eJB_21)) (.atom nLY_c03 eLY_c03))) (.mul
    (.mul (.atom [2] []) (.atom nJB_12 eJB_12)) (.atom nLY_c12 eLY_c12))) (.mul (.mul (.atom [3] [])
    (.atom nJB_11 eJB_11)) (.atom nLY_d13 eLY_d13))) (.mul (.mul (.atom [1] []) (.atom nJB_03
    eJB_03)) (.atom nLY_c21 eLY_c21))) (.mul (.mul (.atom [2] []) (.atom nJB_02 eJB_02)) (.atom
    nLY_d22 eLY_d22))) (.mul (.mul (.atom [1] []) (.atom nJA_21 eJA_21)) (.atom nLY_c12 eLY_c12)))
    (.mul (.mul (.atom [1] []) (.atom nJA_20 eJA_20)) (.atom nLY_d13 eLY_d13))) (.mul (.atom [2] [])
    (.atom nJA_13 eJA_13))) (.mul (.mul (.atom [2] []) (.atom nJA_12 eJA_12)) (.atom nLY_c21
    eLY_c21))) (.mul (.mul (.atom [2] []) (.atom nJA_11 eJA_11)) (.atom nLY_d22 eLY_d22))) (.mul
    (.mul (.atom [3] []) (.atom nJA_03 eJA_03)) (.atom nLY_c30 eLY_c30))) (.mul (.mul (.atom [3] [])
    (.atom nJA_02 eJA_02)) (.atom nLY_d31 eLY_d31)))

@[tmio M, powerlib_domain] theorem jet_r23 {s : ℝ} (hs : 0 < s) :
    (jet s).r23 1 = LY_r23 s := by
  rw [Jet5.r23, jet_c30 hs, jet_c21 hs, jet_c12 hs, jet_c03 hs, jet_d31 hs, jet_d22 hs, jet_d13 hs]
  simp only [jet]
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cjet_r23 (by decide +kernel)
  simp only [cjet_r23, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [JA_02, JA_03, JA_11, JA_12, JA_13, JA_20, JA_21, JB_02, JB_03, JB_11, JB_12, JB_21,
    JB_22, LY_c03, LY_c12, LY_c21, LY_c30, LY_d13, LY_d22, LY_d31, LY_r23]
  linear_combination (1 / 1 : ℝ) * h

/-- The certificate expression of `jet_r14`. -/
def cjet_r14 : PExpr := (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (.atom [-1] [])
    (.atom nLY_r14 eLY_r14)) (.mul (.atom [2] []) (.atom nJB_13 eJB_13))) (.mul (.mul (.atom [3] [])
    (.atom nJB_12 eJB_12)) (.atom nLY_c03 eLY_c03))) (.mul (.mul (.atom [2] []) (.atom nJB_03
    eJB_03)) (.atom nLY_c12 eLY_c12))) (.mul (.mul (.atom [3] []) (.atom nJB_02 eJB_02)) (.atom
    nLY_d13 eLY_d13))) (.mul (.mul (.atom [1] []) (.atom nJA_12 eJA_12)) (.atom nLY_c12 eLY_c12)))
    (.mul (.mul (.atom [1] []) (.atom nJA_11 eJA_11)) (.atom nLY_d13 eLY_d13))) (.mul (.atom [2] [])
    (.atom nJA_04 eJA_04))) (.mul (.mul (.atom [2] []) (.atom nJA_03 eJA_03)) (.atom nLY_c21
    eLY_c21))) (.mul (.mul (.atom [2] []) (.atom nJA_02 eJA_02)) (.atom nLY_d22 eLY_d22)))

@[tmio M, powerlib_domain] theorem jet_r14 {s : ℝ} (hs : 0 < s) :
    (jet s).r14 1 = LY_r14 s := by
  rw [Jet5.r14, jet_c21 hs, jet_c12 hs, jet_c03 hs, jet_d22 hs, jet_d13 hs]
  simp only [jet]
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cjet_r14 (by decide +kernel)
  simp only [cjet_r14, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [JA_02, JA_03, JA_04, JA_11, JA_12, JB_02, JB_03, JB_12, JB_13, LY_c03, LY_c12, LY_c21,
    LY_d13, LY_d22, LY_r14]
  linear_combination (1 / 1 : ℝ) * h

/-- The certificate expression of `jet_r05`. -/
def cjet_r05 : PExpr := (.add (.add (.add (.add (.mul (.atom [-1] []) (.atom nLY_r05 eLY_r05)) (.mul
    (.atom [2] []) (.atom nJB_04 eJB_04))) (.mul (.mul (.atom [3] []) (.atom nJB_03 eJB_03)) (.atom
    nLY_c03 eLY_c03))) (.mul (.mul (.atom [1] []) (.atom nJA_03 eJA_03)) (.atom nLY_c12 eLY_c12)))
    (.mul (.mul (.atom [1] []) (.atom nJA_02 eJA_02)) (.atom nLY_d13 eLY_d13)))

@[tmio M, powerlib_domain] theorem jet_r05 {s : ℝ} (hs : 0 < s) :
    (jet s).r05 1 = LY_r05 s := by
  rw [Jet5.r05, jet_c12 hs, jet_c03 hs, jet_d13 hs]
  simp only [jet]
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cjet_r05 (by decide +kernel)
  simp only [cjet_r05, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [JA_02, JA_03, JB_03, JB_04, LY_c03, LY_c12, LY_d13, LY_r05]
  linear_combination (1 / 1 : ℝ) * h

end BautinW2
end VSM
end powerlib.GFM.Line
