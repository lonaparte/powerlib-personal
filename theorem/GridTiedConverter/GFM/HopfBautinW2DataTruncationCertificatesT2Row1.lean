import theorem.GridTiedConverter.GFM.HopfBautinW2DataTruncationCertificatesT2Row0

/-! # The line `w = 2` of the zero-current Hopf boundary, part `TruncationCertificatesT2Row1`

Part `TruncationCertificatesT2Row1` of the proof split of
`theorem.GridTiedConverter.GFM.HopfBautinW2Data`. The data are exact rational functions of `s`
(integer numerators over products of powers of `bases`); the certificate modules prove the
identities between them from `Dynamics.PolyCertificate.PExpr` certificate expressions whose value
the kernel evaluates (`PExpr.val_eq_zero`, `decide +kernel`), or by `field_simp` and `ring`.

Source: proof split of `theorem.GridTiedConverter.GFM.HopfBautinW2Data`; the model boundary, the
literature and the complete results are stated in the header of
`theorem.GridTiedConverter.GFM.HopfBautinW2DataManifold`.

Results
* `T2_11_val` — `T2_11 s = TV2_11 s`
* `cT2_12_val` — The certificate expression of `T2_12_val`.
* `T2_12_val` — `T2_12 s = TV2_12 s`
* `cT2_13_val` — The certificate expression of `T2_13_val`.
* `T2_13_val` — `T2_13 s = TV2_13 s`
* `cT2_14_val` — The certificate expression of `T2_14_val`.
* `T2_14_val` — `T2_14 s = TV2_14 s`
* `cT2_20_val` — The certificate expression of `T2_20_val`.

Scope.
* One proof step of `theorem.GridTiedConverter.GFM.HopfBautinW2Data`; the model boundary is stated
  in `theorem.GridTiedConverter.GFM.HopfBautinW2DataManifold`.
-/

noncomputable section
namespace powerlib.GFM.Line.VSM
namespace BautinW2
open powerlib.Dynamics.PolyCertificate Dynamics.Degenerate.PlanarFocus

@[tmio M, powerlib_domain] theorem T2_11_val {s : ℝ} (hs : 0 < s) :
    T2_11 s = TV2_11 s := by
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cT2_11_val (by decide +kernel)
  simp only [cT2_11_val, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [Sl0_l0_11, T2_11, TV2_11]
  linear_combination (1 / 1 : ℝ) * h

/-- The certificate expression of `T2_12_val`. -/
def cT2_12_val : PExpr := (.add (.add (.mul (.atom [-1] []) (.atom nTV2_12 eTV2_12)) (.mul (.atom
    [-9, 0, -10, 0, -1] []) (.atom nCA_11 eCA_11))) (.mul (.atom [-9, 0, -10, 0, -1] []) (.atom
    nCA_02 eCA_02)))

@[tmio M, powerlib_domain] theorem T2_12_val {s : ℝ} (hs : 0 < s) :
    T2_12 s = TV2_12 s := by
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cT2_12_val (by decide +kernel)
  simp only [cT2_12_val, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [CA_02, CA_11, Sa2_l0_12, T2_12, TV2_12]
  linear_combination (1 / 1 : ℝ) * h

/-- The certificate expression of `T2_13_val`. -/
def cT2_13_val : PExpr := (.add (.add (.add (.add (.atom [6561, 0, 29160, 0, 51516, 0, 45720, 0,
    21286, 0, 5080, 0, 636, 0, 40, 0, 1] []) (.mul (.atom [-6] []) (.atom nTV2_13 eTV2_13))) (.mul
    (.atom [-54, 0, -60, 0, -6] []) (.atom nCA_12 eCA_12))) (.mul (.atom [-54, 0, -60, 0, -6] [])
    (.atom nCA_03 eCA_03))) (.mul (.mul (.atom [-6] []) (.atom nCA_02 eCA_02)) (.atom nCA_11
    eCA_11)))

@[tmio M, powerlib_domain] theorem T2_13_val {s : ℝ} (hs : 0 < s) :
    T2_13 s = TV2_13 s := by
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cT2_13_val (by decide +kernel)
  simp only [cT2_13_val, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [CA_02, CA_03, CA_11, CA_12, Sa2_a2_13, Sa3_l0_13, Sl0_l0_l0_l0_13, T2_13, TV2_13]
  linear_combination (1 / 6 : ℝ) * h

/-- The certificate expression of `T2_14_val`. -/
def cT2_14_val : PExpr := (.add (.add (.add (.add (.add (.add (.mul (.atom [-6] []) (.atom nTV2_14
    eTV2_14)) (.mul (.atom [-54, 0, -60, 0, -6] []) (.atom nCA_13 eCA_13))) (.mul (.atom [729, 0,
    2430, 0, 2943, 0, 1540, 0, 327, 0, 30, 0, 1] []) (.atom nCA_11 eCA_11))) (.mul (.atom [-54, 0,
    -60, 0, -6] []) (.atom nCA_04 eCA_04))) (.mul (.mul (.atom [-6] []) (.atom nCA_03 eCA_03))
    (.atom nCA_11 eCA_11))) (.mul (.atom [2187, 0, 7290, 0, 8829, 0, 4620, 0, 981, 0, 90, 0, 3] [])
    (.atom nCA_02 eCA_02))) (.mul (.mul (.atom [-6] []) (.atom nCA_02 eCA_02)) (.atom nCA_12
    eCA_12)))

@[tmio M, powerlib_domain] theorem T2_14_val {s : ℝ} (hs : 0 < s) :
    T2_14 s = TV2_14 s := by
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cT2_14_val (by decide +kernel)
  simp only [cT2_14_val, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [CA_02, CA_03, CA_04, CA_11, CA_12, CA_13, Sa2_a3_14, Sa2_l0_l0_l0_14, Sa4_l0_14, T2_14,
    TV2_14]
  linear_combination (1 / 6 : ℝ) * h

/-- The certificate expression of `T2_20_val`. -/
def cT2_20_val : PExpr := (.add (.atom [-81, 0, -180, 0, -118, 0, -20, 0, -1] []) (.mul (.atom [-2]
    []) (.atom nTV2_20 eTV2_20)))


end BautinW2
end VSM
end powerlib.GFM.Line
