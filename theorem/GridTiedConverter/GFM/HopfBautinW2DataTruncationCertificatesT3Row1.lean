import theorem.GridTiedConverter.GFM.HopfBautinW2DataTruncationCertificatesT3Row0

/-! # The line `w = 2` of the zero-current Hopf boundary, part `TruncationCertificatesT3Row1`

Part `TruncationCertificatesT3Row1` of the proof split of
`theorem.GridTiedConverter.GFM.HopfBautinW2Data`. The data are exact rational functions of `s`
(integer numerators over products of powers of `bases`); the certificate modules prove the
identities between them from `Dynamics.PolyCertificate.PExpr` certificate expressions whose value
the kernel evaluates (`PExpr.val_eq_zero`, `decide +kernel`), or by `field_simp` and `ring`.

Source: proof split of `theorem.GridTiedConverter.GFM.HopfBautinW2Data`; the model boundary, the
literature and the complete results are stated in the header of
`theorem.GridTiedConverter.GFM.HopfBautinW2DataManifold`.

Results
* `T3_12_val` — `T3_12 s = TV3_12 s`
* `cT3_13_val` — The certificate expression of `T3_13_val`.
* `T3_13_val` — `T3_13 s = TV3_13 s`
* `cT3_14_val` — The certificate expression of `T3_14_val`.
* `T3_14_val` — `T3_14 s = TV3_14 s`
* `cT3_21_val` — The certificate expression of `T3_21_val`.

Scope.
* One proof step of `theorem.GridTiedConverter.GFM.HopfBautinW2Data`; the model boundary is stated
  in `theorem.GridTiedConverter.GFM.HopfBautinW2DataManifold`.
-/

noncomputable section
namespace powerlib.GFM.Line.VSM
namespace BautinW2
open powerlib.Dynamics.PolyCertificate Dynamics.Degenerate.PlanarFocus

@[tmio M, powerlib_domain] theorem T3_12_val {s : ℝ} (hs : 0 < s) :
    T3_12 s = TV3_12 s := by
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cT3_12_val (by decide +kernel)
  simp only [cT3_12_val, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [Sl0_l0_l0_12, T3_12, TV3_12]
  linear_combination (1 / 2 : ℝ) * h

/-- The certificate expression of `T3_13_val`. -/
def cT3_13_val : PExpr := (.add (.add (.mul (.atom [-2] []) (.atom nTV3_13 eTV3_13)) (.mul (.atom
    [-81, 0, -180, 0, -118, 0, -20, 0, -1] []) (.atom nCA_11 eCA_11))) (.mul (.atom [-162, 0, -360,
    0, -236, 0, -40, 0, -2] []) (.atom nCA_02 eCA_02)))

@[tmio M, powerlib_domain] theorem T3_13_val {s : ℝ} (hs : 0 < s) :
    T3_13 s = TV3_13 s := by
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cT3_13_val (by decide +kernel)
  simp only [cT3_13_val, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [CA_02, CA_11, Sa2_l0_l0_13, T3_13, TV3_13]
  linear_combination (1 / 2 : ℝ) * h

/-- The certificate expression of `T3_14_val`. -/
def cT3_14_val : PExpr := (.add (.add (.add (.add (.add (.atom [59049, 0, 328050, 0, 761805, 0,
    955800, 0, 700290, 0, 304300, 0, 77810, 0, 11800, 0, 1045, 0, 50, 0, 1] []) (.mul (.atom [-24]
    []) (.atom nTV3_14 eTV3_14))) (.mul (.atom [-972, 0, -2160, 0, -1416, 0, -240, 0, -12] [])
    (.atom nCA_12 eCA_12))) (.mul (.atom [-1944, 0, -4320, 0, -2832, 0, -480, 0, -24] []) (.atom
    nCA_03 eCA_03))) (.mul (.mul (.atom [-216, 0, -240, 0, -24] []) (.atom nCA_02 eCA_02)) (.atom
    nCA_11 eCA_11))) (.mul (.atom [-108, 0, -120, 0, -12] []) (.pow (.atom nCA_02 eCA_02) 2)))

@[tmio M, powerlib_domain] theorem T3_14_val {s : ℝ} (hs : 0 < s) :
    T3_14 s = TV3_14 s := by
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cT3_14_val (by decide +kernel)
  simp only [cT3_14_val, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [CA_02, CA_03, CA_11, CA_12, Sa2_a2_l0_14, Sa3_l0_l0_14, Sl0_l0_l0_l0_l0_14, T3_14,
    TV3_14]
  linear_combination (1 / 24 : ℝ) * h

/-- The certificate expression of `T3_21_val`. -/
def cT3_21_val : PExpr := (.add (.atom [-729, 0, -2430, 0, -2943, 0, -1540, 0, -327, 0, -30, 0, -1]
    []) (.mul (.atom [-2] []) (.atom nTV3_21 eTV3_21)))


end BautinW2
end VSM
end powerlib.GFM.Line
