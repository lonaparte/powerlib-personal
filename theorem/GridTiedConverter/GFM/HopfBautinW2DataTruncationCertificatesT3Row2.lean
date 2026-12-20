import theorem.GridTiedConverter.GFM.HopfBautinW2DataTruncationCertificatesT3Row1

/-! # The line `w = 2` of the zero-current Hopf boundary, part `TruncationCertificatesT3Row2`

Part `TruncationCertificatesT3Row2` of the proof split of
`theorem.GridTiedConverter.GFM.HopfBautinW2Data`. The data are exact rational functions of `s`
(integer numerators over products of powers of `bases`); the certificate modules prove the
identities between them from `Dynamics.PolyCertificate.PExpr` certificate expressions whose value
the kernel evaluates (`PExpr.val_eq_zero`, `decide +kernel`), or by `field_simp` and `ring`.

Source: proof split of `theorem.GridTiedConverter.GFM.HopfBautinW2Data`; the model boundary, the
literature and the complete results are stated in the header of
`theorem.GridTiedConverter.GFM.HopfBautinW2DataManifold`.

Results
* `T3_21_val` — `T3_21 s = TV3_21 s`
* `cT3_22_val` — The certificate expression of `T3_22_val`.
* `T3_22_val` — `T3_22 s = TV3_22 s`
* `cT3_23_val` — The certificate expression of `T3_23_val`.
* `T3_23_val` — `T3_23 s = TV3_23 s`
* `cT3_30_val` — The certificate expression of `T3_30_val`.

Scope.
* One proof step of `theorem.GridTiedConverter.GFM.HopfBautinW2Data`; the model boundary is stated
  in `theorem.GridTiedConverter.GFM.HopfBautinW2DataManifold`.
-/

noncomputable section
namespace powerlib.GFM.Line.VSM
namespace BautinW2
open powerlib.Dynamics.PolyCertificate Dynamics.Degenerate.PlanarFocus

@[tmio M, powerlib_domain] theorem T3_21_val {s : ℝ} (hs : 0 < s) :
    T3_21 s = TV3_21 s := by
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cT3_21_val (by decide +kernel)
  simp only [cT3_21_val, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [Sl0_l0_l0_21, T3_21, TV3_21]
  linear_combination (1 / 2 : ℝ) * h

/-- The certificate expression of `T3_22_val`. -/
def cT3_22_val : PExpr := (.add (.add (.add (.mul (.atom [-2] []) (.atom nTV3_22 eTV3_22)) (.mul
    (.atom [-81, 0, -180, 0, -118, 0, -20, 0, -1] []) (.atom nCA_20 eCA_20))) (.mul (.atom [-162, 0,
    -360, 0, -236, 0, -40, 0, -2] []) (.atom nCA_11 eCA_11))) (.mul (.atom [-81, 0, -180, 0, -118,
    0, -20, 0, -1] []) (.atom nCA_02 eCA_02)))

@[tmio M, powerlib_domain] theorem T3_22_val {s : ℝ} (hs : 0 < s) :
    T3_22 s = TV3_22 s := by
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cT3_22_val (by decide +kernel)
  simp only [cT3_22_val, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [CA_02, CA_11, CA_20, Sa2_l0_l0_22, T3_22, TV3_22]
  linear_combination (1 / 2 : ℝ) * h

/-- The certificate expression of `T3_23_val`. -/
def cT3_23_val : PExpr := (.add (.add (.add (.add (.add (.add (.add (.atom [59049, 0, 328050, 0,
    761805, 0, 955800, 0, 700290, 0, 304300, 0, 77810, 0, 11800, 0, 1045, 0, 50, 0, 1] []) (.mul
    (.atom [-12] []) (.atom nTV3_23 eTV3_23))) (.mul (.atom [-486, 0, -1080, 0, -708, 0, -120, 0,
    -6] []) (.atom nCA_21 eCA_21))) (.mul (.atom [-972, 0, -2160, 0, -1416, 0, -240, 0, -12] [])
    (.atom nCA_12 eCA_12))) (.mul (.atom [-54, 0, -60, 0, -6] []) (.pow (.atom nCA_11 eCA_11) 2)))
    (.mul (.atom [-486, 0, -1080, 0, -708, 0, -120, 0, -6] []) (.atom nCA_03 eCA_03))) (.mul (.mul
    (.atom [-108, 0, -120, 0, -12] []) (.atom nCA_02 eCA_02)) (.atom nCA_20 eCA_20))) (.mul (.mul
    (.atom [-108, 0, -120, 0, -12] []) (.atom nCA_02 eCA_02)) (.atom nCA_11 eCA_11)))

@[tmio M, powerlib_domain] theorem T3_23_val {s : ℝ} (hs : 0 < s) :
    T3_23 s = TV3_23 s := by
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cT3_23_val (by decide +kernel)
  simp only [cT3_23_val, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [CA_02, CA_03, CA_11, CA_12, CA_20, CA_21, Sa2_a2_l0_23, Sa3_l0_l0_23,
    Sl0_l0_l0_l0_l0_23, T3_23, TV3_23]
  linear_combination (1 / 12 : ℝ) * h

/-- The certificate expression of `T3_30_val`. -/
def cT3_30_val : PExpr := (.add (.atom [-729, 0, -2430, 0, -2943, 0, -1540, 0, -327, 0, -30, 0, -1]
    []) (.mul (.atom [-6] []) (.atom nTV3_30 eTV3_30)))


end BautinW2
end VSM
end powerlib.GFM.Line
