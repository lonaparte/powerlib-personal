import theorem.GridTiedConverter.GFM.HopfBautinW2DataTruncationCertificatesT3Row2

/-! # The line `w = 2` of the zero-current Hopf boundary, part `TruncationCertificatesT3Row3`

Part `TruncationCertificatesT3Row3` of the proof split of
`theorem.GridTiedConverter.GFM.HopfBautinW2Data`. The data are exact rational functions of `s`
(integer numerators over products of powers of `bases`); the certificate modules prove the
identities between them from `Dynamics.PolyCertificate.PExpr` certificate expressions whose value
the kernel evaluates (`PExpr.val_eq_zero`, `decide +kernel`), or by `field_simp` and `ring`.

Source: proof split of `theorem.GridTiedConverter.GFM.HopfBautinW2Data`; the model boundary, the
literature and the complete results are stated in the header of
`theorem.GridTiedConverter.GFM.HopfBautinW2DataManifold`.

Results
* `T3_30_val` — `T3_30 s = TV3_30 s`
* `cT3_31_val` — The certificate expression of `T3_31_val`.
* `T3_31_val` — `T3_31 s = TV3_31 s`
* `cT3_32_val` — The certificate expression of `T3_32_val`.
* `T3_32_val` — `T3_32 s = TV3_32 s`
* `cT3_40_val` — The certificate expression of `T3_40_val`.

Scope.
* One proof step of `theorem.GridTiedConverter.GFM.HopfBautinW2Data`; the model boundary is stated
  in `theorem.GridTiedConverter.GFM.HopfBautinW2DataManifold`.
-/

noncomputable section
namespace powerlib.GFM.Line.VSM
namespace BautinW2
open powerlib.Dynamics.PolyCertificate Dynamics.Degenerate.PlanarFocus

@[tmio M, powerlib_domain] theorem T3_30_val {s : ℝ} (hs : 0 < s) :
    T3_30 s = TV3_30 s := by
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cT3_30_val (by decide +kernel)
  simp only [cT3_30_val, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [Sl0_l0_l0_30, T3_30, TV3_30]
  linear_combination (1 / 6 : ℝ) * h

/-- The certificate expression of `T3_31_val`. -/
def cT3_31_val : PExpr := (.add (.add (.mul (.atom [-2] []) (.atom nTV3_31 eTV3_31)) (.mul (.atom
    [-162, 0, -360, 0, -236, 0, -40, 0, -2] []) (.atom nCA_20 eCA_20))) (.mul (.atom [-81, 0, -180,
    0, -118, 0, -20, 0, -1] []) (.atom nCA_11 eCA_11)))

@[tmio M, powerlib_domain] theorem T3_31_val {s : ℝ} (hs : 0 < s) :
    T3_31 s = TV3_31 s := by
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cT3_31_val (by decide +kernel)
  simp only [cT3_31_val, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [CA_11, CA_20, Sa2_l0_l0_31, T3_31, TV3_31]
  linear_combination (1 / 2 : ℝ) * h

/-- The certificate expression of `T3_32_val`. -/
def cT3_32_val : PExpr := (.add (.add (.add (.add (.add (.add (.add (.atom [59049, 0, 328050, 0,
    761805, 0, 955800, 0, 700290, 0, 304300, 0, 77810, 0, 11800, 0, 1045, 0, 50, 0, 1] []) (.mul
    (.atom [-12] []) (.atom nTV3_32 eTV3_32))) (.mul (.atom [-486, 0, -1080, 0, -708, 0, -120, 0,
    -6] []) (.atom nCA_30 eCA_30))) (.mul (.atom [-972, 0, -2160, 0, -1416, 0, -240, 0, -12] [])
    (.atom nCA_21 eCA_21))) (.mul (.atom [-486, 0, -1080, 0, -708, 0, -120, 0, -6] []) (.atom nCA_12
    eCA_12))) (.mul (.mul (.atom [-108, 0, -120, 0, -12] []) (.atom nCA_11 eCA_11)) (.atom nCA_20
    eCA_20))) (.mul (.atom [-54, 0, -60, 0, -6] []) (.pow (.atom nCA_11 eCA_11) 2))) (.mul (.mul
    (.atom [-108, 0, -120, 0, -12] []) (.atom nCA_02 eCA_02)) (.atom nCA_20 eCA_20)))

@[tmio M, powerlib_domain] theorem T3_32_val {s : ℝ} (hs : 0 < s) :
    T3_32 s = TV3_32 s := by
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cT3_32_val (by decide +kernel)
  simp only [cT3_32_val, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [CA_02, CA_11, CA_12, CA_20, CA_21, CA_30, Sa2_a2_l0_32, Sa3_l0_l0_32,
    Sl0_l0_l0_l0_l0_32, T3_32, TV3_32]
  linear_combination (1 / 12 : ℝ) * h

/-- The certificate expression of `T3_40_val`. -/
def cT3_40_val : PExpr := (.add (.mul (.atom [-2] []) (.atom nTV3_40 eTV3_40)) (.mul (.atom [-81, 0,
    -180, 0, -118, 0, -20, 0, -1] []) (.atom nCA_20 eCA_20)))


end BautinW2
end VSM
end powerlib.GFM.Line
