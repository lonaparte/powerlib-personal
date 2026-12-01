import theorem.GridTiedConverter.GFM.HopfBautinW2DataTruncationCertificatesT2Row3

noncomputable section
namespace powerlib.GFM.Line.VSM
namespace BautinW2
open powerlib.Dynamics.PolyCertificate Dynamics.Degenerate.PlanarFocus

@[tmio M, powerlib_domain] theorem T2_40_val {s : ℝ} (hs : 0 < s) :
    T2_40 s = TV2_40 s := by
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cT2_40_val (by decide +kernel)
  simp only [cT2_40_val, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [CA_20, CA_30, Sa2_a2_40, Sa3_l0_40, Sl0_l0_l0_l0_40, T2_40, TV2_40]
  linear_combination (1 / 24 : ℝ) * h

/-- The certificate expression of `T2_41_val`. -/
def cT2_41_val : PExpr := (.add (.add (.add (.add (.add (.add (.mul (.atom [-6] []) (.atom nTV2_41
    eTV2_41)) (.mul (.atom [-54, 0, -60, 0, -6] []) (.atom nCA_40 eCA_40))) (.mul (.atom [-54, 0,
    -60, 0, -6] []) (.atom nCA_31 eCA_31))) (.mul (.atom [2187, 0, 7290, 0, 8829, 0, 4620, 0, 981,
    0, 90, 0, 3] []) (.atom nCA_20 eCA_20))) (.mul (.mul (.atom [-6] []) (.atom nCA_20 eCA_20))
    (.atom nCA_21 eCA_21))) (.mul (.atom [729, 0, 2430, 0, 2943, 0, 1540, 0, 327, 0, 30, 0, 1] [])
    (.atom nCA_11 eCA_11))) (.mul (.mul (.atom [-6] []) (.atom nCA_11 eCA_11)) (.atom nCA_30
    eCA_30)))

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
    (.atom [-54, 0, -60, 0, -6] []) (.atom nCA_40 eCA_40))) (.mul (.atom [729, 0, 2430, 0, 2943, 0,
    1540, 0, 327, 0, 30, 0, 1] []) (.atom nCA_20 eCA_20))) (.mul (.mul (.atom [-6] []) (.atom nCA_20
    eCA_20)) (.atom nCA_30 eCA_30)))


end BautinW2
end VSM
end powerlib.GFM.Line
