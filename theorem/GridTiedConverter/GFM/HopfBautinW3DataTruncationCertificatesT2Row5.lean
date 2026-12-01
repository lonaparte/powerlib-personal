import theorem.GridTiedConverter.GFM.HopfBautinW3DataTruncationCertificatesT2Row4

noncomputable section
namespace powerlib.GFM.Line.VSM
namespace BautinW3
open powerlib.Dynamics.PolyCertificate Dynamics.Degenerate.PlanarFocus

/-- The certificate expression of `T2_50_val`. -/
def cT2_50_val : PExpr := (.add (.add (.add (.mul (.atom [-6] []) (.atom nTV2_50 eTV2_50)) (.mul
    (.atom [-384, 0, -120, 0, -6] []) (.atom nCA_40 eCA_40))) (.mul (.atom [262144, 0, 245760, 0,
    89088, 0, 15680, 0, 1392, 0, 60, 0, 1] []) (.atom nCA_20 eCA_20))) (.mul (.mul (.atom [-6] [])
    (.atom nCA_20 eCA_20)) (.atom nCA_30 eCA_30)))

@[tmio M, powerlib_domain] theorem T2_50_val {s : ℝ} (hs : 0 < s) :
    T2_50 s = TV2_50 s := by
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cT2_50_val (by decide +kernel)
  simp only [cT2_50_val, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [CA_20, CA_30, CA_40, Sa2_a3_50, Sa2_l0_l0_l0_50, Sa4_l0_50, T2_50, TV2_50]
  linear_combination (1 / 6 : ℝ) * h

end BautinW3
end VSM
end powerlib.GFM.Line

