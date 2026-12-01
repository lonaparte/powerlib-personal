import theorem.GridTiedConverter.GFM.HopfBautinW2DataTruncationCertificatesT2Row4

noncomputable section
namespace powerlib.GFM.Line.VSM
namespace BautinW2
open powerlib.Dynamics.PolyCertificate Dynamics.Degenerate.PlanarFocus

@[tmio M, powerlib_domain] theorem T2_50_val {s : ℝ} (hs : 0 < s) :
    T2_50 s = TV2_50 s := by
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cT2_50_val (by decide +kernel)
  simp only [cT2_50_val, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [CA_20, CA_30, CA_40, Sa2_a3_50, Sa2_l0_l0_l0_50, Sa4_l0_50, T2_50, TV2_50]
  linear_combination (1 / 6 : ℝ) * h

/-- The certificate expression of `T3_03_val`. -/
def cT3_03_val : PExpr := (.add (.atom [-729, 0, -2430, 0, -2943, 0, -1540, 0, -327, 0, -30, 0, -1]
    []) (.mul (.atom [-6] []) (.atom nTV3_03 eTV3_03)))


end BautinW2
end VSM
end powerlib.GFM.Line
