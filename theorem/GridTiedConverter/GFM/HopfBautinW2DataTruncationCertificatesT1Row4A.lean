import theorem.GridTiedConverter.GFM.HopfBautinW2DataTruncationCertificatesT1Row3

noncomputable section
namespace powerlib.GFM.Line.VSM
namespace BautinW2
open powerlib.Dynamics.PolyCertificate Dynamics.Degenerate.PlanarFocus

@[tmio M, powerlib_domain] theorem T1_40_val {s : ℝ} (hs : 0 < s) :
    T1_40 s = TV1_40 s := by
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cT1_40_val (by decide +kernel)
  simp only [cT1_40_val, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [CA_20, CA_30, CM1_20, CM2_20, CM2_30, KA, Sa2_c2_40, Sa2_l0_l2_40, Sa3_l3_40,
    Sb2_l0_l0_40, Sc3_l0_40, Sl0_l0_l0_l3_40, T1_40, TV1_40]
  linear_combination (1 / 6 : ℝ) * h
end BautinW2
end VSM
end powerlib.GFM.Line
