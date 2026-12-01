import theorem.GridTiedConverter.GFM.HopfBautinW3DataTruncationCertificatesT1Row4Check
import theorem.GridTiedConverter.GFM.HopfBautinW3DataTruncationCertificatesT1Row4A

noncomputable section
namespace powerlib.GFM.Line.VSM
namespace BautinW3
open powerlib.Dynamics.PolyCertificate Dynamics.Degenerate.PlanarFocus

@[tmio M, powerlib_domain] theorem T1_41_val {s : ℝ} (hs : 0 < s) :
    T1_41 s = TV1_41 s := by
  have h := cT1_41_val_zero hs
  simp only [cT1_41_val, cT1_41_inner, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [CA_11, CA_20, CA_21, CA_30, CA_31, CA_40, CM1_11, CM1_20, CM1_21, CM1_30, CM2_11,
    CM2_20, CM2_21, CM2_30, CM2_31, CM2_40, KA, Sa2_a2_l2_41, Sa2_b2_l0_41, Sa2_c3_41,
    Sa2_l0_l0_l3_41, Sa3_c2_41, Sa3_l0_l2_41, Sa4_l3_41, Sb3_l0_l0_41, Sc2_l0_l0_l0_41, Sc4_l0_41,
    Sl0_l0_l0_l0_l2_41, T1_41, TV1_41]
  linear_combination (1 / 24 : ℝ) * h

end BautinW3
end VSM
end powerlib.GFM.Line

