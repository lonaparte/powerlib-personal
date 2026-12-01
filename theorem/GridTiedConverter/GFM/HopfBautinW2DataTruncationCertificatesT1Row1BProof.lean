import theorem.GridTiedConverter.GFM.HopfBautinW2DataTruncationCertificatesT1Row1BCheck
import theorem.GridTiedConverter.GFM.HopfBautinW2DataTruncationCertificatesT1Row1A

noncomputable section
namespace powerlib.GFM.Line.VSM
namespace BautinW2
open powerlib.Dynamics.PolyCertificate Dynamics.Degenerate.PlanarFocus

@[tmio M, powerlib_domain] theorem T1_14_val {s : ℝ} (hs : 0 < s) :
    T1_14 s = TV1_14 s := by
  have h := cT1_14_val_zero hs
  simp only [cT1_14_val, cT1_14_inner, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [CA_02, CA_03, CA_04, CA_11, CA_12, CA_13, CM1_02, CM1_03, CM1_11, CM1_12, CM2_02,
    CM2_03, CM2_04, CM2_11, CM2_12, CM2_13, KA, Sa2_a2_l2_14, Sa2_b2_l0_14, Sa2_c3_14,
    Sa2_l0_l0_l3_14, Sa3_c2_14, Sa3_l0_l2_14, Sa4_l3_14, Sb3_l0_l0_14, Sc2_l0_l0_l0_14, Sc4_l0_14,
    Sl0_l0_l0_l0_l2_14, T1_14, TV1_14]
  linear_combination (1 / 12 : ℝ) * h

/-- The certificate expression of `T1_20_val`. -/
def cT1_20_val : PExpr :=
  (.add (.mul (.atom [-1] []) (.atom nTV1_20 eTV1_20))
    (.mul (.atom [27, 45, 21, 59, -7, 15, -1, 1] []) (.atom nKA eKA)))

end BautinW2
end VSM
end powerlib.GFM.Line
