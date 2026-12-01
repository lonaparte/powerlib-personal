import theorem.GridTiedConverter.GFM.HopfBautinW3DataTruncationCertificatesT1Row3

noncomputable section
namespace powerlib.GFM.Line.VSM
namespace BautinW3
open powerlib.Dynamics.PolyCertificate Dynamics.Degenerate.PlanarFocus

/-- The certificate expression of `T1_40_val`. -/
def cT1_40_val : PExpr := (.add (.add (.add (.add (.add (.add (.mul (.atom [-6] []) (.atom nTV1_40
    eTV1_40)) (.mul (.atom [-2097152, -2621440, -1703936, -2719744, -466944, -1136640, -36352,
    -245888, 4544, -29600, 912, -1992, 52, -70, 1, -1] []) (.atom nKA eKA))) (.mul (.mul (.atom
    [384, 0, 120, 0, 6] []) (.atom nCM2_30 eCM2_30)) (.atom nKA eKA))) (.mul (.mul (.atom [-12288,
    0, -7680, 0, -1584, 0, -120, 0, -3] []) (.atom nCM1_20 eCM1_20)) (.atom nKA eKA))) (.mul (.mul
    (.atom [48, 60, -6, 6] []) (.atom nCA_30 eCA_30)) (.atom nKA eKA))) (.mul (.mul (.atom [-9216,
    2304, -4032, 720, -504, 36, -18] []) (.atom nCA_20 eCA_20)) (.atom nKA eKA))) (.mul (.mul (.mul
    (.atom [6] []) (.atom nCA_20 eCA_20)) (.atom nCM2_20 eCM2_20)) (.atom nKA eKA)))

@[tmio M, powerlib_domain] theorem T1_40_val {s : ℝ} (hs : 0 < s) :
    T1_40 s = TV1_40 s := by
  have h := PExpr.val_eq_zero (bases_ne_zero hs) cT1_40_val (by decide +kernel)
  simp only [cT1_40_val, PExpr.val, zeval, bval_nil_right, div_one] at h
  push_cast at h
  simp only [CA_20, CA_30, CM1_20, CM2_20, CM2_30, KA, Sa2_c2_40, Sa2_l0_l2_40, Sa3_l3_40,
    Sb2_l0_l0_40, Sc3_l0_40, Sl0_l0_l0_l3_40, T1_40, TV1_40]
  linear_combination (1 / 6 : ℝ) * h


end BautinW3
end VSM
end powerlib.GFM.Line

